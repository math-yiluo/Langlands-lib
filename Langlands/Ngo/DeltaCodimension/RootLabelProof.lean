import Langlands.Ngo.DeltaCodimension.CameralLabel
import Langlands.Ngo.DeltaCodimension.CameralSeriesProof
import Langlands.Ngo.DeltaCodimension.KummerSeriesProof
import Langlands.Ngo.Local.CameralArcProof
import Langlands.Algebra.RootValuation.TwistedBasisProof

/-! # Root valuations and the monodromy of a twisted Cartan series -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Local RootValuation
open scoped TensorProduct

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {σ : Inertia k} {ζ : k} {w : P.weylGroup}

private theorem coeff_character (y : ℕ → toralLie k X) (z : X) (j : ℕ) :
    PowerSeries.coeff j (toralArc y (toralLinear k z)) = y j (1 ⊗ₜ[ℤ] z) := by
  rw [toralArc, toralLinear, SymmetricAlgebra.lift_ι_apply]
  change PowerSeries.coeff j (PowerSeries.mk fun n => y n (1 ⊗ₜ[ℤ] z)) = _
  rw [PowerSeries.coeff_mk]

/-- The scaled order test on a root is exactly the pair of coefficient tests
in the Cartan stratum. -/
private theorem root_order_iff {ℓ : ℕ} (E : KummerSeries k ℓ σ ζ)
    (y : ℕ → toralLie k X) (i : ι) (n : ℕ) :
    HasScaledOrder ℓ n (E.embed (toralArc y (toralLinear k (P.root i)))) ↔
      (∀ j < n, rootForm k P i (y j) = 0) ∧ rootForm k P i (y n) ≠ 0 := by
  rw [E.order, PowerSeries.order_eq_nat, and_comm]
  simp only [coeff_character]
  rfl

/-- Nonzero values on all roots imply generic regularity of the base arc. -/
private theorem regular_of_root_orders [Finite ι]
    {a : toralInvariants k P →ₐ[k] PowerSeries k}
    {x : toralAlgebra k X →ₐ[k] GeometricClosure k} (hx : IsCameralLift a x)
    {ℓ : ℕ} {m : ι → ℕ} (hm : ∀ i, HasScaledOrder ℓ (m i) (x (toralLinear k (P.root i)))) :
    a (rootDiscriminant k P) ≠ 0 := by
  let := Fintype.ofFinite ι
  have h : x (rootDiscriminant k P).val ≠ 0 := by
    rw [rootDiscriminant_val, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).2.1
  intro ha
  apply h
  rw [hx, ha]
  simp

/-- On a twisted series the Galois rotation agrees with the Weyl action
on functions. It suffices to compare them on characters. -/
private theorem rotate_toralArc {ℓ : ℕ} (E : KummerSeries k ℓ σ ζ)
    {y : ℕ → toralLie k X} (hy : y ∈ twistedArcs (lieAction k P w) ζ)
    {x : toralAlgebra k X →ₐ[k] GeometricClosure k} (he : ∀ p, x p = E.embed (toralArc y p)) :
    ∀ p, σ (x p) = x (toralAction k P w p) := by
  let s : GeometricClosure k →ₐ[k] GeometricClosure k :=
    { σ.toRingHom with commutes' := inertia_constants k σ }
  suffices h : s.comp x = x.comp (toralAction k P w) from fun p => DFunLike.congr_fun h p
  apply toralAlgHom_ext
  intro z
  change σ (x (toralLinear k z)) = x (toralAction k P w (toralLinear k z))
  rw [he, he, E.rotate, toralAction_linear]
  apply congrArg E.embed
  apply PowerSeries.ext
  intro j
  rw [PowerSeries.coeff_mk, coeff_character, coeff_character]
  have h := DFunLike.congr_fun (mem_weightSpace_iff.mp (hy j)) (1 ⊗ₜ[ℤ] (w • z))
  rw [LinearMap.smul_apply, lieAction_apply, inv_smul_smul] at h
  exact h

universe u v r s

/-- The primitive rotation descends to the order of each Weyl element, and
its twisted Cartan image consists exactly of arcs with the given cameral label. -/
theorem rootLabel : RootLabelStatement.{u,v,r,s} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb ξ σ hξ hσ w
  have hd := orderOf_dvd_natCard w
  have hn := (weylOrderUnit k ι X Y P b hb).2.ne_zero
  have hw : (orderOf w : k) ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast hd)
  have hζ : IsPrimitiveRoot (rootRotation P ξ w) (orderOf w) :=
    hξ.pow Nat.card_pos (Nat.div_mul_cancel hd).symm
  have hs : ActsBy k σ (orderOf w) (rootRotation P ξ w) := hσ.of_dvd hn hd
  refine ⟨hζ, hs, ?_⟩
  obtain ⟨E⟩ := kummerSeries k _ hw σ _ hζ hs
  intro F a m
  constructor
  · rintro ⟨y, hy, ha⟩
    let e : PowerSeries k →ₐ[k] GeometricClosure k :=
      { E.embed with commutes' := E.constants }
    let x := e.comp (toralArc y)
    have he (p) : x p = E.embed (toralArc y p) := rfl
    have hx : IsCameralLift (invariantArc F a) x := by
      intro p
      rw [he, ← ha p, E.base]
    have hm : ∀ i, HasScaledOrder (orderOf w) (m i) (x (toralLinear k (P.root i))) := by
      intro i
      rw [he, root_order_iff E]
      exact hy.2 i
    obtain ⟨h, -⟩ := (cameralMonodromyOfRegularArc k ι X Y P b hb _
      (regular_of_root_orders hx hm)).2 x hx
    exact ⟨x, hx, h, ((h σ).choose_spec.2 w (rotate_toralArc E hy.1 he)).symm, hm⟩
  · rintro ⟨x, hx, h, hπ, hm⟩
    subst w
    obtain ⟨y, hy, he, -⟩ :=
      cameralSeries k ι X Y P b hb ξ σ hξ hσ _ (regular_of_root_orders hx hm) x hx h E
    refine ⟨y, ⟨hy, ?_⟩, ?_⟩
    · intro i
      rw [← root_order_iff E y, ← he]
      exact hm i
    · intro p
      apply E.injective
      rw [E.base, ← he, hx]

end Langlands.Ngo.DeltaCodimension
