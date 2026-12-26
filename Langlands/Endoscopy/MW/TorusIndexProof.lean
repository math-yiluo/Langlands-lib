import Langlands.Endoscopy.MW.TorusIndex
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Abel

/-! # The kernel of the torus comparison as a finite character group -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Multiplicative

universe u
namespace TorusIndex
variable {X : Type u} [AddCommGroup X]

/-- A fixed vector of the form `x - θ x` telescopes to zero after summing
over a period. -/
theorem moving_injective [Module.Free ℤ X] (θ : X ≃ₗ[ℤ] X) (hθ : IsOfFinOrder θ) :
    Function.Injective (moving (LinearMap.id - θ.toLinearMap)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h : θ y.val = y.val := by
    have e : y.val - θ y.val = 0 := congrArg Subtype.val hy
    exact (sub_eq_zero.mp e).symm
  obtain ⟨x, hx⟩ := y.property
  change x - θ x = y.val at hx
  have step (n : ℕ) : (θ ^ n) x = x - n • y.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_sub, map_nsmul, h, succ_nsmul]
      rw [← hx]
      abel
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hθ
  have hs := step n
  rw [he] at hs
  change x = x - n • y.val at hs
  apply Subtype.ext
  apply smul_right_injective X (show (n : ℤ) ≠ 0 by omega)
  change (n : ℤ) • y.val = (n : ℤ) • (0 : X)
  rw [smul_zero, natCast_zsmul]
  exact sub_eq_self.mp hs.symm

variable (d : Module.End ℤ X)

private theorem rangeNormal {A : Type*} [CommGroup A] (f : A →* A) : f.range.Normal :=
  inferInstance

local instance : (pull d).range.Normal := rangeNormal (pull d)

/-- Extend the restriction to the image lattice along the injective map
from that lattice given by `d`. -/
theorem comparison_surjective (hd : Function.Injective (moving d)) :
    Function.Surjective (kernelToCokernel (pull d)) := by
  intro q
  obtain ⟨χ, rfl⟩ := QuotientGroup.mk'_surjective (pull d).range q
  let i := (LinearMap.range d).subtype.toAddMonoidHom.toMultiplicative
  let j := i.comp (moving d).toAddMonoidHom.toMultiplicative
  have hj : Function.Injective j := fun _ _ h =>
    ofAdd.injective (hd (Subtype.ext (ofAdd.injective h)))
  obtain ⟨ψ, hψ⟩ := Topology.exists_complex_character_extension j hj (χ.comp i)
  have hz : χ / pull d ψ ∈ (pull d).ker := by
    apply MonoidHom.mem_ker.mpr
    refine MonoidHom.ext fun x => div_eq_one.mpr ?_
    exact (DFunLike.congr_fun hψ (ofAdd (d.rangeRestrict x.toAdd))).symm
  refine ⟨⟨_, hz⟩, ?_⟩
  change QuotientGroup.mk' (pull d).range (χ / pull d ψ) = _
  have hq : QuotientGroup.mk' (pull d).range (pull d ψ) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨ψ, rfl⟩
  rw [map_div (QuotientGroup.mk' (pull d).range) χ (pull d ψ), hq, div_one]

private abbrev Q := LinearMap.range d ⧸ LinearMap.range (moving d)

/-- First apply `d` and then reduce modulo `d²X` inside `dX`. -/
private def project : Multiplicative X →* Multiplicative (Q d) :=
  ((LinearMap.range (moving d)).mkQ.comp d.rangeRestrict).toAddMonoidHom.toMultiplicative

private theorem project_surjective : Function.Surjective (project d) :=
  (LinearMap.range (moving d)).mkQ_surjective.comp d.surjective_rangeRestrict

private theorem project_mem (ψ : TorusPoints (Q d)) :
    ψ.comp (project d) ∈ (pull d).ker ∧ ψ.comp (project d) ∈ (pull d).range := by
  constructor
  · apply MonoidHom.mem_ker.mpr
    refine MonoidHom.ext fun x => ?_
    have he : project d (ofAdd (d x.toAdd)) = 1 := by
      apply ofAdd.injective
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range (moving d))).mpr
        ⟨d.rangeRestrict x.toAdd, rfl⟩
    exact (congrArg ψ he).trans (map_one ψ)
  · let i := (LinearMap.range d).subtype.toAddMonoidHom.toMultiplicative
    have hi : Function.Injective i := fun _ _ h => ofAdd.injective (Subtype.ext (ofAdd.injective h))
    obtain ⟨χ, hχ⟩ := Topology.exists_complex_character_extension i hi
      (ψ.comp (LinearMap.range (moving d)).mkQ.toAddMonoidHom.toMultiplicative)
    exact ⟨χ, MonoidHom.ext fun x => DFunLike.congr_fun hχ (ofAdd (d.rangeRestrict x.toAdd))⟩

private def fromQuotient : TorusPoints (Q d) →* (kernelToCokernel (pull d)).ker where
  toFun ψ := ⟨⟨_, (project_mem d ψ).1⟩, MonoidHom.mem_ker.mpr
    ((QuotientGroup.eq_one_iff _).mpr (project_mem d ψ).2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem fromQuotient_bijective : Function.Bijective (fromQuotient d) := by
  constructor
  · intro ψ φ h
    have he : ψ.comp (project d) = φ.comp (project d) :=
      congrArg (fun a : (kernelToCokernel (pull d)).ker => a.val.val) h
    apply MonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := project_surjective d q
    exact DFunLike.congr_fun he x
  · intro χ
    have hr : χ.val.val ∈ (pull d).range :=
      (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp χ.property)
    obtain ⟨α, hα⟩ := hr
    have hk : (project d).ker ≤ χ.val.val.ker := by
      intro x hx
      have h : (LinearMap.range (moving d)).mkQ (d.rangeRestrict x.toAdd) = 0 :=
        MonoidHom.mem_ker.mp hx
      obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      obtain ⟨y, hy⟩ := r.property
      have he : d r.val = d x.toAdd := congrArg Subtype.val hr
      have hc : χ.val.val (ofAdd r.val) = 1 := by
        rw [← hy]
        exact DFunLike.congr_fun (MonoidHom.mem_ker.mp χ.val.property) (ofAdd y)
      apply MonoidHom.mem_ker.mpr
      rw [← hα] at hc ⊢
      exact (congrArg (fun z => α (ofAdd z)) he.symm).trans hc
    let ψ := (project d).liftOfSurjective (project_surjective d) ⟨χ.val.val, hk⟩
    exact ⟨ψ, Subtype.ext (Subtype.ext ((project d).liftOfRightInverse_comp _
      (Function.rightInverse_surjInv (project_surjective d)) ⟨χ.val.val, hk⟩))⟩

/-- The kernel consists of the characters of the image lattice modulo
the image of its restriction. -/
def kernelEquiv : (kernelToCokernel (pull d)).ker ≃*
    TorusPoints (LinearMap.range d ⧸ LinearMap.range (moving d)) :=
  (MulEquiv.ofBijective (fromQuotient d) (fromQuotient_bijective d)).symm

theorem order [Module.Free ℤ X] [Module.Finite ℤ X] (hd : Function.Injective (moving d)) :
    Finite (kernelToCokernel (pull d)).ker ∧
    (Nat.card (kernelToCokernel (pull d)).ker : ℝ) =
      |LinearMap.det ((moving d).baseChange ℝ)| := by
  let e := LinearEquiv.ofInjective (moving d) hd
  let : Finite (Q d) := Submodule.finiteQuotientOfFreeOfRankEq _ e.symm.finrank_eq
  have hc : Nat.card (kernelToCokernel (pull d)).ker = Nat.card (Q d) :=
    (Nat.card_congr (kernelEquiv d).toEquiv).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (Q d)) ℂ)
  have hdet : (LinearMap.det (moving d)).natAbs = Nat.card (Q d) :=
    Submodule.natAbs_det_equiv _ e
  refine ⟨Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne'), ?_⟩
  rw [hc, ← hdet, LinearMap.det_baseChange, Nat.cast_natAbs, Int.cast_abs]
  simp

end TorusIndex

open TorusIndex

theorem torusIndex : TorusIndexStatement.{u} := by
  intro X _ _ _
  refine ⟨moving_injective, fun d hd => ?_⟩
  obtain ⟨hf, hc⟩ := TorusIndex.order d hd
  exact ⟨comparison_surjective d hd, hf, ⟨kernelEquiv d⟩, hc⟩

end Langlands.Endoscopy.MW
