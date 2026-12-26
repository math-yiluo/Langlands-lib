import Langlands.Algebra.CoinvariantsNormTorsion
import Langlands.Endoscopy.LocalDuality.TorusRestriction
import Langlands.Stabilization.Descent.CentreLocalizationProof

/-! # Fixed centres in the comparison of elliptic endoscopic weights -/

noncomputable section

namespace Langlands.Stabilization.Geometric.Descent

open Endoscopy.LocalDuality Representation Multiplicative Coefficient

/-- A row of the centre diagram in the proof of (2.2), on character modules.
`κ` is the character module of the dual of the induced central torus,
`ρ` belongs to the extension and `σ` to the original group. -/
structure PermutationCentre {Γ K X M : Type} [Group Γ] [AddCommGroup K]
    [AddCommGroup X] [AddCommGroup M] (κ : Representation ℤ Γ K)
    (ρ : Representation ℤ Γ X) (σ : Representation ℤ Γ M) where
  i : IntertwiningMap κ ρ
  p : IntertwiningMap ρ σ
  inj : Function.Injective i
  surj : Function.Surjective p
  exactRow : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap
  Index : Type
  [finite : Finite Index]
  basis : Module.Basis Index ℤ K
  perm : ∀ g j, ∃ k, κ g (basis j) = basis k

attribute [instance] PermutationCentre.finite

namespace PermutationCentre

variable {Γ K X M : Type} [Group Γ] [AddCommGroup K] [AddCommGroup X] [AddCommGroup M]
  {κ : Representation ℤ Γ K} {ρ : Representation ℤ Γ X} {σ : Representation ℤ Γ M}
  (P : PermutationCentre κ ρ σ)

theorem injective : Function.Injective (fixedDualPullback P.p) := by
  intro x y h
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  obtain ⟨a, ha⟩ := P.surj m.toAdd
  have he : x.val (ofAdd (P.p a)) = y.val (ofAdd (P.p a)) :=
    congrArg (fun f : fixedDual ρ => f.val (ofAdd a)) h
  rw [ha] at he
  exact he

/-- The restriction to the fixed dual torus has kernel exactly the old fixed centre. -/
theorem exact_iff (z : fixedDual ρ) :
    fixedDualPullback P.i z = 1 ↔ ∃ y : fixedDual σ, fixedDualPullback P.p y = z := by
  constructor
  · intro h
    let a := z.val.toAdditiveRight.toIntLinearMap
    have hk : LinearMap.ker P.p.toLinearMap ≤ LinearMap.ker a := by
      rw [← P.exactRow]
      rintro _ ⟨k, rfl⟩
      exact congrArg (fun f : fixedDual κ => Additive.ofMul (f.val (ofAdd k))) h
    let v := (P.p.toLinearMap.liftOfSurjective P.surj) ⟨a, hk⟩
    let t := v.toAddMonoidHom.toMultiplicativeLeft
    have ht (x : X) : t (ofAdd (P.p x)) = z.val (ofAdd x) :=
      congrArg Additive.toMul (P.p.toLinearMap.equivOfSurjective_apply P.surj hk (m := x))
    have hfix : t ∈ fixedDual σ := by
      intro g m
      obtain ⟨x, rfl⟩ := P.surj m
      rw [← P.p.isIntertwining, ht, ht, z.property]
    exact ⟨⟨t, hfix⟩, Subtype.ext (MonoidHom.ext fun x => ht x.toAdd)⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro k
    have hk : P.p (P.i k.toAdd) = 0 := by
      change P.i k.toAdd ∈ LinearMap.ker P.p.toLinearMap
      rw [← P.exactRow]
      exact ⟨_, rfl⟩
    change y.val (ofAdd (P.p (P.i k.toAdd))) = 1
    rw [hk, ofAdd_zero, map_one]

/-- Exactness at the last fixed centre. Permutation coinvariants are torsion-free,
so an invariant character extends by divisibility on coinvariants. -/
theorem surjective [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (ho : IsOpen (ρ.ker : Set Γ)) : Function.Surjective (fixedDualPullback P.i) := by
  intro t
  let := ρ.ker.quotient_finite_of_isOpen ho
  have hf : (Set.range ρ).Finite :=
    (Set.finite_range (QuotientGroup.lift ρ.ker ρ le_rfl)).subset
      (by rintro _ ⟨g, rfl⟩; exact ⟨QuotientGroup.mk g, rfl⟩)
  let j := Coinvariants.map κ ρ P.i
  have hj : Function.Injective j :=
    CoinvariantsNorm.injective_of_finite_range κ ρ P.i.toLinearMap P.inj P.i.isIntertwining hf
      (fun _ _ hn hx => CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted κ P.basis
        P.perm hn hx) j (Coinvariants.map_mk P.i)
  obtain ⟨r, hr⟩ := Topology.exists_complex_character_extension
    j.toAddMonoidHom.toMultiplicative (fun _ _ h => ofAdd.injective (hj (ofAdd.injective h)))
    (onCoinvariants κ t)
  refine ⟨⟨r.comp (Coinvariants.mk ρ).toAddMonoidHom.toMultiplicative, ?_⟩,
    Subtype.ext (MonoidHom.ext fun k => DFunLike.congr_fun hr (ofAdd (Coinvariants.mk κ k.toAdd)))⟩
  intro g x
  exact congrArg (fun y => r (ofAdd y)) (Coinvariants.mk_self_apply ρ g x)

/-- Transport the permutation basis to the literal kernel of restriction. -/
def kerEquiv : K ≃ₗ[ℤ] LinearMap.ker P.p.toLinearMap :=
  (LinearEquiv.ofInjective P.i.toLinearMap P.inj).trans (LinearEquiv.ofEq _ _ P.exactRow)

section Arithmetic

variable {F : Type} [Field F] [NumberField F]
  {α : Representation ℤ Gal(AlgebraicClosure F/F) K}
  {β : Representation ℤ Gal(AlgebraicClosure F/F) X}
  {γ : Representation ℤ Gal(AlgebraicClosure F/F) M}

/-- The two localization kernels have the same order by centre localization. -/
theorem kernelOrder (R : PermutationCentre α β γ)
    (hβ : IsOpen (β.ker : Set Gal(AlgebraicClosure F/F)))
    (hγ : IsOpen (γ.ker : Set Gal(AlgebraicClosure F/F))) :
    Nat.card (kerOne γ hγ) = Nat.card (kerOne β hβ) := by
  obtain ⟨e, _⟩ := Langlands.Stabilization.Descent.centreLocalization β γ hβ hγ
    R.p.toLinearMap R.p.isIntertwining R.surj (R.basis.map R.kerEquiv) (by
      intro g j
      obtain ⟨k, hk⟩ := R.perm g j
      refine ⟨k, ?_⟩
      change β g (R.i (R.basis j)) = R.i (R.basis k)
      rw [← R.i.isIntertwining, hk])
  exact Nat.card_congr e.toEquiv

end Arithmetic
end PermutationCentre
end Langlands.Stabilization.Geometric.Descent
