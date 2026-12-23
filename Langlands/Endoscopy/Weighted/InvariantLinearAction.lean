import Langlands.Endoscopy.Weighted.TameLeviCoordinates
import Langlands.Endoscopy.Weighted.TameGradedAction
import Langlands.Ngo.ToralGeneratorChangeProof

/-! # Homogeneous toral generators with linear group action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCoordinates
open Nonstandard Ngo GradedSubstitution MvPolynomial

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] {k : Type*} [Field k] {Γ : Type*} [Group Γ]
  (T : ToralGenerators k P) (δ : Γ →* P.Aut)

local notation "I" => Fin (Module.finrank ℤ U)

/-- Transport of the root datum action to the polynomial algebra of generators. -/
def action : Γ →* (MvPolynomial I k →ₐ[k] MvPolynomial I k) where
  toFun g := T.equiv.symm.toAlgHom.comp ((invariantTransport k P (δ g)).comp T.equiv.toAlgHom)
  map_one' := by
    apply AlgHom.ext
    intro p
    rw [map_one, map_one]
    exact T.equiv.symm_apply_apply p
  map_mul' g h := by
    apply AlgHom.ext
    intro p
    rw [map_mul, map_mul]
    change T.equiv.symm (invariantTransport k P (δ g) (invariantTransport k P (δ h) (T.equiv p))) =
      T.equiv.symm (invariantTransport k P (δ g)
        (T.equiv (T.equiv.symm (invariantTransport k P (δ h) (T.equiv p)))))
    rw [T.equiv.apply_symm_apply]

theorem action_apply (g : Γ) (p : MvPolynomial I k) :
    action T δ g p = T.equiv.symm (invariantTransport k P (δ g) (T.equiv p)) := rfl

theorem weighted_iff (B : Module.Basis (Fin (Module.finrank ℤ U)) ℤ U)
    (n : ℕ) (p : MvPolynomial I k) :
    IsWeightedHomogeneous T.degree p n ↔
      IsHomogeneous (toralCoordinates k B (T.equiv p).val) n := by
  let f := (toralCoordinates k B).toAlgHom.comp ((toralInvariants k P).val.comp T.equiv.toAlgHom)
  have hf : Function.Injective f :=
    (toralCoordinates k B).injective.comp (Subtype.val_injective.comp T.equiv.injective)
  have he := weighted_component_substitution f T.degree (T.homogeneous B) n p
  change _ ↔ IsHomogeneous (f p) n
  constructor
  · intro hp
    have h : weightedHomogeneousComponent T.degree n p = p := by
      rw [weightedHomogeneousComponent_of_mem hp, ite_eq_left rfl]
    rw [h] at he
    exact he.symm ▸ homogeneousComponent_isHomogeneous n (f p)
  · intro hp
    rw [homogeneousComponent_eq_self hp] at he
    exact hf he ▸ weightedHomogeneousComponent_isWeightedHomogeneous (w := T.degree) n p

theorem action_preserves : PreservesWeights (action T δ) T.degree := by
  intro g n p hp
  let B := Module.finBasis ℤ U
  let e := toralCoordinates k B
  let f := e.toAlgHom.comp ((Ngo.toralTransport k P (δ g)).comp e.symm.toAlgHom)
  have hf (i : I) : IsHomogeneous (f (X i)) 1 := by
    simp only [f, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralCoordinates_symm_X,
      Ngo.toralTransport_linear]
    exact toralLinear_homogeneous B _
  rw [weighted_iff T B, action_apply, T.equiv.apply_symm_apply, invariantTransport_val]
  simpa [f, e] using homogeneous_of_linear_substitution f hf ((weighted_iff T B n p).mp hp)

/-- Transport of every basic invariant is a linear form in the basic invariants. -/
def LinearAction : Prop := ∀ g i, IsHomogeneous (action T δ g (X i)) 1

/-- The linearizing substitution on the generator algebra preserves the full list
of degrees of homogeneous invariant generators. -/
theorem exists_linear [Finite Γ] (hu : IsUnit (Nat.card Γ : k)) :
    ∃ T' : ToralGenerators k P, T'.degree = T.degree ∧ LinearAction T' δ := by
  obtain ⟨e, ht, he⟩ := (action_preserves T δ).linearize T.positive hu
  let T' : ToralGenerators k P :=
    ⟨e.trans T.equiv, T.degree, T.positive, fun B i => (weighted_iff T B _ _).mp (ht i).1⟩
  refine ⟨T', rfl, fun g i => ?_⟩
  change IsHomogeneous (e.symm (action T δ g (e (X i)))) 1
  rw [he, e.symm_apply_apply]
  exact homogeneousComponent_isHomogeneous _ _

/-- The two tame order hypotheses and a regular vector give linear coordinates. -/
theorem exists_linear_of_regular [Finite ι] [Finite Γ] {D : BasedDatum} {S : Set D.I}
    (C : LeviQuotientChart D S P) {K : Type*} [Field K] [Algebra k K] {x : ToralPoint D K}
    (hr : ToralRegular x) (hw : IsUnit (Nat.card D.datum.weylGroup : K))
    (hu : IsUnit (Nat.card Γ : K)) : ∃ T : ToralGenerators k P, LinearAction T δ := by
  obtain ⟨T⟩ := C.generators_of_regular k hr hw
  have h : IsUnit (Nat.card Γ : k) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hu.ne_zero (by simpa using congrArg (algebraMap k K) hz)
  obtain ⟨T', _, hl⟩ := exists_linear T δ h
  exact ⟨T', hl⟩

end Langlands.Endoscopy.Weighted.InvariantCoordinates
