import Langlands.Endoscopy.Weighted.DiagonalPlace
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Arithmetic of the affine deck quotient -/

noncomputable section
open Polynomial
namespace Langlands.Endoscopy.Weighted.DiagonalPencil

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

section Descent

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem normal_of_galois (G A B : Type*) [Group G] [Finite G]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [MulSemiringAction G B] [h : IsGaloisGroup G A B]
    [IsIntegrallyClosed B] : IsIntegrallyClosed A := by
  let := IsFractionRing.mulSemiringAction G B (FractionRing B)
  have : FaithfulSMul A (FractionRing B) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing B)).mpr (by
      rw [IsScalarTower.algebraMap_eq A B (FractionRing B)]
      exact (IsFractionRing.injective B _).comp (FaithfulSMul.algebraMap_injective A B))
  have hf := IsGaloisGroup.toFractionRing G A B
  have := hf.commutes
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro x hx
  have hi : IsIntegral B (algebraMap (FractionRing A) (FractionRing B) x) :=
    (hx.map (IsScalarTower.toAlgHom A (FractionRing A) (FractionRing B))).tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hg (g : G) : g • b = b := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [algebraMap.smul', hb, smul_algebraMap]
  obtain ⟨a, ha⟩ := h.isInvariant.isInvariant b hg
  refine ⟨a, (algebraMap (FractionRing A) (FractionRing B)).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B, ha, hb]

private theorem finite_intermediate {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [IsNoetherianRing R] (f : R →+* A) (g : A →+* B) (hg : Function.Injective g)
    (h : (g.comp f).Finite) : f.Finite := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  let i : A →ₐ[R] B := { g with commutes' := fun _ => rfl }
  have : Module.Finite R B := h
  exact Module.Finite.of_injective i.toLinearMap hg

private theorem dedekind_intermediate {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [hd : IsDomain A] (hi : IsIntegrallyClosed A)
    {f : k[X] →ₐ[k] A} (hf : f.Finite) : IsDedekindDomain A := by
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite k[X] A := hf
  have hn : IsNoetherianRing A := isNoetherian_of_tower k[X] inferInstance
  have hh := Ring.DimensionLEOne.of_isIntegral k[X] A
  exact { hd, hn, hh, hi with }

end Descent

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool)

/-- The action on functions used to form the deck quotient. -/
scoped instance deckAction : MulSemiringAction (rootsOfUnity n K) (P.rationalPatch s) :=
  MulSemiringAction.compHom _ (P.rationalDeck s)

scoped instance deckSMul : SMul (rootsOfUnity n K) (P.rationalPatch s) :=
  (P.deckAction s).toSMul

theorem deck_smul (ξ : rootsOfUnity n K) (x : P.rationalPatch s) :
    ξ • x = P.rationalDeck s ξ x := rfl

/-- The projection of the quotient chart to the parameter line. -/
def fixedProject : k[X] →ₐ[k] P.deckFixed s :=
  aeval (⟨P.parameter s, P.rationalDeck_parameter s⟩ : P.deckFixed s)

theorem val_comp_fixedProject : (P.deckFixed s).val.comp (P.fixedProject s) = P.project s := by
  ext
  simp only [AlgHom.comp_apply, fixedProject, aeval_X, project_X]
  rfl

theorem injective_fixedProject [NeZero n] : Function.Injective (P.fixedProject s) := by
  intro x y he
  apply P.injective_project s
  rw [← val_comp_fixedProject, AlgHom.comp_apply, AlgHom.comp_apply, he]

variable [NeZero n]

scoped instance deckGalois :
    IsGaloisGroup (rootsOfUnity n K) (P.deckFixed s) (P.rationalPatch s) where
  faithful := ⟨fun {_ _} he =>
    P.rationalDeck_free s (RingHom.id _) (fun x => he x)⟩
  commutes := ⟨fun ξ a x => by
    change P.rationalDeck s ξ (a.val * x) = a.val * P.rationalDeck s ξ x
    rw [map_mul, a.property ξ]⟩
  isInvariant := ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem finite_fixedProject : (P.fixedProject s).Finite := by
  apply finite_intermediate _ (P.deckFixed s).val.toRingHom Subtype.val_injective
  change ((P.deckFixed s).val.comp (P.fixedProject s)).Finite
  rw [val_comp_fixedProject]
  exact P.finite_project s

instance finite_deck : Module.Finite (P.deckFixed s) (P.rationalPatch s) := by
  have h : ((P.deckFixed s).val.comp (P.fixedProject s)).Finite := by
    rw [val_comp_fixedProject]
    exact P.finite_project s
  exact AlgHom.Finite.of_comp_finite h

instance deckFixed_dedekind : IsDedekindDomain (P.deckFixed s) :=
  dedekind_intermediate (normal_of_galois (rootsOfUnity n K) (P.deckFixed s)
    (P.rationalPatch s)) (P.finite_fixedProject s)

end Langlands.Endoscopy.Weighted.DiagonalPencil
