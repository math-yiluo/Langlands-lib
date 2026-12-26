import Langlands.Stabilization.Conventions.IntegralPlaces
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Pointed and unpointed integral models of a twisted space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Stabilization.Conventions

open GroupScheme Global Endoscopy

universe u

section Models

variable {R k : Type u} [CommRing R] [IsDomain R] [Field k] [Algebra R k] [IsFractionRing R k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (M : IntegralModel R k G) (δ : G ≅ G)

local notation "S" => Spec (CommRingCat.of R)
local notation "F" => Spec (CommRingCat.of k)
local notation "b" => Spec.algebraMap R k

private theorem generic_natural {T U : Over F} (a : U ⟶ T)
    (x : (Over.map b).obj T ⟶ M.group.X) :
    genericGroupValue M U ((Over.map b).map a ≫ x) = a ≫ genericGroupValue M T x := by
  have h : (baseChangePointsEquiv b M.group U).symm ((Over.map b).map a ≫ x) =
      a ≫ (baseChangePointsEquiv b M.group T).symm x := by
    apply (baseChangePointsEquiv b M.group U).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply]
  simp only [genericGroupValue, MulEquiv.trans_apply, isoPointsEquiv_apply, h, Category.assoc]

private theorem generic_comm_iff (e : M.group ≅ M.group) :
    (GroupScheme.baseChange b).map e.hom ≫ M.genericIso.hom = M.genericIso.hom ≫ δ.hom ↔
      ∀ (T : Over F) (g : (Over.map b).obj T ⟶ M.group.X),
        genericGroupValue M T (g ≫ e.hom.hom.hom) = genericGroupValue M T g ≫ δ.hom.hom.hom := by
  have h (T : Over F) (g : (Over.map b).obj T ⟶ M.group.X) :
      (baseChangePointsEquiv b M.group T).symm (g ≫ e.hom.hom.hom) =
        (baseChangePointsEquiv b M.group T).symm g ≫ ((GroupScheme.baseChange b).map e.hom).hom.hom := by
    apply (baseChangePointsEquiv b M.group T).injective
    rw [MulEquiv.apply_symm_apply, baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply]
  simp only [genericGroupValue, MulEquiv.trans_apply, isoPointsEquiv_apply, h, Category.assoc,
    ← Grp.comp_hom_hom]
  constructor
  · intro he T g
    rw [he]
  · intro he
    apply Grp.hom_ext
    simpa only [MulEquiv.symm_apply_apply, Category.id_comp] using
      he M.genericFibre.X ((baseChangePointsEquiv b M.group M.genericFibre.X) (𝟙 _))

private theorem lift_of_origin (A : TwistedIntegralModel M δ) (h : A.extendsOrigin M δ) :
    Nonempty (M.Iso M δ) := by
  obtain ⟨s, hs, hgen⟩ := h
  let e := fun T : Over S => (A.space T ⟨s T⟩).ad (s T)
  have act (T : Over S) (g : T ⟶ M.group.X) :
      (A.space T ⟨s T⟩).right (s T) g = e T g • s T := by
    rw [TwistedSpace.right_eq_left_ad, A.left]
  have nat {T U : Over S} (a : U ⟶ T) (g : T ⟶ M.group.X) :
      e U (a ≫ g) = a ≫ e T g := by
    apply ((A.space U ⟨s U⟩).left_bijective (s U)).injective
    change (A.space U _).left _ (s U) = (A.space U _).left _ (s U)
    rw [A.left, A.left, ← act, ← hs a, ← A.right_natural, act, ModObj.comp_smul]
  refine ⟨⟨isoOfPoints e nat, (generic_comm_iff M δ _).mpr ?_⟩⟩
  intro T g
  rw [comp_isoOfPoints_hom]
  have he := A.chart_right T (s _) g
  rw [act, A.chart_left, hgen, mul_one, one_mul] at he
  exact he

variable [LocallyOfFinitePresentation M.group.X.hom]

/-- An integral lift acts on the right of the regular torsor. -/
def modelOfLift (e : M.Iso M δ) : TwistedIntegralModel M δ where
  P := FppfTorsor.trivial M.group
  space T _ := TwistedSpace.ofAut (isoPointsEquiv e.iso T)
  left _ _ _ _ := rfl
  right_natural {T U} a x g := by
    change a ≫ ((show T ⟶ M.group.X from x) * (g ≫ e.iso.hom.hom.hom)) =
      (a ≫ (show T ⟶ M.group.X from x)) * ((a ≫ g) ≫ e.iso.hom.hom.hom)
    rw [MonObj.comp_mul, Category.assoc]
  chart T := (genericGroupValue M T).toEquiv
  chart_natural a x := generic_natural M a x
  chart_left T g x := map_mul (genericGroupValue M T) g x
  chart_right T x g := by
    change genericGroupValue M T (x * (g ≫ e.iso.hom.hom.hom)) =
      genericGroupValue M T x * (genericGroupValue M T g ≫ δ.hom.hom.hom)
    rw [map_mul, (generic_comm_iff M δ e.iso).mp e.generic_comm]

theorem pointed_model_iff : (∃ A : TwistedIntegralModel M δ, A.extendsOrigin M δ) ↔
    Nonempty (M.Iso M δ) := by
  refine ⟨fun ⟨A, h⟩ => lift_of_origin M δ A h, ?_⟩
  rintro ⟨e⟩
  exact ⟨modelOfLift M δ e, fun T => (1 : T ⟶ M.group.X),
    fun {T U} a => show a ≫ (1 : T ⟶ M.group.X) = (1 : U ⟶ M.group.X) from MonObj.comp_one a,
    fun T => map_one (genericGroupValue M T)⟩

end Models

attribute [local instance] finiteValuation finiteLocal

/-- Containing the exceptional set of a finite-place test means containing all
infinite places and passing the test at every finite place outside the set. -/
private theorem subset_exceptional_iff {k : Type u} [Field k] [NumberField k]
    (P : FinitePlace k → Prop) (V : Set (Place k)) :
    exceptional P ⊆ V ↔ (∀ w, Sum.inl w ∈ V) ∧ ∀ v : FinitePlace k, Sum.inr v ∉ V → P v := by
  constructor
  · intro h
    exact ⟨fun w => h (show Sum.inl w ∈ exceptional P from trivial),
      fun v hv => by_contra fun hn => hv (h (show Sum.inr v ∈ exceptional P from hn))⟩
  · rintro ⟨hi, hf⟩ (w | v) h
    · exact hi w
    · by_contra hv
      exact h (hf v hv)

theorem integralPlaces : IntegralPlacesStatement.{u} := by
  refine ⟨fun _ _ _ _ _ _ _ _ M _ δ => pointed_model_iff M δ, ?_⟩
  intro k _ _ G _ D V
  constructor
  · simp only [mwInitialSets, arthurGroupSets, allowed, mwRam, Set.mem_ofPred_eq,
      subset_exceptional_iff]
    exact ⟨fun ⟨⟨hf, hi, hv⟩, hm⟩ =>
      ⟨⟨hf, hi, fun v h => (hv v h).1⟩, fun v h => (hv v h).2, hm⟩,
      fun ⟨⟨hf, hi, hv⟩, he, hm⟩ => ⟨⟨hf, hi, fun v h => ⟨hv v h, he v h⟩⟩, hm⟩⟩
  · intro hδ
    constructor
    · rintro ⟨hv, S, hs, M, hM, _⟩
      exact ⟨hv, S, hs, M, hM, trivial⟩
    · rintro ⟨hv, S, hs, M, hM, _⟩
      refine ⟨hv, S, hs, M, hM, ?_⟩
      rw [hδ]
      exact ⟨modelOfLift M (Iso.refl G) ⟨Iso.refl M.group, by simp⟩⟩

end Langlands.Stabilization.Conventions
