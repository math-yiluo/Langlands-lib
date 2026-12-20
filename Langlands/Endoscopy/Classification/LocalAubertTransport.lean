import Langlands.Endoscopy.Classification.LocalAubertModels
import Langlands.Representation.Parabolic.FlattenedTensorOccurrences
import Langlands.Representation.Character.CharacterValueTransport

/-! # Transport of smooth Aubert models and component distributions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open CategoryTheory HarmonicAnalysis MeasureTheory SmoothRep
universe g h r

/-- A change of point model preserving the measure and the distinguished subgroup. -/
structure Change (L : LocalGroup.{g}) (R : LocalGroup.{h}) where
  e : L.X ≃ₜ* R.X
  measure : MeasurePreserving e L.haar R.haar
  component : ∀ x, e x ∈ R.identity ↔ x ∈ L.identity

namespace Change
variable {L : LocalGroup.{g}} {R : LocalGroup.{h}} (E : Change L R)

/-- Transport an input class to the second group. -/
def label (π : L.Irr.{g,r}) : R.Irr.{h,r} := by
  let A := SmoothRep.pullback E.e.symm (L.model π)
  have ha : A.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff
    (L.model π).representation E.e.symm).mpr π.val.exists_eq.choose_spec.choose
  let c := irreducibleIsoClass A ha
  refine ⟨c, ?_⟩
  obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv
    c.exists_eq.choose_spec.choose ha).mp c.exists_eq.choose_spec.choose_spec
  exact isAdmissible_of_equiv e.symm
    (isAdmissible_comp_continuousMulEquiv (L.model π).representation E.e.symm π.property)

theorem model_label (π : L.Irr.{g,r}) :
    Nonempty (R.model (E.label π) ≅ SmoothRep.pullback E.e.symm (L.model π)) := by
  let c := (E.label π).val
  exact (irreducibleIsoClass_eq_iff c.exists_eq.choose_spec.choose
    ((isIrreducible_comp_continuousMulEquiv_iff (L.model π).representation E.e.symm).mpr
      π.val.exists_eq.choose_spec.choose)).mp c.exists_eq.choose_spec.choose_spec

private theorem reflect {G : Type*} [Group G] [TopologicalSpace G]
    {H : Type*} [Group H] [TopologicalSpace H] (e : H ≃ₜ* G)
    {A B : SmoothRep.{0,_,r} ℂ G}
    (i : SmoothRep.pullback e A ≅ SmoothRep.pullback e B) : Nonempty (A ≅ B) :=
  ⟨(pullbackSymmIso e A).symm ≪≫ (pullbackFunctor e.symm).mapIso i ≪≫ pullbackSymmIso e B⟩

theorem label_injective : Function.Injective E.label.{g,h,r} := by
  intro π σ h
  obtain ⟨a⟩ := E.model_label π
  obtain ⟨b⟩ := E.model_label σ
  have c := reflect E.e.symm (a.symm ≪≫ eqToIso (congrArg R.model h) ≪≫ b)
  exact Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans
    (((irreducibleIsoClass_eq_iff π.val.exists_eq.choose_spec.choose
      σ.val.exists_eq.choose_spec.choose).mpr c).trans σ.val.exists_eq.choose_spec.choose_spec))

/-- Push a test forward along the change of coordinates. -/
def test := Hecke.TestFunction.pullback E.e.symm.toHomeomorph

@[simp] theorem test_apply (f : SchwartzBruhat L.X) (x : R.X) : E.test f x = f (E.e.symm x) := rfl

theorem symm_component (x : R.X) : E.e.symm x ∈ L.identity ↔ x ∈ R.identity := by
  rw [← E.component, E.e.apply_symm_apply]

theorem theta_label (π : L.Irr.{g,r}) (f : SchwartzBruhat L.X) :
    R.theta (E.label π) (E.test f) = L.theta π f := by
  obtain ⟨i⟩ := E.model_label π
  let a := (pullbackFunctor E.e).mapIso i ≪≫ pullbackSymmIso E.e.symm (L.model π)
  let e := equivOfIso a
  have h := isAdmissible_comp_continuousMulEquiv (R.model (E.label π)).representation E.e
    (E.label π).property
  exact (JacquetLanglands.distribution_comp_continuousMulEquiv R.haar L.haar E.e E.measure
    (R.model (E.label π)).representation (E.label π).property h f).symm.trans
      (LinearMap.congr_fun (Character.distribution_eq_of_equiv L.haar h π.property e) f)

variable (M : AubertModels.{h,r} R)

/-- Pull the terminal objects and distributions back to the original packet group. -/
def models : AubertModels.{g,r} L where
  sharp π := SmoothRep.pullback E.e (M.sharp (E.label π))
  irreducible π := (isIrreducible_comp_continuousMulEquiv_iff _ E.e).mpr (M.irreducible (E.label π))
  admissible π := isAdmissible_comp_continuousMulEquiv _ E.e (M.admissible (E.label π))
  separates π σ h := E.label_injective (M.separates (E.label π) (E.label σ) (reflect E.e h.some))
  rank π := M.rank (E.label π)
  inner π := (M.inner (E.label π)).comp E.test.toLinearMap
  outer π := (M.outer (E.label π)).comp E.test.toLinearMap

theorem label_dual (π : L.Irr.{g,r}) :
    E.label ((E.models M).dual π) = M.dual (E.label π) := by
  let c := ((E.models M).dual π).val
  obtain ⟨i⟩ := (irreducibleIsoClass_eq_iff c.exists_eq.choose_spec.choose
    ((E.models M).irreducible π)).mp c.exists_eq.choose_spec.choose_spec
  apply Subtype.ext
  apply irreducibleIsoClass_eq_of_iso
  exact (pullbackFunctor E.e.symm).mapIso i ≪≫ pullbackSymmIso E.e (M.sharp (E.label π))

theorem computes (π : L.Irr.{g,r}) (h : M.Computes (E.label π)) :
    (E.models M).Computes π := by
  intro f
  have ht := JacquetLanglands.distribution_comp_continuousMulEquiv R.haar L.haar E.e E.measure
    (M.sharp (E.label π)).representation (M.admissible _) ((E.models M).admissible π) f
  dsimp only
  constructor
  · intro hf
    exact ((h (E.test f)).1 fun y hy => hf _ (mt (E.symm_component y).mp hy)).trans
      (congrArg (fun z => (-1 : ℂ) ^ M.rank (E.label π) * z) ht.symm)
  · intro hf
    exact ((h (E.test f)).2 fun y hy => hf _ ((E.symm_component y).mpr hy)).trans
      (congrArg (fun z => (-1 : ℂ) ^ M.rank (E.label π) * z) ht.symm)

end Change
end Langlands.Endoscopy.Classification.LocalGroup
