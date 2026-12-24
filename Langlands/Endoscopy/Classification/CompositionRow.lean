import Langlands.Endoscopy.Classification.LocalCharacterSupport
import Langlands.Endoscopy.Classification.FiniteConstituents
import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Representation.Character.WeightedTest
import Langlands.Endoscopy.ECR.ParabolicDescent

/-! # Formal rows of finite-length representations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.Points
open MeasureTheory HarmonicAnalysis SmoothRep Character
open scoped Classical
universe g r u v w

variable {C : ECR.Catalog.{u,v,w}} (Y : Points.{u,v,w,g} C) (G : C.G)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (Y.group G).X V}

/-- A list of irreducible labels with repetitions computing an actual character.
The condition can hold without a direct sum decomposition. -/
def IsCompositionRow (h : IsAdmissible ρ)
    (D : LocalGroup.ConstituentList.{g,r} (Y.group G)) : Prop :=
  ∀ f : SchwartzBruhat (Y.group G).X, Y.spectrum.realize G D.classes f =
    distribution (Y.group G).haar ρ h f

theorem compositionRow_iff (h : IsAdmissible ρ) :
    (∃ D, Y.IsCompositionRow G h D) ↔ (SmoothRep.of ρ h.1).HasFiniteLength := by
  constructor
  · rintro ⟨D, hD⟩
    exact (Y.supported_of_realize G h D.classes (fun f => (hD f).symm)).length
  intro hf
  let L := Y.group G
  obtain ⟨n, A, ha, hi, _, eq⟩ :=
    exists_irreducible_subquotients_distribution_sum (SmoothRep.of ρ h.1) h hf
  have models (j : Fin n) : ∃ c : LocalGroup.Irr.{g,r} L,
      L.theta c = distribution L.haar (A j).representation (ha j) := by
    let t := irreducibleIsoClass (A j) (hi j)
    obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv t.exists_eq.choose_spec.choose
      (hi j)).mp t.exists_eq.choose_spec.choose_spec
    have ht := isAdmissible_of_equiv e.symm (ha j)
    exact ⟨⟨t, ht⟩, distribution_eq_of_equiv L.haar ht (ha j) e⟩
  choose c hc using models
  refine ⟨⟨n, c⟩, fun f => ?_⟩
  refine Eq.trans ?_ (LinearMap.congr_fun (eq L.haar) f).symm
  simp only [LocalGroup.ConstituentList.classes, map_sum, Finset.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ECR.Spectrum.realize_single, one_mul]
  exact LinearMap.congr_fun (hc j) f

/-- The unique formal character row obtained by summing composition factors. -/
def compositionRow (h : IsAdmissible ρ) (hf : (SmoothRep.of ρ h.1).HasFiniteLength) :
    LocalGroup.Irr.{g,r} (Y.group G) →₀ ℂ :=
  ((Y.compositionRow_iff G h).mpr hf).choose.classes

theorem realize_compositionRow (h : IsAdmissible ρ) (hf : (SmoothRep.of ρ h.1).HasFiniteLength)
    (f : SchwartzBruhat (Y.group G).X) :
    Y.spectrum.realize G (Y.compositionRow G h hf) f = distribution (Y.group G).haar ρ h f :=
  ((Y.compositionRow_iff G h).mpr hf).choose_spec f

theorem compositionRow_unique (h : IsAdmissible ρ) (hf : (SmoothRep.of ρ h.1).HasFiniteLength)
    (a : LocalGroup.Irr.{g,r} (Y.group G) →₀ ℂ)
    (ha : ∀ f, Y.spectrum.realize G a f = distribution (Y.group G).haar ρ h f) :
    a = Y.compositionRow G h hf := by
  let F : Distribution (Y.group G).X →ₗ[ℂ] (SchwartzBruhat (Y.group G).X → ℂ) :=
    { toFun := fun D => D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective F := fun _ _ he => LinearMap.ext fun f => congrFun he f
  apply Y.spectrum.realize_injective ((localIndependence.{0,0,0,0,g,r,0}.1 (Y.group G)).map' F
    (LinearMap.ker_eq_bot.mpr hinj))
  exact funext fun f => (ha f).trans (Y.realize_compositionRow G h hf f).symm

/-- Pointwise expansions of tests in this spectrum can be evaluated termwise. -/
theorem testLinearity : ECR.Parabolic.TestLinearity Y.spectrum.{u,v,w,g,r} G := by
  intro n c t f he π
  let d := (Y.group G).theta π
  let b : SchwartzBruhat (Y.group G).X := f
  let a : Fin n → SchwartzBruhat (Y.group G).X := t
  have h : b = ∑ i, c i • a i := by
    ext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul]
    exact he x
  change d b = ∑ i, c i * d (a i)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul d (c i) _

end Langlands.Endoscopy.Classification.Points
