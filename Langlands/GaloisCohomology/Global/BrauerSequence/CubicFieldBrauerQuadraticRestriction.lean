import Langlands.GaloisCohomology.Global.BrauerSequence.CubicPlaceQuadraticAuxiliary

/-! # Quadratic splitting over the base of a cubic Brauer class -/

noncomputable section

universe u

namespace Langlands.GaloisCohomology

open CategoryTheory Langlands.ProfiniteCohomology Langlands.Galois Langlands.BrauerComparison
open Langlands.ClassFieldTheory.Local
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

/-- A Brauer class killed by two over a cubic field of a totally complex base
is killed in every finite extension of the cubic field containing a suitable
quadratic field of the base. -/
def CubicFieldBrauerQuadraticRestrictionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [IsTotallyComplex F]
    (B : IntermediateField F (SeparableClosure F)) [NumberField B]
    [IsSepClosure B (SeparableClosure F)], Module.finrank F B = 3 →
    ∀ x : cohomology (unitsModule B (SeparableClosure F)) 2, 2 • x = 0 →
      ∃ E : IntermediateField F (SeparableClosure F), Module.finrank F E = 2 ∧
        ∀ (M : IntermediateField B (SeparableClosure F)) [FiniteDimensional B M],
          E ≤ M.restrictScalars F → brauerRestriction M x = 0

/-- The quadratic auxiliary field supplies even degrees at the finite support.
Every infinite place in the extension is complex because the base is totally complex. -/
theorem cubicFieldBrauerQuadraticRestriction :
    CubicFieldBrauerQuadraticRestrictionStatement.{u} := by
  classical
  intro F _ _ _ B _ _ hB x hx
  obtain ⟨ι⟩ := (inferInstance : Nonempty (PlaceEmbeddings B (SeparableClosure F)))
  have hsupport := (brauerSequenceStatement B (SeparableClosure F) ι).finite_support x
  let T := hsupport.toFinset.image (fun w => w.under (𝓞 F))
  obtain ⟨E, hE, hlocal⟩ := cubicPlaceQuadraticAuxiliary F B hB T
  refine ⟨E, hE, ?_⟩
  intro M _ hEM
  let : NumberField M := NumberField.of_module_finite B M
  let : IsTotallyComplex M := isTotallyComplex_of_algebra F M
  let i : E →ₐ[F] M := IntermediateField.inclusion hEM
  let : Algebra E M := i.toAlgebra
  let : SMul E M := (i.toAlgebra : Algebra E M).toSMul
  have hFEM : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  have hFBM : IsScalarTower F B M := M.isScalarTower
  apply brauerRestriction_eq_zero_of_isComplex ι M IsTotallyComplex.isComplex x 2 hx
  intro w hw q hq
  let v := w.under (𝓞 F)
  have hv : v ∈ T := Finset.mem_image.mpr ⟨w, hsupport.mem_toFinset.mpr hw, rfl⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  change 2 ∣ Module.finrank (w.adicCompletion B) (q.adicCompletion M)
  exact @hlocal M inferInstance inferInstance inferInstance inferInstance inferInstance
    hFBM hFEM v hv w ‹_› q hq

/-- A vanishing absolute Brauer restriction gives a zero relative restriction
on any compatible common finite Galois carrier. -/
theorem relativeBrauerRestriction_eq_zero_of_brauerRestriction
    {K L Ω M : Type u} [Field K] [NumberField K] [Field L] [Field Ω] [Field M]
    [Algebra K Ω] [IsSepClosure K Ω] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
    [FiniteDimensional K L] [IsGalois K L]
    (P : IntermediateField K Ω) [Algebra K M] [Algebra M Ω] [IsScalarTower K M Ω]
    [Algebra L M] [IsScalarTower K L M] [IsScalarTower L M Ω]
    [Algebra P M] [IsScalarTower K P M] [IsScalarTower P M Ω]
    [FiniteDimensional K M] [IsGalois K M] [IsGalois P M]
    (o : relativeCohomology K L 2)
    (h : brauerRestriction P ((unitsTowerMap K L Ω 2).hom
      ((isoGroupCohomology (unitsModule K L) 2).inv.hom o)) = 0) :
    relativeRestriction K P M 2 (relativeInflation K L M 2 o) = 0 := by
  have : IsGalois P Ω := IsGalois.tower_top_of_isGalois K P Ω
  have : FiniteDimensional P M := Module.Finite.of_restrictScalars_finite K P M
  let a := relativeInflation K L M 2 o
  have hinflation : (unitsTowerMap K L Ω 2).hom ((isoGroupCohomology (unitsModule K L) 2).inv.hom o) =
      (unitsTowerMap K M Ω 2).hom ((isoGroupCohomology (unitsModule K M) 2).inv.hom a) := by
    rw [← unitsModuleContinuousEquiv_symm_relativeToContinuous,
      ← unitsModuleContinuousEquiv_symm_relativeToContinuous, relativeToContinuous_tower]
  rw [hinflation] at h
  have hcompare := unitsRestriction_unitsTowerMap K P M Ω
    ((isoGroupCohomology (unitsModule K M) 2).inv.hom a)
  rw [unitsRestriction_isoGroupCohomology_inv K P M] at hcompare
  have hrestriction : brauerRestriction P ((unitsTowerMap K M Ω 2).hom
      ((isoGroupCohomology (unitsModule K M) 2).inv.hom a)) = _ := hcompare
  rw [h, ← unitsModuleContinuousEquiv_symm_relativeToContinuous] at hrestriction
  apply relativeToContinuous_two_injective P M Ω
  rw [map_zero]
  apply (unitsModuleContinuousEquiv P Ω 2).symm.injective
  rw [map_zero, ← hrestriction]

end Langlands.GaloisCohomology
