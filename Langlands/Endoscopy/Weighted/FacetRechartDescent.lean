import Langlands.Endoscopy.Weighted.FacetTameToralLatticeProof
import Langlands.Endoscopy.Weighted.FacetTameSplitFieldProof
import Langlands.Endoscopy.Weighted.FacetToralDetectionProof
import Langlands.Endoscopy.Weighted.FacetCrossExtension

/-! # Moving a split bound back to a realized chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.LeadingMotion

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open Langlands.Geometry.Building Langlands.GroupScheme.GaloisPointComparison
open Henniart.Laumon ToralDescent
open scoped CategoryTheory.MonObj RationalLie ValuativeRel GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {S U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {M : Chart S P}
  {W : Words U} {q q' : Transport S k} {w : ToralPoint D ℚ} {N : ℕ}

local notation "K" => SeparableClosure F

private theorem common_field {E : Chart S P} (ht : M.Realizes q) (ht' : E.Realizes q') :
    ∃ (l : Type u) (_ : Field l) (_ : ValuativeRel l) (_ : TopologicalSpace l)
      (_ : IsNonarchimedeanLocalField l) (_ : Algebra F l) (_ : FiniteDimensional F l)
      (_ : IsGalois F l) (e : ℕ) (j : l →ₐ[F] K),
      IsValuationExtension F l ∧ IsRamificationIndex F l e ∧ ¬ ringChar 𝓀[F] ∣ e ∧
      M.RationalOver j ∧ E.RationalOver j := by
  obtain ⟨a, ha⟩ := M.exists_kummerField_rationalOver ht
  obtain ⟨b, hb⟩ := E.exists_kummerField_rationalOver ht'
  let n := TameIndex.mul (CharP.char_is_prime k (ringChar k)) a b
  let := LocalField.FiniteExtension.normedField F (B.kummerField n)
  let iV : ValuativeRel (B.kummerField n) :=
    LocalField.FiniteExtension.valuativeRel F (B.kummerField n)
  have iL : IsNonarchimedeanLocalField (B.kummerField n) :=
    LocalField.FiniteExtension.isLocalField F (B.kummerField n)
  have : ValuativeExtension F (B.kummerField n) :=
    Langlands.GaloisCohomology.Local.spectral_valuativeExtension F (B.kummerField n)
  obtain ⟨e, he, hen⟩ := kummer_exists_ramificationIndex_dvd B n
  refine ⟨B.kummerField n, inferInstance, iV, inferInstance, iL, inferInstance, inferInstance,
    inferInstance, e, (B.kummerField n).val,
    LocalField.FiniteExtension.algebraMap_vle_iff F (B.kummerField n), he, ?_, ?_, ?_⟩
  · have : CharP 𝓀[F] (ringChar k) :=
      charP_of_injective_ringHom A.residue.symm.toRingHom.injective (ringChar k)
    rw [ringChar.eq 𝓀[F] (ringChar k)]
    exact fun hd => n.prop.2 (hd.trans hen)
  · have hfix (σ : Gal(K/F)) (hσ : ∀ z : B.kummerField n,
        σ ((B.kummerField n).val z) = (B.kummerField n).val z) :
        σ ∈ (B.kummerField a).fixingSubgroup :=
      IntermediateField.fixingSubgroup_le (B.kummerField_mono (m := n)
        (dvd_mul_right a.val b.val)) ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
          fun z hz => hσ ⟨z, hz⟩)
    exact ⟨fun σ hσ => (ha σ (hfix σ hσ)).1, fun σ hσ => (ha σ (hfix σ hσ)).2⟩
  · have hfix (σ : Gal(K/F)) (hσ : ∀ z : B.kummerField n,
        σ ((B.kummerField n).val z) = (B.kummerField n).val z) :
        σ ∈ (B.kummerField b).fixingSubgroup :=
      IntermediateField.fixingSubgroup_le (B.kummerField_mono (m := n)
        (dvd_mul_left b.val a.val)) ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
          fun z hz => hσ ⟨z, hz⟩)
    exact ⟨fun σ hσ => (hb σ (hfix σ hσ)).1, fun σ hσ => (hb σ (hfix σ hσ)).2⟩

private theorem toral_move (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn : M.NormalizedBy W) (ht : M.Realizes q) (hM : M.MaxApartment)
    {g : GeometricLie.Points K M.G} (ht' : (M.rechart g).Realizes q') (hw : q'.Position w) :
    ∃ p : rationalPoints M.G, ∀ X : ToralPoint D K,
      (∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F K (X χ)) →
      (M.rechart g).splitBound w 0 (M.geometricAdjoint p (M.expand (X, 0))) := by
  obtain ⟨𝔅, hV, hU⟩ := bruhatTitsCompletionCertificate.{u}
  obtain ⟨l, _, _, _, _, _, _, _, e, j, hval, he, he', hrat, hrat'⟩ := common_field ht ht'
  obtain ⟨ρ, hρ⟩ := galoisBuildingAction 𝔅 hV F l hval M.G M.redG
  obtain ⟨emb, hemb⟩ := tameBuildingDescent 𝔅 hV hU F l hval e he he' M.G M.redG ρ hρ
  let hG := isConnectedReductive_baseChanged F l M.G M.redG
  let hP := (hV l (baseChanged F l M.G) hG).affineRootSystem.apartmentAxioms
  obtain ⟨y, hy, hlat⟩ := facetTameSplitFixedPoint_of_fullLattice kpLieGaloisTransport
    (facetTameSplitFullLattice_of_chevalley facetChevalleyDescent kpSplitChevalleyLattices)
    𝔅 hV hU hp hr (hn.rechart g) ht' hw l e j hval he he' hrat' ρ hρ hP
      (kpAdjointCompatible 𝔅 hV hU l _ hG hP)
  obtain ⟨yF, rfl⟩ : y ∈ Set.range emb := by rw [hemb.range_eq]; exact hy
  obtain ⟨a, x, rfl⟩ := (𝔅.buildingData F M.G M.redG).exists_smul_apartmentMap yF
  obtain ⟨m, hm⟩ := facetTameToralLattice hp hr hn ht hM 𝔅 hV hU l e j hval he he' hrat
    ρ hρ emb hemb x
  refine ⟨a * m⁻¹, ?_⟩
  simp only [Chart.rechart_bound]
  refine integral_span M w ((adjoint M.G K g⁻¹).comp (M.geometricAdjoint (a * m⁻¹))) ?_
  intro cochar
  obtain ⟨Z, hZ, hz⟩ := hm cochar
  have h := hlat 0 (GenericLie.adjoint 𝒪[l] (rationalExtend F l M.G a) Z)
  rw [Rat.cast_zero, mul_zero, hemb.equivariant] at h
  have h' := h.mpr (adjoint_mem M 𝔅 hV hU (rationalExtend F l M.G a) hZ)
  change (M.rechart g).splitBound w 0
    (geometric M j (GenericLie.adjoint 𝒪[l] (rationalExtend F l M.G a) Z)) at h'
  rw [geometric_adjoint, hz, Chart.rechart_bound] at h'
  rw [LinearMap.comp_apply, map_mul, Module.End.mul_apply]
  exact h'

/-- A rational change of point suffices to express all the split bounds of a
position in the changed chart by a single rational position of the original chart. -/
theorem rechart_bounds (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hn : M.NormalizedBy W) (ht : M.Realizes q) (hM : M.MaxApartment)
    {g : GeometricLie.Points K M.G} (ht' : (M.rechart g).Realizes q') (hw : q'.Position w) :
    ∃ (z : ToralPoint D ℚ) (p : rationalPoints M.G),
      ∀ d X, (M.rechart g).splitBound w d (M.geometricAdjoint p X) ↔ M.splitBound z d X := by
  obtain ⟨p, hp'⟩ := toral_move hp hr hn ht hM ht' hw
  let b := Lie.affineMap M.G (Algebra.ofId F K) (AffineWeil.sectionsCoeffEquiv F M.G p)
  have hb : M.geometricAdjoint p = adjoint M.G K b := rfl
  simp only [Chart.rechart_bound, hb] at hp'
  obtain ⟨z, hz⟩ := facetToralDetection hp hr hn w (g⁻¹ * b)
    (fun X hX => by rw [map_mul, Module.End.mul_apply]; exact hp' X hX)
  refine ⟨z, p, fun d X => ?_⟩
  rw [Chart.rechart_bound, hb, ← hz, map_mul, Module.End.mul_apply]

end Langlands.Endoscopy.Weighted.Facet.LeadingMotion
