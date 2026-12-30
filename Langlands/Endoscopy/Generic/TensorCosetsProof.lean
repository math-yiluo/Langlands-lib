import Langlands.Endoscopy.Generic.TensorCosets
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi

/-! # Reduction to rectangular cosets -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory
open HarmonicAnalysis.Distribution.TensorProductProof

universe g h k l n
namespace TensorCosets

/-- A finite subset of the range of a map is the image of a finite set. -/
private theorem selectFinite {ι E : Type*} (f : ι → E) (S : Finset E)
    (h : (S : Set E) ⊆ Set.range f) : ∃ T : Finset ι, f '' (T : Set ι) = (S : Set E) := by
  rw [← Set.image_univ] at h
  obtain ⟨T, -, hT, eq⟩ := S.finite_toSet.exists_subset_finite_image_eq h
  exact ⟨hT.toFinset, by rw [hT.coe_toFinset, eq]⟩
section
variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- The indicator test of a lattice coset. -/
private def test (a : LatticeCoset Y) : SchwartzBruhat Y :=
  latticeCosetTest a.L a.openL a.compactL a.center

private theorem spanCosets [CompactOpenExhaustion Y] (φ : SchwartzBruhat Y) :
    φ ∈ Submodule.span ℂ (Set.range (test (Y := Y))) := by
  obtain ⟨W, hW, hinv⟩ := exists_nhds_add_eq_of_mem_schwartzBruhatSubmodule φ.property
  obtain ⟨L, hc, ho, hL⟩ := CompactOpenExhaustion.exists_subset W hW
  have hφ : φ ∈ Submodule.span ℂ (Set.range (latticeCosetTest L ho hc)) := by
    have h := latticeCosetSpan L ho hc
    unfold LatticeCosetSpanStatement at h
    rw [h]
    exact hinv L hL
  refine Submodule.span_mono ?_ hφ
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨x, L, ho, hc⟩, rfl⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [MulAction G Y]

omit [AddCommGroup Y] [IsTopologicalAddGroup Y] in
/-- The distribution of a row evaluated on a test is its weighted orbital sum. -/
private theorem eval (A : OrbitRow μ Y) (φ : SchwartzBruhat Y) :
    A.value φ = A.sumOn φ := by
  simp only [OrbitRow.value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- A row evaluated on a coset indicator is its `volume` entry. -/
private theorem value_test (A : OrbitRow μ Y) (a : LatticeCoset Y) :
    A.value (test a) = A.volume a := by
  rw [eval, OrbitRow.volume]
  apply congrArg A.sumOn
  funext y
  rw [test, latticeCosetTest, Hecke.TestFunction.characteristic_apply]

/-- A row evaluated on the Fourier transform of a coset indicator is its `gauss`
entry. -/
private theorem gauss [MeasurableSpace Y] [BorelSpace Y] (A : OrbitRow μ Y)
    (dY : Measure Y) [dY.IsAddHaarMeasure] {e : Y → Y → ℂ}
    (he : IsSelfDualBicharacter e) (a : LatticeCoset Y) :
    A.value (bicharacterFourierSB dY he (test a)) = A.gauss dY he a := by
  rw [eval, OrbitRow.gauss]
  exact congrArg A.sumOn (funext (fourierLatticeCoset dY he a.L a.openL a.compactL a.center))

variable {Z : Type*} [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]

private def rect (x : LatticeCoset Y × LatticeCoset Z) : LatticeCoset (Y × Z) :=
  ⟨(x.1.center, x.2.center), x.1.L.prod x.2.L, x.1.openL.prod x.2.openL,
    x.1.compactL.prod x.2.compactL⟩

private theorem test_rect (x : LatticeCoset Y × LatticeCoset Z) :
    test (rect x) = SchwartzBruhat.tensor (test x.1) (test x.2) := by
  ext ⟨y,z⟩
  change test (rect x) (y,z) = test x.1 y * test x.2 z
  have h : (y,z) ∈ Homeomorph.addLeft (rect x).center '' ((rect x).L : Set (Y × Z)) ↔
      y ∈ Homeomorph.addLeft x.1.center '' (x.1.L : Set Y) ∧
      z ∈ Homeomorph.addLeft x.2.center '' (x.2.L : Set Z) := by
    constructor
    · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, e⟩
      exact ⟨⟨u,hu,congrArg Prod.fst e⟩, ⟨v,hv,congrArg Prod.snd e⟩⟩
    · rintro ⟨⟨u,hu,rfl⟩, ⟨v,hv,rfl⟩⟩
      exact ⟨(u,v), ⟨hu,hv⟩, rfl⟩
  simp only [test, latticeCosetTest, Hecke.TestFunction.characteristic_apply, Set.indicator, h]
  split_ifs <;> simp_all

variable [T2Space Y] [T2Space Z] [CompactOpenExhaustion Y] [CompactOpenExhaustion Z]

set_option maxHeartbeats 700000 in
private theorem spans (φ : SchwartzBruhat (Y × Z)) :
    ∃ V : Finset (LatticeCoset Y × LatticeCoset Z),
      φ ∈ Submodule.span ℂ ((test ∘ rect) '' (V : Set (LatticeCoset Y × LatticeCoset Z))) := by
  let f := test ∘ (rect (Y := Y) (Z := Z))
  let S := Submodule.span ℂ (Set.range f)
  have pure (u : SchwartzBruhat Y) (v : SchwartzBruhat Z) :
      SchwartzBruhat.tensorBilinear u v ∈ S := by
    induction spanCosets u using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simpa [map_add] using S.add_mem hx hy
    | smul c x _ hx => simpa using S.smul_mem c hx
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction spanCosets v using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => simpa [map_add] using S.add_mem hx hy
      | smul c x _ hx => simpa using S.smul_mem c hx
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact Submodule.subset_span ⟨(a,b), test_rect (a,b)⟩
  have h : φ ∈ S := by
    obtain ⟨m, u, v, rfl⟩ := exists_eq_sum_tensor φ
    exact S.sum_mem (fun i _ => pure (u i) (v i))
  obtain ⟨s, hs, hφs⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨V, hV⟩ := selectFinite f s hs
  exact ⟨V, hV.symm ▸ hφs⟩

end

end TensorCosets
open TensorCosets

set_option maxHeartbeats 1200000 in
theorem tensorCosets : TensorCosetsStatement.{g,h,k,l,n} := by
  intro F _ _ _ _ ψ G _ _ _ _ _ μ H _ _ _ _ _ ν K _ _ _ _ _ ρ L _ _ _ _ _ κ
    Y _ _ _ _ _ Z _ _ _ _ _ _ _ _ P _ _ _ _ _ _ _ _ _ R X A B T dY e he β β'
    ha na dA hb nb dB ht nt dT γ a b hmeas hT hvol hint
  let := t2Space_of_finiteDimensional F Z
  let := t2Space_of_finiteDimensional F P
  let := IsModuleTopology.isTopologicalAddGroup F Z
  let := IsModuleTopology.isTopologicalAddGroup F P
  let := secondCountableTopology_of_finiteDimensional F Z
  let := secondCountableTopology_of_finiteDimensional F P
  let := locallyCompactSpace_of_finiteDimensional F Z
  let := locallyCompactSpace_of_finiteDimensional F P
  let := compactOpenExhaustion_of_finiteDimensional F Z
  let := compactOpenExhaustion_of_finiteDimensional F P
  have hv (i : R) (x : LatticeCoset Z × LatticeCoset P) :
      (T i).value (test (rect x)) = (A i).volume x.1 * (B i).volume x.2 := by
    rw [hT, test_rect, Distribution.tensor_apply_tensor, value_test, value_test]
  constructor
  · intro y
    obtain ⟨m,u,v,hs⟩ := hvol y
    refine ⟨m, fun j => rect (u j, v j), ?_⟩
    intro S
    obtain ⟨c,hc⟩ := hs S
    refine ⟨c, fun i hi => (hc i hi).trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    rw [← value_test (T i), hv]
  intro i U V
  classical
  choose W hw using fun x : LatticeCoset (Z × P) => spans (test x)
  obtain ⟨S,c,src,tgt⟩ := hint i U (V.biUnion W)
  refine ⟨S,c,src,?_⟩
  let t := isSelfDualBicharacter_pairingCharacter ψ ht nt
  let FT := bicharacterFourierSB dT.measure t
  let FA := bicharacterFourierSB dA.measure a
  let FB := bicharacterFourierSB dB.measure b
  have prod (u : SchwartzBruhat Z) (v : SchwartzBruhat P) :
      FT (SchwartzBruhat.tensor u v) = SchwartzBruhat.tensor (FA u) (FB v) := by
    ext x
    change bicharacterFourier dT.measure (pairingCharacter ψ (prodBilinForm β β'))
      (SchwartzBruhat.tensor u v) x = _
    rw [hmeas]
    exact bicharacterFourier_prodBilinForm ψ β β' dA.measure dB.measure u v x
  let D : Distribution (Z × P) := (T i).value.comp FT
  let E : Distribution (Z × P) := ∑ j ∈ S, c j • (T j).value
  have agree (x : LatticeCoset Z × LatticeCoset P) (hx : x ∈ V.biUnion W) :
      D (test (rect x)) = E (test (rect x)) := by
    have h := tgt x hx
    simp only [D, E, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hv]
    rw [hT, test_rect, prod, Distribution.tensor_apply_tensor, gauss, gauss]
    exact h
  intro x hx
  have h : D (test x) = E (test x) := by
    have hmem := hw x
    generalize test x = φ at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      exact agree w (Finset.mem_biUnion.mpr ⟨x,hx,hw⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, map_smul, hy]
  simpa only [D, E, FT, t, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, value_test, gauss] using h

end Langlands.Endoscopy.Generic
