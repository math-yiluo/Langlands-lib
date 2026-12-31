import Langlands.Endoscopy.Generic.KernelCosets
import Langlands.Endoscopy.Generic.RowFourierProof
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi

/-! # Evaluating common kernels on lattice tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory
open HarmonicAnalysis.Distribution.TensorProductProof

universe o g h b i y z
namespace KernelCosets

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

/-- The indicator of a rectangle of lattice cosets. -/
private def box (a : LatticeCoset Y × LatticeCoset Z) : SchwartzBruhat (Y × Z) :=
  SchwartzBruhat.tensor (test a.1) (test a.2)

private theorem spanBox [T2Space Y] [T2Space Z] [CompactOpenExhaustion Y]
    [CompactOpenExhaustion Z] (φ : SchwartzBruhat (Y × Z)) :
    φ ∈ Submodule.span ℂ (Set.range (box (Y := Y) (Z := Z))) := by
  let S := Submodule.span ℂ (Set.range (box (Y := Y) (Z := Z)))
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
        exact Submodule.subset_span ⟨(a,b), rfl⟩
  obtain ⟨m, u, v, rfl⟩ := exists_eq_sum_tensor φ
  exact S.sum_mem (fun j _ => pure (u j) (v j))

omit [AddCommGroup Z] [IsTopologicalAddGroup Z] in
private theorem expand {J : Type*} (t : J → SchwartzBruhat Z) (φ : SchwartzBruhat Z)
    (h : φ ∈ Submodule.span ℂ (Set.range t)) :
    ∃ m : ℕ, ∃ u : Fin m → J, ∃ c : Fin m → ℂ, φ = ∑ j, c j • t (u j) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let e := (Fintype.equivFin ↥c.support).symm
  refine ⟨_, fun j => (e j).1, fun j => c (e j).1, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_attach c.support (fun a => c a • t a)]
  exact (e.sum_comp (fun a : ↥c.support => c a.1 • t a.1)).symm

/-- A spanning family gives volume equations with coefficients valid on all
rows, together with simultaneous interpolation on finite lists of tests. -/
private theorem criterion [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [CompactOpenExhaustion Y]
    [MeasurableSpace Z] [BorelSpace Z] [CompactOpenExhaustion Z]
    {I J : Type*} (X : I → OrbitRow μ Y) (B : I → Distribution Z)
    (dY : Measure Y) [dY.IsAddHaarMeasure] {e : Y → Y → ℂ} (he : IsSelfDualBicharacter e)
    (dZ : Measure Z) [dZ.IsAddHaarMeasure] {e' : Z → Z → ℂ} (he' : IsSelfDualBicharacter e')
    (γ : ℂ) (t : J → SchwartzBruhat Z)
    (span : ∀ φ, φ ∈ Submodule.span ℂ (Set.range t))
    (h : KernelMatching.{o} (fun i => (X i).value) B (bicharacterFourierSB dY he)
      (bicharacterFourierSB dZ he') γ) :
    (∀ x : LatticeCoset Y, ∃ m : ℕ, ∃ u : Fin m → J, ∃ c : Fin m → ℂ,
      ∀ i, (X i).volume x = ∑ j, c j * B i (t (u j))) ∧
    ∀ (i : I) (V : Finset (LatticeCoset Y)) (W : Finset J),
      ∃ D : Finset I, ∃ c : I → ℂ,
        (∀ x ∈ V, γ * (X i).gauss dY he x = ∑ j ∈ D, c j * (X j).volume x) ∧
        (∀ x ∈ W, B i (bicharacterFourierSB dZ he' (t x)) = ∑ j ∈ D, c j * B j (t x)) := by
  classical
  obtain ⟨hγ, hb, Ω, τ, σ, m, p, k, hk, hp⟩ := h
  obtain ⟨matchTest, interp⟩ := rowFourier (fun i => (X i).value) B dY he dZ he' γ m p k
    hγ hk hp hb
  constructor
  · intro x
    obtain ⟨φ, hφ⟩ := matchTest (test x)
    obtain ⟨n, u, c, rfl⟩ := expand t φ (span φ)
    refine ⟨n, u, c, fun i => ?_⟩
    simpa only [value_test, map_sum, map_smul, smul_eq_mul] using hφ i
  · intro i V W
    obtain ⟨D, c, hx, hy⟩ := interp i (V.image test) (W.image t)
    refine ⟨D, c, fun x h => ?_, fun x h => hy (t x) (Finset.mem_image_of_mem _ h)⟩
    simpa only [value_test, gauss] using hx (test x) (Finset.mem_image_of_mem _ h)
end
end KernelCosets
open KernelCosets

set_option maxHeartbeats 1500000 in
/-- The common kernel criterion yields the volume and Gauss equations for
both single cosets and rectangles of cosets. -/
theorem kernelCosets : KernelCosetsStatement.{o,g,h,b,i,y,z} := by
  intro G _ _ _ _ _ μ H _ _ _ _ _ ν Y _ _ _ _ _ _ _ _ _ I X dY _ e he γ T A
  constructor
  · intro Z _ _ _ _ _ _ _ R dZ _ e' he' hm
    obtain ⟨hv, hf⟩ := criterion X (fun i => (R i).value) dY he dZ he' γ test spanCosets hm
    constructor
    · intro x
      obtain ⟨m, u, c, hc⟩ := hv x
      refine ⟨m, u, fun _ => ⟨c, fun i _ => ?_⟩⟩
      simpa only [value_test] using hc i
    · intro i V W
      obtain ⟨D, c, hx, hy⟩ := hf i V W
      refine ⟨D, c, hx, fun x h => ?_⟩
      simpa only [gauss, value_test] using hy x h
  · intro F _ _ _ _ ψ K _ _ _ _ _ ρ Z _ _ _ _ _ _ _ _ P _ _ _ _ _ _ _ _ R S β β'
      ha na dR hb nb dS ht nt dU a b' U hm h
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
    let := compactOpenExhaustion_of_finiteDimensional F (Z × P)
    let t := isSelfDualBicharacter_pairingCharacter ψ ht nt
    obtain ⟨hv, hf⟩ := criterion X (fun i => Distribution.tensor (R i).value (S i).value)
      dY he dU.measure t γ box spanBox h
    constructor
    · intro x
      obtain ⟨m, u, c, hc⟩ := hv x
      refine ⟨m, fun j => (u j).1, fun j => (u j).2, fun _ => ⟨c, fun i _ => ?_⟩⟩
      simpa only [box, Distribution.tensor_apply_tensor, value_test] using hc i
    · intro i V W
      obtain ⟨D, c, hx, hy⟩ := hf i V W
      refine ⟨D, c, hx, fun x h => ?_⟩
      have prod (u : SchwartzBruhat Z) (v : SchwartzBruhat P) :
          bicharacterFourierSB dU.measure t (SchwartzBruhat.tensor u v) =
            SchwartzBruhat.tensor (bicharacterFourierSB dR.measure a u)
              (bicharacterFourierSB dS.measure b' v) := by
        ext z
        change bicharacterFourier dU.measure (pairingCharacter ψ (prodBilinForm β β'))
          (SchwartzBruhat.tensor u v) z = _
        rw [hm]
        exact bicharacterFourier_prodBilinForm ψ β β' dR.measure dS.measure u v z
      simpa only [box, prod, Distribution.tensor_apply_tensor, value_test, gauss] using hy x h

end Langlands.Endoscopy.Generic
