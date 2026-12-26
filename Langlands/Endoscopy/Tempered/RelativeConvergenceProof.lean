import Langlands.Endoscopy.Tempered.RelativeConvergenceStatement
import Langlands.Endoscopy.Tempered.RelativeDensityProof
import Langlands.Endoscopy.Tempered.WeightedOrbitConvergenceProof
import Langlands.Endoscopy.Tempered.ExponentialOrbitProof
import Langlands.Endoscopy.Tempered.SubalgebraChartProof
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.Analysis.UltrametricMatrixPower
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Relative density and the modulus of a filtration stabilizer -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis
  HarmonicAnalysis.UnitConjugation NormedSpace Filter
namespace RelativeConvergence

private theorem analytic
    {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    [IsUltrametricDist A] [CompleteSpace A]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [MulAction G Y] (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (hρ : Function.Injective ρ) (he : 0 ∈ e.source)
    (h₀ : e 0 = 1) (hrep : ∀ x ∈ e.source, ρ (e x) = exp (i x))
    (ha : ∀ (g : G) (y : Y), i (g • y) = ρ g * i y * ρ g⁻¹)
    (S : Subalgebra F A) (P : Subgroup G) (U V : Submodule F Y)
    [LocallyCompactSpace P] [SecondCountableTopology P] [hU : IsModuleTopology F U]
    (hc : IsClosed (S : Set A)) (hp : ∀ g, g ∈ P ↔ ρ g ∈ S) (hu : ∀ y, y ∈ U ↔ i y ∈ S)
    (hV : ∀ (g : P) (v : V), g.val • v.val ∈ V) (x : V)
    (hl : ∀ z : V, ∃ y : U, i x * i y - i y * i x = i z) :
    (∀ᶠ z : V in 𝓝 x, z.val ∈ orbit G x.val) ∧
    ∀ (g : P) (T : U ≃ₗ[F] U), (∀ y, (T y).val = g.val • y.val) →
      modularCharacter g = distribHaarChar F (LinearEquiv.det T) := by
  obtain ⟨f, hf, hf₀, hf'⟩ := subalgebraChart i ρ e he h₀ hrep S P U hc
    (Eventually.of_forall hp) hu
  let j := i.comp U.subtypeL
  have hrep' (y : U) (hy : y ∈ f.source) : ρ (f y).val = exp (j y) := by
    rw [(hf' y hy).2]
    exact hrep _ (hf' y hy).1
  constructor
  · refine exponentialOrbit j (i.comp V.subtypeL) x {z | z.val ∈ orbit G x.val}
      (hi.comp Topology.IsEmbedding.subtypeVal) hl ?_
    have hball : ∀ᶠ y in 𝓝 (0 : U), j y ∈ Metric.eball 0 (expSeries F A).radius :=
      (j.continuous.tendsto 0).eventually (p := fun a => a ∈ Metric.eball 0 (expSeries F A).radius)
        (by rw [map_zero]; exact Metric.eball_mem_nhds _ (exponentialPositiveRadius F A))
    filter_upwards [f.open_source.mem_nhds hf, hball] with y hy hb
    have hn : -j y ∈ Metric.eball 0 (expSeries F A).radius := by simpa [Metric.mem_eball] using hb
    have hinv : ρ (f y).val⁻¹ = exp (-j y) := by
      have h₁ : exp (-j y) * ρ (f y).val = 1 := by
        rw [hrep' y hy, ← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_left hn hb,
          neg_add_cancel, exp_zero]
      calc
        _ = exp (-j y) * ρ (f y).val * ρ (f y).val⁻¹ := by rw [h₁, one_mul]
        _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    refine ⟨⟨_, hV (f y)⁻¹ x⟩, ⟨(f y).val⁻¹, rfl⟩, ?_⟩
    change i ((f y).val⁻¹ • x.val) = exp (-j y) * i x.val * exp (j y)
    rw [ha, hinv, inv_inv, hrep' y hy]
  · intro g T ht
    refine exponentialModulus j (ρ.comp P.subtype) f (hi.comp Topology.IsEmbedding.subtypeVal)
      (hρ.comp Subtype.val_injective) hf hf₀ hrep' g T ?_
    intro y
    change i (T y).val = _
    rw [ht, ha]
    rfl

section Algebra
variable {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix ι ι E)ˣ} {L : Submodule F (Matrix ι ι E)} [MulAction G L]
    {W : ℤ → Submodule E (ι → E)} {P : Subgroup G}

private def algebra (W : ℤ → Submodule E (ι → E)) : Subalgebra E (Matrix ι ι E) :=
  (weightMaps W 0).toSubalgebra (by intro a v hv; simpa using hv)
    fun x y ha hb => weightMaps_mul (W := W) (k := 0) (l := 0) (u := x) (v := y) ha hb

private theorem preserves (ha : ∀ (g : G) (z : L), (g • z).val = g.val.val * z.val * (g.val⁻¹).val)
    (hp : ∀ g : G, g ∈ P ↔ g.val.val ∈ weightMaps W 0) (k : ℤ) (g : P)
    (v : relativeStep W L k) : g.val • v.val ∈ relativeStep W L k := by
  change (g.val • v.val).val ∈ weightMaps W k
  rw [ha]
  have h : v.val.val ∈ weightMaps W k := v.property
  have hi : (g.val.val⁻¹).val ∈ weightMaps W 0 := (hp _).mp (P.inv_mem g.property)
  simpa only [zero_add, add_zero] using weightMaps_mul (weightMaps_mul ((hp _).mp g.property) h) hi

private def conjugate (ha : ∀ (g : G) (z : L), (g • z).val = g.val.val * z.val * (g.val⁻¹).val)
    (hp : ∀ g : G, g ∈ P ↔ g.val.val ∈ weightMaps W 0) (k : ℤ) (g : P) :
    relativeStep W L k ≃ₗ[F] relativeStep W L k where
  toFun z := ⟨_, preserves ha hp k g z⟩
  invFun z := ⟨_, preserves ha hp k g⁻¹ z⟩
  left_inv z := Subtype.ext (inv_smul_smul g.val z.val)
  right_inv z := Subtype.ext (smul_inv_smul g.val z.val)
  map_add' z t := by
    apply Subtype.ext
    apply Subtype.ext
    change (g.val • (z.val + t.val)).val = (g.val • z.val).val + (g.val • t.val).val
    simp only [ha, Submodule.coe_add, mul_add, add_mul]
  map_smul' c z := by
    apply Subtype.ext
    apply Subtype.ext
    change (g.val • (c • z.val)).val = c • (g.val • z.val).val
    simp only [ha, Submodule.coe_smul_of_tower, mul_smul_comm, smul_mul_assoc]

end Algebra

end RelativeConvergence
open RelativeConvergence

open scoped Matrix.Norms.Elementwise
attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField E]
  [IsUltrametricDist E]

private local instance supRing : NormedRing (Matrix ι ι E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι E)),
    (inferInstance : Ring (Matrix ι ι E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] :
    NormedAlgebra F (Matrix ι ι E) :=
  { (inferInstance : Algebra F (Matrix ι ι E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end

attribute [local instance] supRing supAlgebra supComplete

set_option maxHeartbeats 1200000 in
/-- Apply weighted convergence in step two using the local chart on step zero. -/
theorem relativeConvergence : RelativeConvergenceStatement := by
  intro F E ι _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ _ _ L _ e ha he h₀ hrep W P _ hp t ht hcL hd
    x₀ hx hy H _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν
  let R := relativeStep W L
  let x : R 2 := ⟨x₀,hx⟩
  obtain ⟨hl,hw⟩ := relativeDensity W L t ht hcL hd x hy
  let _ : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  let _ : IsModuleTopology F (Matrix ι ι E) := isModuleTopology_matrix F _ _
  let _ : IsModuleTopology F L := isModuleTopology_submodule _
  let _ : LocallyCompactSpace L := locallyCompactSpace_of_finiteDimensional F _
  let _ : SecondCountableTopology L := secondCountableTopology_of_finiteDimensional F _
  have hU : IsModuleTopology F (R 0) := isModuleTopology_submodule _
  let _ : IsModuleTopology F (R 2) := isModuleTopology_submodule _
  have hρ : Continuous (fun g : G => g.val.val) := Units.continuous_val.comp continuous_subtype_val
  let _ : ContinuousSMul G L := by
    constructor
    refine Topology.IsEmbedding.subtypeVal.continuous_iff.mpr ?_
    change Continuous (fun p : G × L => (p.1 • p.2).val)
    simp only [ha]
    exact ((hρ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
      (hρ.comp continuous_fst.inv)
  let S := (algebra W).restrictScalars F
  have hc : IsClosed (S : Set (Matrix ι ι E)) := isClosed_submodule S.toSubmodule
  have hP : IsClosed (P : Set G) := by
    convert hc.preimage hρ using 1
    exact Set.ext hp
  let _ : LocallyCompactSpace P := hP.locallyCompactSpace
  let _ : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set G)
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  have hinj : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  obtain ⟨hopen, hmod⟩ := analytic (F := F) (A := Matrix ι ι E) (Y := L) (G := G) (hU := hU)
    L.subtypeL ρ e Topology.IsEmbedding.subtypeVal hinj he h₀ hrep ha S P (R 0) (R 2)
    hc hp (fun _ => Iff.rfl) (preserves ha hp 2) x hl
  obtain ⟨w, hw, hpos, htrans⟩ := hw
  refine weightedOrbitConvergence G x.val P hP (F := F) (V := R 2) Subtype.val
    (isClosed_submodule (R 2)).isClosedEmbedding_subtypeVal w hw ⟨x, hpos, hopen⟩ ?_ dg dh ν hν
  intro g
  let T := fun k => conjugate ha hp k g
  refine ⟨T 2, fun _ => rfl, ?_⟩
  rw [hmod g (T 0) (fun _ => rfl)]
  exact htrans g.val.val (T (-1)) (T 0) (T 2) (fun z => ha _ z.val) (fun z => ha _ z.val)
    (fun z => ha _ z.val)

end Langlands.Endoscopy.Tempered
