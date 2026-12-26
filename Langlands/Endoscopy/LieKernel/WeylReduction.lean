import Langlands.Endoscopy.LieKernel.Weyl
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped ENNReal NNReal

universe u

section Abstract

variable {I : Type*} [Fintype I] {E : Type*} [MeasurableSpace E]
  {X Y : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

/-- Integration of an integrable function against a finite positive combination of
pushforwards of weighted product measures, computed as iterated integrals. -/
theorem integral_eq_sum_of_eq_sum_map (dx : Measure E) (mX : ∀ i, Measure (X i))
    [∀ i, SFinite (mX i)] (ν : ∀ i, Measure (Y i)) [∀ i, SFinite (ν i)]
    (ρ : ∀ i, X i → ℝ≥0) (hρ : ∀ i, Measurable (ρ i))
    (p : ∀ i, X i × Y i → E) (hp : ∀ i, Measurable (p i)) (c : I → ℝ≥0) (hc : ∀ i, c i ≠ 0)
    (h : dx = ∑ i, (c i : ℝ≥0∞) •
      (((mX i).withDensity (fun z => ρ i z)).prod (ν i)).map (p i))
    (Φ : E → ℂ) (hΦ : Integrable Φ dx) :
    (∀ i, Integrable (fun z => ((ρ i z : ℝ) : ℂ) * ∫ y, Φ (p i (z, y)) ∂ν i) (mX i)) ∧
      ∫ e, Φ e ∂dx = ∑ i, ((c i : ℝ) : ℂ) *
        ∫ z, ((ρ i z : ℝ) : ℂ) * ∫ y, Φ (p i (z, y)) ∂ν i ∂mX i := by
  have hc' : ∀ i, (c i : ℝ≥0∞) ≠ 0 := fun i => ENNReal.coe_ne_zero.mpr (hc i)
  have hint : ∀ i,
      Integrable Φ ((((mX i).withDensity (fun z => ρ i z)).prod (ν i)).map (p i)) := by
    intro i
    have h1 := hΦ
    rw [h, integrable_finsetSum_measure] at h1
    exact (integrable_smul_measure (hc' i) ENNReal.coe_ne_top).1 (h1 i (Finset.mem_univ i))
  have hcomp : ∀ i,
      Integrable (Φ ∘ p i) (((mX i).withDensity (fun z => ρ i z)).prod (ν i)) := fun i =>
    (integrable_map_measure (hint i).aestronglyMeasurable (hp i).aemeasurable).1 (hint i)
  have hfun : ∀ i z, (ρ i z) • ∫ y, Φ (p i (z, y)) ∂ν i =
      ((ρ i z : ℝ) : ℂ) * ∫ y, Φ (p i (z, y)) ∂ν i := fun i z => by
    rw [NNReal.smul_def, Complex.real_smul]
  have hsmul : ∀ i,
      Integrable (fun z => ((ρ i z : ℝ) : ℂ) * ∫ y, Φ (p i (z, y)) ∂ν i) (mX i) := by
    intro i
    have h2 := (hcomp i).integral_prod_left
    rw [integrable_withDensity_iff_integrable_smul (hρ i)] at h2
    simpa only [Function.comp_apply, hfun] using h2
  refine ⟨hsmul, ?_⟩
  rw [h, integral_finsetSum_measure (fun i _ =>
    (integrable_smul_measure (hc' i) ENNReal.coe_ne_top).2 (hint i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_map (hp i).aemeasurable (hint i).aestronglyMeasurable,
    integral_prod (fun x => Φ (p i x)) (hcomp i), integral_withDensity_eq_integral_smul (hρ i)]
  simp only [hfun, ENNReal.coe_toReal, Complex.real_smul]

end Abstract

section Transport

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Orbit measures on equal subgroups with the same subgroup measure in the ambient group
integrate descended functions identically. -/
theorem integral_descend_congr_of_eq {dg : Measure Γ} {H K : Subgroup Γ} (hHK : H = K)
    (mH : SimultaneousTransfer.OrbitMeasure dg H) (mK : SimultaneousTransfer.OrbitMeasure dg K)
    (hdh : mH.dh.map Subtype.val = mK.dh.map Subtype.val) (φ : Γ → ℂ)
    (hφH : ∀ h : H, ∀ g, φ (h.val * g) = φ g) (hφK : ∀ k : K, ∀ g, φ (k.val * g) = φ g) :
    ∫ q, descend H φ hφH q ∂mH.ν = ∫ q, descend K φ hφK q ∂mK.ν := by
  subst hHK
  have hemb : MeasurableEmbedding (Subtype.val : H → Γ) :=
    MeasurableEmbedding.subtype_coe mH.closed.measurableSet
  have hdd : mH.dh = mK.dh := by
    rw [← hemb.comap_map mH.dh, ← hemb.comap_map mK.dh, hdh]
  have hνν : mH.ν = mK.ν := by
    revert hdd
    obtain ⟨hcl, dh, ν, hν⟩ := mH
    obtain ⟨-, dh', ν', hν'⟩ := mK
    intro hdd
    dsimp only at hdd ⊢
    subst hdd
    have : ν.Regular := hν.regular
    exact TraceFormula.IsCompatible.eq_of_integral_quotientAverageReal hcl hν' (fun f =>
      hν.integral_quotientAverageReal f f.continuous f.hasCompactSupport)
  rw [hνν]

end Transport

section Kernel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}


/-- Self-dual measures on finite-dimensional spaces with the module topology are s-finite. -/
theorem sFinite_selfDualMeasure (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    (e : V → V → ℂ) : SFinite (selfDualMeasure e) := by
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := IsModuleTopology.isTopologicalAddGroup F V
  unfold selfDualMeasure
  split_ifs with h
  · have := h.choose_spec.1
    infer_instance
  · infer_instance

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Self-dual measures on finite-dimensional spaces with the module topology are finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_selfDualMeasure (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V]
    [BorelSpace V] (e : V → V → ℂ) : IsFiniteMeasureOnCompacts (selfDualMeasure e) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  unfold selfDualMeasure
  split_ifs with h
  · have := h.choose_spec.1
    infer_instance
  · infer_instance

/-- The quotient measures of an orbit measure system are s-finite. -/
theorem sFinite_measures_ν (dg : Ambient G) (m : Measures G dg) (x : Space G)
    (hx : Regular G x) : SFinite (m x hx).ν := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := leftQuotient_locallyCompactSpace (torus G x)
  have := TraceFormula.leftQuotient_secondCountableTopology (torus G x)
  have : (m x hx).ν.Regular := (m x hx).compat.regular
  infer_instance

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
/-- A point whose torus is the torus of `x` is fixed by the torus of `x`. -/
theorem smul_eq_of_torus_eq {x z : Space G} (hxz : torus G z = torus G x)
    (t : rationalPoints G) (ht : t ∈ torus G x) : t • z = z := by
  rw [← hxz] at ht
  exact ht

/-- Orbital integrals at a point with the same torus as `x`, computed on the quotient
by the torus of `x` with its coherent orbit measure. -/
theorem orbitalIntegral_eq_of_torus_eq {dg : Ambient G} {m : Measures G dg}
    (hcoh : CoherentMeasures G dg m) {x z : Space G} (hx : Regular G x) (hz : Regular G z)
    (hxz : torus G z = torus G x) (f : Space G → ℂ)
    (hf : ∀ t : torus G x, ∀ g : rationalPoints G, f ((t.val * g)⁻¹ • z) = f (g⁻¹ • z)) :
    ActionOrbital.orbitalIntegral (rationalPoints G) z (m z hz).ν f =
      ∫ q, descend (torus G x) (fun g => f (g⁻¹ • z)) hf q ∂(m x hx).ν := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hs : SendsTorus G z x 1 := fun t => by simp [hxz]
  have hdh := hcoh z x hz hx 1 hs
  simp only [one_mul, inv_one, mul_one] at hdh
  exact integral_descend_congr_of_eq hxz (m z hz) (m x hx) hdh _ _ hf

/-- The Weyl sum for a test times an invariant function, from the decomposition of the
self-dual measure into pushforwards along orbit maps of Cartans. -/
theorem weylSum_of_eq_sum_map (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (N : P.Normalization) (C : Cartans G)
    (ρ : ∀ i, Cartan G (C.point i) → ℝ≥0) (hρ : ∀ i, Measurable (ρ i))
    (orb : ∀ i, Cartan G (C.point i) × LeftQuotient (torus G (C.point i)) → Space G)
    (horbm : ∀ i, Measurable (orb i))
    (horb : ∀ i z g, orb i (z, Quotient.mk _ g) = g⁻¹ • z.val)
    (hw : ∀ i, weylOrder G (C.point i) ≠ 0)
    (hae : ∀ i, ∀ᵐ z ∂P.dZ (C.point i), Regular G z.val ∧
      torus G z.val = torus G (C.point i) ∧
        (ρ i z : ℝ) = N.b z.val / N.a * lieDiscriminantFactor F z.val ^ 2)
    (hmap : P.dx = ∑ i, (((weylOrder G (C.point i) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
      (((P.dZ (C.point i)).withDensity (fun z => ρ i z)).prod
        (P.measures (C.point i) (C.regular i)).ν).map (orb i))
    (f : SchwartzBruhat (Space G)) (h : Space G → ℂ)
    (hh : ∀ (g : rationalPoints G) z, h (g • z) = h z)
    (hint : Integrable (fun z => f.val z * h z) P.dx) :
    P.WeylSum C (fun z => (↑(N.b z / N.a * lieDiscriminantFactor F z) : ℂ) * P.J z f * h z)
      (∫ z, f.val z * h z ∂P.dx) := by
  have : ∀ i, SFinite (P.dZ (C.point i)) := fun i => sFinite_selfDualMeasure (F := F) _ _
  have : ∀ i, SFinite (P.measures (C.point i) (C.regular i)).ν := fun i =>
    sFinite_measures_ν _ _ _ _
  obtain ⟨hI, hE⟩ := integral_eq_sum_of_eq_sum_map P.dx (fun i => P.dZ (C.point i))
    (fun i => (P.measures (C.point i) (C.regular i)).ν) ρ hρ orb horbm
    (fun i => (weylOrder G (C.point i) : ℝ≥0)⁻¹)
    (fun i => inv_ne_zero (by exact_mod_cast hw i)) hmap (fun z => f.val z * h z) hint
  have hid : ∀ i, (fun z : Cartan G (C.point i) => ((ρ i z : ℝ) : ℂ) *
      ∫ y, f.val (orb i (z, y)) * h (orb i (z, y)) ∂(P.measures (C.point i) (C.regular i)).ν)
      =ᵐ[P.dZ (C.point i)] (fun z => (↑(N.b z.val / N.a * lieDiscriminantFactor F z.val) : ℂ) *
        P.J z.val f * h z.val) := by
    intro i
    filter_upwards [hae i] with z hz'
    obtain ⟨hz, htor, hρz⟩ := hz'
    have hfix : ∀ t : torus G (C.point i), ∀ g : rationalPoints G,
        f.val ((t.val * g)⁻¹ • z.val) = f.val (g⁻¹ • z.val) := by
      intro t g
      rw [mul_inv_rev, mul_smul,
        smul_eq_of_torus_eq htor _ ((torus G (C.point i)).inv_mem t.property)]
    have hJ : P.J z.val f = (lieDiscriminantFactor F z.val : ℂ) *
        ∫ q, descend _ (fun g => f.val (g⁻¹ • z.val)) hfix q
          ∂(P.measures (C.point i) (C.regular i)).ν := by
      unfold Kernel.J
      simp only [hz, ↓reduceDIte]
      rw [orbitalIntegral_eq_of_torus_eq hcoh (C.regular i) hz htor _ hfix]
    have hfun : (fun y => f.val (orb i (z, y)) * h (orb i (z, y))) =
        fun y => descend _ (fun g => f.val (g⁻¹ • z.val)) hfix y * h z.val := by
      funext y
      induction y using Quotient.inductionOn with
      | h g => rw [horb, descend_mk, hh]
    rw [hfun, integral_mul_const, hJ, hρz]
    push_cast
    ring
  refine ⟨fun i => (hI i).congr (hid i), ?_⟩
  rw [hE]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_congr_ae (hid i)]
  push_cast
  rfl

/-- Ordinary Weyl integration from the same decomposition, with the constant function `1`. -/
theorem weylSum_one_of_eq_sum_map (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures)
    (N : P.Normalization) (C : Cartans G)
    (ρ : ∀ i, Cartan G (C.point i) → ℝ≥0) (hρ : ∀ i, Measurable (ρ i))
    (orb : ∀ i, Cartan G (C.point i) × LeftQuotient (torus G (C.point i)) → Space G)
    (horbm : ∀ i, Measurable (orb i))
    (horb : ∀ i z g, orb i (z, Quotient.mk _ g) = g⁻¹ • z.val)
    (hw : ∀ i, weylOrder G (C.point i) ≠ 0)
    (hae : ∀ i, ∀ᵐ z ∂P.dZ (C.point i), Regular G z.val ∧
      torus G z.val = torus G (C.point i) ∧
        (ρ i z : ℝ) = N.b z.val / N.a * lieDiscriminantFactor F z.val ^ 2)
    (hmap : P.dx = ∑ i, (((weylOrder G (C.point i) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) •
      (((P.dZ (C.point i)).withDensity (fun z => ρ i z)).prod
        (P.measures (C.point i) (C.regular i)).ν).map (orb i))
    (f : SchwartzBruhat (Space G)) :
    P.WeylSum C (fun z => (↑(N.b z / N.a * lieDiscriminantFactor F z) : ℂ) * P.J z f)
      (∫ z, f.val z ∂P.dx) := by
  have : IsFiniteMeasureOnCompacts P.dx := isFiniteMeasureOnCompacts_selfDualMeasure (F := F) _ _
  have hint : Integrable (fun z => f.val z * (fun _ => (1 : ℂ)) z) P.dx := by
    simpa only [mul_one] using f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have := weylSum_of_eq_sum_map P hcoh N C ρ hρ orb horbm horb hw hae hmap f (fun _ => 1)
    (fun _ _ => rfl) hint
  simpa only [mul_one] using this

end Kernel

end Langlands.Endoscopy.LieKernel
