import Langlands.Endoscopy.LieKernel.StationaryChart
import Langlands.Endoscopy.LieKernel.StationaryGeometry

/-! # Moving the exponential chart onto the orbit of the first argument -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology Set Metric
open GroupScheme.Lie CharZeroLocalField Norms ActionOrbital StationaryAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal

universe u

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

private theorem move_chart {X Y W : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [MeasurableSpace W] [TopologicalSpace W] [BorelSpace W]
    {mW : Measure W} {ν : Measure Y} {ρ : Measure X} {U : Set W} (hU : MeasurableSet U)
    {c : W → Y} (hc : IsOpenEmbedding (fun w : U => c w))
    (hm : (mW.restrict U).map c = ν.restrict (c '' U))
    (e : Y ≃ₜ X) (he : ν.map e = ρ) :
    (mW.restrict U).map (e ∘ c) = ρ.restrict ((e ∘ c) '' U) := by
  have hc' : ContinuousOn c U := continuousOn_iff_continuous_domRestrict.mpr hc.continuous
  have he' : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  rw [← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable (hc'.aemeasurable hU),
    hm, ← he, image_comp, he'.restrict_map,
    preimage_image_eq _ e.injective]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {N : P.Normalization} {x y : Space G}

abbrev OrbitSpace (x : Space G) := LeftQuotient (torus G x)

abbrev point (x : Space G) : OrbitSpace x → Space G := orbitFunction (rationalPoints G) x id

omit [CharZero F] in
theorem point_continuous (x : Space G) : Continuous (point x) := by
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  apply (leftQuotient_isOpenQuotientMap (torus G x)).isQuotientMap.continuous_iff.mpr
  exact continuous_inv.smul (continuous_const (y := x))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
theorem point_injective (x : Space G) : Function.Injective (point x) := by
  intro p q
  induction p using Quotient.inductionOn with
  | h g =>
    induction q using Quotient.inductionOn with
    | h h =>
      intro he
      change g⁻¹ • x = h⁻¹ • x at he
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      change h * g⁻¹ ∈ stabilizer (rationalPoints G) x
      rw [mem_stabilizer_iff, mul_smul, he, smul_inv_smul]

omit [CharZero F] in
theorem point_translate (x : Space G) (p : OrbitSpace x) (g : rationalPoints G) :
    point x (rightTranslate (torus G x) g p) = g⁻¹ • point x p := by
  induction p using Quotient.inductionOn with
  | h a =>
    change (a * g)⁻¹ • x = g⁻¹ • a⁻¹ • x
    rw [mul_inv_rev, mul_smul]

omit [CharZero F] in
theorem norm_scale_space (a : F) (v : Space G) :
    ‖a • v‖ = LocalField.residueNormalizedAbsoluteValue F a * ‖v‖ := by
  rw [norm_smul, field_norm]

/-- A small normalized gradient forces the quotient point into any given open
neighborhood of the critical points. -/
theorem orbit_separation (hG : IsConnectedReductive G) (hx : Regular G x) (hy : Regular G y)
    {S : Finset (Space G)}
    (hS : ∀ z, z ∈ S ↔ z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z)
    (p : S → OrbitSpace x) (hp : ∀ i : S, point x (p i) = i.val)
    (U : Set (OrbitSpace x)) (ho : IsOpen U) (hu : ∀ i, p i ∈ U) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ q, ‖deriv y (point x q)‖ ^ 2 ≤ σ * ‖point x q‖ → q ∈ U := by
  have hv : ∀ᶠ k in 𝓝 (1 : rationalPoints G), ∀ i,
      rightTranslate (torus G x) k⁻¹ (p i) ∈ U := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun k : rationalPoints G => rightTranslate (torus G x) k⁻¹ (p i)) := by
      generalize p i = q
      induction q using Quotient.inductionOn with
      | h a =>
        exact (leftQuotient_isOpenQuotientMap (torus G x)).continuous.comp
          ((continuous_const (y := a)).mul continuous_inv)
    exact hc.continuousAt.eventually (ho.mem_nhds (by simpa using hu i))
  obtain ⟨σ, hσ, hs⟩ := separation hG hx hy (fun v => ‖v‖) continuous_norm norm_nonneg
    (fun _ => norm_eq_zero.mp) norm_scale_space _ hv
  refine ⟨σ, hσ, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h g =>
    intro hq
    obtain ⟨k, hk, z, hz, he, hkg⟩ := hs g⁻¹ hq
    let i : S := ⟨z, (hS z).mpr ⟨hz, he⟩⟩
    have heq : rightTranslate (torus G x) k⁻¹ (p i) = leftQuotientMap (torus G x) g := by
      apply point_injective
      rw [point_translate, hp, inv_inv]
      exact hkg
    change leftQuotientMap (torus G x) g ∈ U
    rw [← heq]
    exact hk i

omit [CharZero F] in
/-- Transport the chart for `y` to the quotient for `x` around `g • x`. -/
theorem orbit_chart (hP : P.IsKernel) (hx : Regular G x) {hy : Regular G y} (A : Chart P N hy)
    (g : rationalPoints G) (hz : g • x ∈ Cartan G y) :
    ∃ c : tangent y → OrbitSpace x, IsOpenEmbedding (fun w : A.U => c w) ∧
    ((ENNReal.ofReal (N.a / N.b y) •
      pairingSelfDualMeasure ψ (P.pairing.form.restrict (tangent y))).restrict A.U).map c =
        (P.measures x hx).ν.restrict (c '' A.U) ∧
    ∀ w, point x (c w) = (A.e w)⁻¹ • g • x := by
  let ht := (torus_eq hy (regular_smul g hx) hz).symm
  let e := (orbitQuotientCongr ht).trans (orbitQuotientSmul g x).symm
  let c := fun w : tangent y => leftQuotientMap (torus G y) (A.e w)
  have hν : (P.measures y hy).ν.map e = (P.measures x hx).ν := by
    change (P.measures y hy).ν.map ((orbitQuotientSmul g x).symm ∘ orbitQuotientCongr ht) = _
    rw [← Measure.map_map (orbitQuotientSmul g x).symm.measurable (orbitQuotientCongr ht).measurable,
      ← P.measures_congr_ν hP.coherent hy (regular_smul g hx) ht,
      P.measures_smul_ν hP.coherent g hx, Measure.map_map (orbitQuotientSmul g x).symm.measurable
        (orbitQuotientSmul g x).measurable, Homeomorph.symm_comp_self, Measure.map_id]
  refine ⟨e ∘ c, e.isOpenEmbedding.comp A.embedding, move_chart A.meas A.embedding A.measure e hν, ?_⟩
  intro w
  rw [show point x ((e ∘ c) w) = point (g • x) (orbitQuotientSmul g x ((e ∘ c) w)) from
    (orbitFunction_orbitQuotientSmul g x id _).symm]
  change point _ (orbitQuotientSmul g x ((orbitQuotientSmul g x).symm (orbitQuotientCongr ht (c w)))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

end Langlands.Endoscopy.LieKernel.Stationary
