import Langlands.Endoscopy.LieKernel.StationaryNorm
import Langlands.Endoscopy.LieKernel.StationaryTaylor
import Langlands.Endoscopy.LieKernel.StationaryTests

/-! # Quotient exponential chart and uniform adjoint estimates -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology Set Metric
open GroupScheme.Lie AmbientExponentialProof WeylConcrete WeylCosetChart CharZeroLocalField Norms
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal

universe u

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

private theorem partial_derivative {K Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup Y] [NormedSpace K Y] (f : Y × Y → Y) (z : Y) (d : Y →L[K] Y)
    (h : HasStrictFDerivAt f (ContinuousLinearMap.fst K Y Y +
      d ∘L ContinuousLinearMap.snd K Y Y) (z, 0)) :
    HasFDerivAt (fun v => f (z, v)) d 0 := by
  have hp := (hasFDerivAt_const (𝕜 := K) z (0 : Y)).prodMk (hasFDerivAt_id (𝕜 := K) (0 : Y))
  convert! h.hasFDerivAt.comp (0 : Y) hp using 1
  ext w
  simp

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

abbrev tangent (y : Space G) := LinearMap.range (LieAlgebra.ad F (Space G) y)

abbrev deriv (y : Space G) : Space G →L[F] Space G :=
  LinearMap.toContinuousLinearMap (LieAlgebra.ad F (Space G) y)

/-- The orbit chart and the estimates used at and away from a critical point. -/
structure Chart (P : Kernel G ψ) (N : P.Normalization) {y : Space G} (hy : Regular G y) where
  e : Space G → rationalPoints G
  zero : e 0 = 1
  U : Set (tangent y)
  nhds : U ∈ 𝓝 0
  meas : MeasurableSet U
  embedding : IsOpenEmbedding (fun w : U => leftQuotientMap (torus G y) (e w.val))
  measure : ((ENNReal.ofReal (N.a / N.b y) •
    pairingSelfDualMeasure ψ (P.pairing.form.restrict (tangent y))).restrict U).map
    (fun w : tangent y => leftQuotientMap (torus G y) (e w)) =
      (P.measures y hy).ν.restrict ((fun w : tangent y => leftQuotientMap (torus G y) (e w)) '' U)
  derivative : ∀ z : Space G, HasFDerivAt (fun w : Space G => (e w)⁻¹ • z) (deriv z) 0
  D : ℝ
  pos : 0 < D
  estimates : ∀ᶠ w in 𝓝 (0 : Space G), ∀ z : Space G,
    ‖(e w)⁻¹ • z - z‖ ≤ ‖w‖ * ‖z‖ ∧
    ‖(e w)⁻¹ • z - z - ⁅z, w⁆‖ ≤ D * ‖w‖ ^ 2 * ‖z‖ ∧
    ‖(e w)⁻¹ • z - z - ⁅z, w⁆ - (2 : F)⁻¹ • ⁅⁅z, w⁆, w⁆‖ ≤ D * ‖w‖ ^ 3 * ‖z‖

attribute [local instance] supRing supAlgebra Langlands.UltrametricMatrix.isUltrametricDist

theorem exists_chart_data (P : Kernel G ψ) (N : P.Normalization) {x : Space G}
    (hx : Regular G x) : Nonempty (Chart P N hx) := by
  classical
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : P.dx.IsAddHaarMeasure := dx_haar P
  let n := Norms.size G
  let ρ := rep G
  have hρ := Norms.closed G
  have hgen := generates G
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hρ.mono_overHom
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := Norms.radius F
  have hp := residue_small F
  have hbd := Weighted.LocalExp.factorial_bound (Weighted.LocalExp.norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := AmbientExponentialProof.exists_chart hgen hR hR1.le hbd hρ hp
  let ρ' : rationalPoints G →* Matrix (Fin n) (Fin n) F :=
    (Units.coeHom _).comp ρ.rationalMatrix
  let i : Space G →L[F] Matrix (Fin n) (Fin n) F := ⟨d, hde.continuous⟩
  have h0 : (0 : Space G) ∈ e.source := by
    rw [hsrc]
    change ‖d 0‖ < R
    rw [d.map_zero, norm_zero]
    exact hR
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  have hrep : ∀ y ∈ e.source, ρ' (e y) = NormedSpace.exp (i y) := fun y hy => (he y hy).2
  have hact : ∀ (g : rationalPoints G) (y : Space G), i (g • y) = ρ' g * i y * ρ' g⁻¹ :=
    fun g y => kernelDifferential_smul ρ g y
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  have hexp : ∀ X ∈ e.source, ∀ g, IsLieExponential G X g → g = e X := fun X hX g hg =>
    CartanExponentialProof.lieExponential_unique hg (he X hX).1
  let 𝔱 := Cartan G x
  let 𝔮 := LinearMap.range (LieAlgebra.ad F (Space G) x)
  have hc : IsCompl 𝔱 𝔮 := WeylCartanFacts.isCompl_cartan_range hx
  let dQ := pairingSelfDualMeasure ψ (P.pairing.form.restrict 𝔮)
  obtain ⟨hdZ, hdQ⟩ := isAddHaarMeasure_dZ_dQ P hx
  have hX : P.dx = ((P.dZ x).prod dQ).map (sumEquiv 𝔱 𝔮 hc) := by
    rw [← WeylCartanFacts.dx_eq_map_add P hx]
    rfl
  have : P.dg.val.IsHaarMeasure := P.dg.property
  -- the ambient chart
  have hamb : ∃ U ∈ 𝓝 (0 : Space G), ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      P.dg.val (e '' W) = ENNReal.ofReal N.a * P.dx W := by
    obtain ⟨U, hUo, h0U, -, hm⟩ := N.ambient
    refine ⟨U ∩ e.source, inter_mem (hUo.mem_nhds h0U) (e.open_source.mem_nhds h0),
      fun W hW hWo h0W => ?_⟩
    have hset : {g : rationalPoints G | ∃ X ∈ W, IsLieExponential G X g} = e '' W := by
      ext g
      constructor
      · rintro ⟨X, hXW, hXg⟩
        exact ⟨X, hXW, (hexp X (hW hXW).2 g hXg).symm⟩
      · rintro ⟨X, hXW, rfl⟩
        exact ⟨X, hXW, (he X (hW hXW).2).1⟩
    rw [← hset, ← hm W (hW.trans inter_subset_left) hWo h0W, Measure.smul_apply, smul_eq_mul]
  have hdg := haar_chart i ρ' e hde h0 he0 hrep P.dg.val P.dx N.a hamb
  -- the torus chart
  obtain ⟨U, hU, f, hfc, hfexp, hfm, hcov⟩ := torus_chart P N hx
  have hsrc𝔱 : (Subtype.val ⁻¹' e.source : Set 𝔱) ∈ 𝓝 (0 : 𝔱) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h0)
  have hH₀ : ∃ U ∈ 𝓝 (0 : 𝔱), ∃ f : 𝔱 → torus G x, ContinuousOn f U ∧
      (∀ v ∈ U, (f v : rationalPoints G) = e v) ∧
      ∀ W ⊆ U, IsOpen W →
        (P.measures x hx).dh (f '' W) = ENNReal.ofReal (N.b x) * P.dZ x W :=
    ⟨U ∩ Subtype.val ⁻¹' e.source, inter_mem hU hsrc𝔱, f, hfc.mono inter_subset_left,
      fun v hv => hexp v.val hv.2 _ (hfexp v hv.1),
      fun W hW hWo => hfm W (hW.trans inter_subset_left) hWo⟩
  have hQ := injective_near i ρ' e hde h0 he0 hrep 𝔱 𝔮 hc (torus G x) fun V hV => by
    obtain ⟨O, hO, hOV⟩ := hcov (V ∩ Subtype.val ⁻¹' e.source) (inter_mem hV hsrc𝔱)
    refine ⟨O, hO, fun h hh hhO => ?_⟩
    obtain ⟨v, hv, hvh⟩ := hOV h hh hhO
    exact ⟨v, hv.1, (hexp v.val hv.2 h hvh).symm⟩
  -- the density
  have hS := (P.measures x hx).closed
  have : LocallyCompactSpace (torus G x) := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (torus G x) :=
    hS.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : (P.measures x hx).dh.Regular := inferInstance
  obtain ⟨r, hr, hchart⟩ := cosetChart i ρ' e hde h0 he0 hrep 𝔱 𝔮 hc (torus G x) hS
    P.dg.val (P.measures x hx).dh (P.measures x hx).ν (P.measures x hx).compat P.dx
    (P.dZ x) dQ hX N.a (N.b x) (N.toralPositive x hx) hdg hH₀ hQ
  obtain ⟨t, ht, htr⟩ := NormedField.exists_norm_lt F hr
  obtain ⟨hemb, hm⟩ := hchart t (norm_pos_iff.mp ht) htr.le
  obtain ⟨D, hD, hest⟩ := conjugation_estimate (A := Matrix (Fin n) (Fin n) F) F
  refine ⟨e, he0, closedBall 0 ‖t‖, closedBall_mem_nhds _ ht,
    measurableSet_closedBall, hemb, hm, ?_, D, zero_lt_one.trans_le hD, ?_⟩
  · intro z
    have hd := WeylExpChart.hasStrictFDerivAt_orbit i ρ' e hde h0 hrep hact z (deriv z)
      fun m => ρ.kernelDifferential_commutator F z m
    exact partial_derivative (fun p : Space G × Space G => (e p.2)⁻¹ • p.1) z (deriv z) hd
  · have hi : Tendsto i (𝓝 0) (𝓝 0) := i.map_zero ▸ i.continuous.continuousAt (x := 0)
    filter_upwards [e.open_source.mem_nhds h0, hi.eventually hest] with w hw hw' z
    have heq : NormedSpace.exp (i w) * i ((e w)⁻¹ • z) = i z * NormedSpace.exp (i w) := by
      rw [← hrep w hw, hact, inv_inv, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel,
        map_one, one_mul]
    have est := hw' (i z) (i ((e w)⁻¹ • z)) heq
    have hc' (u v : Space G) : i ⁅u, v⁆ = i u * i v - i v * i u :=
      ρ.kernelDifferential_commutator F u v
    have hn (v : Space G) : ‖v‖ = ‖i v‖ := rfl
    rw [hn (_ - z), hn (_ - z - _), hn (_ - z - _ - _), hn w, hn z]
    simp only [map_sub, map_smul, hc']
    exact ⟨est.move, est.linear, est.quadratic⟩

end Langlands.Endoscopy.LieKernel.Stationary
