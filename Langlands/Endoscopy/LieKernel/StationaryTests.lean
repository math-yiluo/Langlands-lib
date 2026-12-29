import Langlands.Endoscopy.LieKernel.StationaryPhase
import Langlands.Endoscopy.LieKernel.RegularProof
import Langlands.Endoscopy.LieKernel.ChangeCartan
import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.HarmonicAnalysis.UnitConjugation.FourierCosetTests

/-! # Dilation and compact cutoffs for the regular Fourier kernel -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology ActionOrbital
open scoped GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u v

set_option maxHeartbeats 1000000

section Tests

variable {V : Type v} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  (L : AddSubgroup V) (hLo : IsOpen (L : Set V)) (hLc : IsCompact (L : Set V))

theorem integrate_coset (y : V) (f : V → ℂ) (hf : ∀ w ∈ L, f (y + w) = f y) :
    (∫ z, (latticeCosetTest L hLo hLc y).val z * f z ∂μ) = μ.real L * f y := by
  rw [← integral_add_left_eq_self _ y]
  have heq : (fun z => (latticeCosetTest L hLo hLc y).val (y + z) * f (y + z)) =
      (L : Set V).indicator (fun _ => f y) := by
    funext z
    rw [latticeCosetTest_apply, map_add]
    have h : QuotientAddGroup.mk' L y + QuotientAddGroup.mk' L z = QuotientAddGroup.mk' L y ↔
        z ∈ L := by
      rw [← QuotientAddGroup.eq_zero_iff, add_eq_left]
      rfl
    by_cases hz : z ∈ L
    · rw [ite_eq_left (h.mpr hz), one_mul, hf z hz, Set.indicator_of_mem hz]
    · rw [ite_eq_right (h.not.mpr hz), zero_mul, Set.indicator_of_notMem hz]
  rw [heq, integral_indicator hLo.measurableSet, setIntegral_const, Complex.real_smul]

end Tests

open scoped _root_.CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem scale_comm (a : F) (g : rationalPoints G) (x : Space G) :
    a • (g • x) = g • (a • x) :=
  (map_smul (conjugation G g) a x).symm

omit [CharZero F] in
theorem regular_scale (hG : IsConnectedReductive G) {a : F} (ha : a ≠ 0)
    {x : Space G} (hx : Regular G x) : Regular G (a • x) :=
  ChangeCartan.regular_map hG (LinearEquiv.smulOfNeZero F _ a ha) (scale_comm a) hx

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem torus_scale {a : F} (ha : a ≠ 0) (x : Space G) : torus G (a • x) = torus G x :=
  ChangeCartan.torus_map (G := G) (LinearEquiv.smulOfNeZero F (Space G) a ha)
    (scale_comm (G := G) a) x

omit [CharZero F] in
theorem factor_scale {a : F} (ha : a ≠ 0) (x : Space G) :
    lieDiscriminantFactor F (a • x) = Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a ^
      Module.finrank F (Space G ⧸ Cartan G x)) * lieDiscriminantFactor F x := by
  let e := LinearEquiv.smulOfNeZero F (Space G) a ha
  have he : ∀ y z : Space G, e ⁅y,z⁆ = ⁅y,e z⁆ := fun y z => (lie_smul a y z).symm
  let K := LinearMap.ker (LieAlgebra.ad F (Space G) x)
  have hq : K.mapQ K e.toLinearMap (ChangeCartan.le_comap_ker e he x) =
      a • (LinearMap.id : Module.End F (Space G ⧸ K)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := K.mkQ_surjective v
    exact map_smul K.mkQ a u
  change lieDiscriminantFactor F (e x) = _
  rw [ChangeCartan.lieDiscriminantFactor_map e he, hq, LinearMap.det_smul, LinearMap.det_id,
    mul_one, map_pow, RegularLocal.ker_ad_eq_cartan]

theorem density_near (hP : P.IsKernel) (N : P.Normalization) {x y : Space G}
    (hx : Regular G x) (hy : Regular G y) :
    ∀ᶠ w in 𝓝 (0 : Space G), P.density N x (y + w) = P.density N x y := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have hd := ((RegularProof.regular.1 G hP.reductive).2.2 y hy).2
  have hb := ((RegularProof.regular.2 G hP.reductive ψ P hP.coherent).2 N).2.2 y hy
  have hxy : Tendsto (fun z : Space G => (x, z)) (𝓝 y) (𝓝 (x,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ht : Tendsto (fun w : Space G => y + w) (𝓝 0) (𝓝 y) := by
    have hc : Continuous (fun w : Space G => y + w) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  refine ht.eventually (p := fun z => P.density N x z = P.density N x y) ?_
  filter_upwards [hd, hb, hxy.eventually (hP.locallyConstant x y hx hy)] with z hz hb' hi
  change P.iHat x z = _ at hi
  simp only [Kernel.density, hb', hz.2.1, hi]

omit [CharZero F] in
theorem dx_haar : P.dx.IsAddHaarMeasure := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  exact isAddHaarMeasure_selfDualMeasure
    (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)

/-- The domain on which translating the frequency by `L` leaves the character unchanged. -/
def cutoff (L : AddSubgroup (Space G)) : Set (Space G) :=
  {v | ∀ t ∈ L, ψ.complex (P.pairing.form t v) = 1}

/-- The character at frequency `y`, cut off at the annihilator of `L`. -/
def wave (L : AddSubgroup (Space G)) (y : Space G) : Space G → ℂ :=
  (cutoff P L).indicator fun v => ψ.complex (P.pairing.form v y)

section Lattice

variable [IsTopologicalAddGroup (Space G)]
  (L : AddSubgroup (Space G)) (hLo : IsOpen (L : Set (Space G)))
  (hLc : IsCompact (L : Set (Space G)))

omit [CharZero F] in
theorem hat_coset (y : Space G) :
    (P.hat (latticeCosetTest L hLo hLc y)).val =
      fun v => wave P L y v * (P.dx.real L : ℂ) := by
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have := dx_haar P
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  funext v
  refine (fourierLatticeCoset P.dx he L hLo hLc y v).trans ?_
  change (cutoff P L).indicator
    (fun v => ψ.complex (P.pairing.form v y) * (P.dx.real L : ℂ)) v = _
  unfold wave
  by_cases hv : v ∈ cutoff P L
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, zero_mul]

include hLo hLc in
omit [CharZero F] [IsTopologicalAddGroup (Space G)] in
theorem volume_ne_zero : (P.dx.real L : ℂ) ≠ 0 := by
  have := dx_haar P
  exact Complex.ofReal_ne_zero.mpr ((measureReal_ne_zero_iff hLc.measure_lt_top.ne).mpr
    (hLo.measure_pos P.dx ⟨0, L.zero_mem⟩).ne')

omit [CharZero F] in
theorem orbit_hat_coset (x y : Space G) :
    orbitFunction (rationalPoints G) x (P.hat (latticeCosetTest L hLo hLc y)).val =
      fun q => orbitFunction (rationalPoints G) x (wave P L y) q * (P.dx.real L : ℂ) := by
  rw [hat_coset]
  funext q
  induction q using Quotient.inductionOn with
  | h g => rfl

include hLo hLc in
omit [CharZero F] in
theorem integrable_wave (hP : P.IsKernel) {x : Space G} (hx : Regular G x) (y : Space G) :
    Integrable (orbitFunction (rationalPoints G) x (wave P L y)) (P.measures x hx).ν := by
  have h := hP.converges x hx (P.hat (latticeCosetTest L hLo hLc y))
  rw [orbit_hat_coset] at h
  simpa only [mul_inv_cancel_right₀ (volume_ne_zero P L hLo hLc)] using
    h.mul_const (P.dx.real L : ℂ)⁻¹

include hLo hLc in
omit [CharZero F] in
theorem density_orbit (hP : P.IsKernel) (N : P.Normalization) {x : Space G} (hx : Regular G x)
    (y : Space G) (hy : ∀ t ∈ L, P.density N x (y + t) = P.density N x y) :
    P.density N x y = (lieDiscriminantFactor F x : ℂ) *
      orbitalIntegral (rationalPoints G) x (P.measures x hx).ν (wave P L y) := by
  have := dx_haar P
  have h := (hP.represents N x hx (latticeCosetTest L hLo hLc y)).2
  rw [integrate_coset P.dx L hLo hLc y (P.density N x) hy, Kernel.J,
    dite_eq_left_of_eq_true (eq_true hx), orbitalIntegral, orbit_hat_coset, integral_mul_const,
    ← mul_assoc, mul_comm (P.dx.real L : ℂ)] at h
  exact mul_right_cancel₀ (volume_ne_zero P L hLo hLc) h.symm

end Lattice

/-- Input lattice for the orbit of `a • x` when the desired cutoff on the orbit
of `x` is the annihilator of `L`. -/
def preLattice (a : F) (L : AddSubgroup (Space G)) : AddSubgroup (Space G) :=
  L.comap (a • (LinearMap.id : Module.End F (Space G))).toAddMonoidHom

omit [CharZero F] in
theorem wave_scale {a : F} (ha : a ≠ 0) (L : AddSubgroup (Space G)) (y v : Space G) :
    wave P (preLattice a L) y (a • v) = wave P L (a • y) v := by
  have hc : a • v ∈ cutoff P (preLattice a L) ↔ v ∈ cutoff P L := by
    have he (t : Space G) : P.pairing.form t (a • v) = P.pairing.form (a • t) v := by
      rw [map_smul, map_smul, LinearMap.smul_apply]
    constructor
    · intro h t ht
      have ht' : a⁻¹ • t ∈ preLattice a L := by
        change a • (a⁻¹ • t) ∈ L
        rwa [smul_inv_smul₀ ha]
      simpa only [he, smul_inv_smul₀ ha] using h (a⁻¹ • t) ht'
    · intro h t ht
      rw [he]
      exact h (a • t) ht
  unfold wave
  by_cases hv : v ∈ cutoff P L
  · rw [Set.indicator_of_mem (hc.mpr hv), Set.indicator_of_mem hv, map_smul P.pairing.form,
      LinearMap.smul_apply, map_smul (P.pairing.form v)]
  · rw [Set.indicator_of_notMem (hc.not.mpr hv), Set.indicator_of_notMem hv]

omit [CharZero F] in
theorem orbit_scale (hP : P.IsKernel) {a : F} (ha : a ≠ 0) {x : Space G}
    (hx : Regular G x) (L : AddSubgroup (Space G)) (y : Space G) :
    orbitalIntegral (rationalPoints G) (a • x)
        (P.measures (a • x) (regular_scale hP.reductive ha hx)).ν (wave P (preLattice a L) y) =
      orbitalIntegral (rationalPoints G) x (P.measures x hx).ν (wave P L (a • y)) := by
  have ht := (torus_scale ha x).symm
  rw [P.measures_congr_ν hP.coherent hx (regular_scale hP.reductive ha hx) ht]
  apply orbitalIntegral_map_orbitQuotientCongr ht
  intro g
  rw [← scale_comm, wave_scale P ha]

omit [CharZero F] [LocallyOfFiniteType G.X.hom] in
theorem factor_pos {x : Space G} (hx : Regular G x) : 0 < lieDiscriminantFactor F x :=
  Real.sqrt_pos.mpr (AbsoluteValue.pos _ hx.1)

private theorem recover {a b dx dy : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < dy)
    {I K : ℂ} (h : (↑(a / b / dy) : ℂ) * K = (dx : ℂ) * I) :
    K = (↑(b / a * (dx * dy)) : ℂ) * I := by
  push_cast at h ⊢
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  have hd' := Complex.ofReal_ne_zero.mpr hd.ne'
  apply mul_left_cancel₀ (div_ne_zero (div_ne_zero ha' hb') hd')
  rw [h]
  field_simp

/-- For each nonzero dilation, use the same compact cutoff in both orbital
integrals. The neighborhood of allowed input lattices may depend on `a`. -/
theorem common_integral (hP : P.IsKernel) (N : P.Normalization) {a : F} (ha : a ≠ 0)
    {x y : Space G} (hx : Regular G x) (hy : Regular G y) :
    ∃ U ∈ 𝓝 (0 : Space G), ∀ L : AddSubgroup (Space G), IsOpen (L : Set (Space G)) →
      IsCompact (L : Set (Space G)) → (L : Set (Space G)) ⊆ U →
      let I := orbitalIntegral (rationalPoints G) x (P.measures x hx).ν (wave P L (a • y))
      P.iHat (a • x) y = (↑(N.b y / N.a *
        (lieDiscriminantFactor F (a • x) * lieDiscriminantFactor F y)) : ℂ) * I ∧
      P.iHat x (a • y) = (↑(N.b y / N.a *
        (lieDiscriminantFactor F x * lieDiscriminantFactor F (a • y))) : ℂ) * I := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have hax := regular_scale hP.reductive ha hx
  have hay := regular_scale hP.reductive ha hy
  have ht : Tendsto (fun v : Space G => a⁻¹ • v) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun v : Space G => a⁻¹ • v) :=
      (Homeomorph.smulOfNeZero a ha).symm.continuous
    simpa only [smul_zero] using h.tendsto 0
  have H := (ht.eventually (density_near P hP N hax hy)).and (density_near P hP N hx hay)
  refine ⟨_, H, ?_⟩
  intro L hLo hLc hL
  dsimp only
  constructor
  · have ho : IsOpen (preLattice a L : Set (Space G)) :=
      hLo.preimage (Homeomorph.smulOfNeZero a ha).continuous
    have hc : IsCompact (preLattice a L : Set (Space G)) :=
      (Homeomorph.smulOfNeZero a ha).isCompact_preimage.mpr hLc
    have h := density_orbit P (preLattice a L) ho hc hP N hax y (fun t ht' => by
      have hh := (hL (show a • t ∈ L from ht')).1
      simpa only [inv_smul_smul₀ ha] using hh)
    rw [orbit_scale P hP ha hx] at h
    exact recover N.positive (N.toralPositive y hy) (factor_pos hy) h
  · have h := density_orbit P L hLo hLc hP N hx (a • y) (fun t ht' => (hL ht').2)
    have hb : N.b (a • y) = N.b y :=
      ((RegularProof.regular.2 G hP.reductive ψ P hP.coherent).2 N).2.1
        _ _ hay hy 1 (fun t => by rw [one_mul, inv_one, mul_one, torus_scale ha])
    unfold Kernel.density at h
    rw [hb] at h
    exact recover N.positive (N.toralPositive y hy) (factor_pos hay) h

end Langlands.Endoscopy.LieKernel.Stationary
