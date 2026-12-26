import Langlands.Endoscopy.LieKernel.ChangeAutomorphism
import Langlands.Endoscopy.LieKernel.ChangeMeasures
import Langlands.Endoscopy.LieKernel.Regular

/-! # The normalized kernel under a change of Fourier pairing and torus measures -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory HarmonicAnalysis QuotientIntegration
open HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped NNReal ENNReal _root_.Topology
open _root_.Filter

universe u

namespace ChangeReduction

section Transport

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]

/-- Orbital integrals over equal subgroups with proportional ambient and subgroup measures
are proportional. -/
theorem integral_transport {H H' : Subgroup Γ} (hH : H = H') {dg dg' : Measure Γ}
    (m : SimultaneousTransfer.OrbitMeasure dg H) (m' : SimultaneousTransfer.OrbitMeasure dg' H')
    {k c : ℝ≥0} (hdg : dg = k • dg') (hdh : m.dh.map Subtype.val = c • m'.dh.map Subtype.val)
    (φ : LeftQuotient H → ℂ) (φ' : LeftQuotient H' → ℂ)
    (hφ : ∀ g : Γ, φ (Quotient.mk _ g) = φ' (Quotient.mk _ g)) :
    ((c : ℝ) : ℂ) * ∫ q, φ q ∂m.ν = ((k : ℝ) : ℂ) * ∫ q, φ' q ∂m'.ν := by
  subst hH
  have hφ' : φ = φ' := funext fun q => Quotient.inductionOn q hφ
  subst hφ'
  have hmeas : MeasurableSet (H : Set Γ) := m.closed.measurableSet
  have hdh' : m.dh = c • m'.dh := by
    apply (MeasurableEmbedding.subtype_coe hmeas).map_injective
    exact hdh.trans (Measure.map_smul _ measurable_subtype_coe.aemeasurable).symm
  have h := m'.compat.smul_eq_smul m.closed m.compat hdg hdh'
  have h2 := congrArg (fun n => ∫ q, φ q ∂n) h
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at h2
  exact h2

end Transport

section Group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Two ambient Haar measures are proportional. -/
theorem exists_dg_eq_smul (dg dg' : Ambient G) : ∃ k : ℝ≥0, 0 < k ∧ dg'.val = k • dg.val := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := dg.2
  have := dg'.2
  exact ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure _ _,
    Measure.isMulLeftInvariant_eq_smul _ _⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] in
theorem orbitFunction_mk (x : Space G) (f : Space G → ℂ) (g : rationalPoints G) :
    ActionOrbital.orbitFunction (rationalPoints G) x f (Quotient.mk _ g) = f (g⁻¹ • x) := rfl

/-- The transformed orbital integrals at `x` and `τ x` are proportional. -/
theorem J_change (hTF : TestFourierStatement.{u}) [CharZero F] (hG : IsConnectedReductive G)
    {ψ ψ' : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel G ψ')
    (hPc : CoherentMeasures G P.dg P.measures) (τ : Space G ≃ₗ[F] Space G)
    (hrel : ∀ v w, ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {k : ℝ≥0}
    (hk : Q.dg.val = k • P.dg.val) {c : Space G → ℝ}
    (hc : ∀ x (hx : Regular G x), 0 < c x ∧
      (Q.measures x hx).dh = ENNReal.ofReal (c x) • (P.measures x hx).dh)
    {x : Space G} (hx : Regular G x) (f : SchwartzBruhat (Space G)) :
    (c x : ℂ) * Q.J x (Q.hat f) =
      (((k : ℝ) * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (LinearEquiv.det (ChangeCartan.restrictEquiv τ (ChangeCartan.map_lie hG τ hτ) x) : F)) :
          ℝ) : ℂ) * P.J (τ x) (P.hat f) := by
  classical
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hτx := ChangeCartan.regular_map hG τ hτ hx
  set s := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F))
  have hhat : ∀ y, (Q.hat f).val y = (s : ℂ) * (P.hat f).val (τ y) :=
    fun y => (hTF G ψ P).2.2.2.2.2 ψ' Q τ hrel f y
  have hsend : SendsTorus G x (τ x) 1 := fun t => by
    rw [one_mul, inv_one, mul_one, ChangeCartan.torus_map τ hτ x]
  have hcoh := hPc x (τ x) hx hτx 1 hsend
  have hcoh' : (P.measures x hx).dh.map Subtype.val =
      (P.measures (τ x) hτx).dh.map Subtype.val := by
    rw [← hcoh]
    congr 1
    funext t
    simp
  have hcx := hc x hx
  have hdh : (Q.measures x hx).dh.map Subtype.val =
      (c x).toNNReal • (P.measures (τ x) hτx).dh.map Subtype.val := by
    rw [hcx.2, ← hcoh', ENNReal.ofReal, Measure.coe_nnreal_smul,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  have htr := integral_transport (ChangeCartan.torus_map τ hτ x).symm (Q.measures x hx)
    (P.measures (τ x) hτx) hk hdh
    (ActionOrbital.orbitFunction (rationalPoints G) x (Q.hat f).val)
    (fun q => (s : ℂ) * ActionOrbital.orbitFunction (rationalPoints G) (τ x) (P.hat f).val q)
    (fun g => by rw [orbitFunction_mk, orbitFunction_mk, hhat, hτ])
  rw [integral_const_mul, Real.coe_toNNReal _ hcx.1.le] at htr
  have hfac := ChangeCartan.factor_identity τ (ChangeCartan.map_lie hG τ hτ) x
  have hfac' := congrArg (fun t : ℝ => (t : ℂ)) hfac
  simp only [Kernel.J, hx, hτx, ↓reduceDIte, ActionOrbital.orbitalIntegral]
  push_cast at hfac' ⊢
  linear_combination (lieDiscriminantFactor F x : ℂ) * htr -
    (k : ℂ) * (∫ q, ActionOrbital.orbitFunction (rationalPoints G) (τ x) (P.hat f).val q
      ∂(P.measures (τ x) hτx).ν) * hfac'

omit [LocallyOfFiniteType G.X.hom] in
/-- Scaling both measures by the same factor preserves the ambient exponential comparison. -/
theorem ambientExponential_smul {dX dX' : Measure (Space G)}
    {dg dg' : Measure (rationalPoints G)} (α : ℝ≥0∞) (h : AmbientExponential G dX dg)
    (hX : dX' = α • dX) (hg : dg' = α • dg) : AmbientExponential G dX' dg' := by
  obtain ⟨U, hU, h0, hex, hW⟩ := h
  refine ⟨U, hU, h0, hex, fun W hWU hWo hW0 => ?_⟩
  rw [hX, hg, Measure.smul_apply, Measure.smul_apply, hW W hWU hWo hW0]

omit [LocallyOfFiniteType G.X.hom] in
/-- Scaling both measures by the same factor preserves the Cartan exponential comparison. -/
theorem cartanExponential_smul {x : Space G} {dV dV' : Measure (Cartan G x)}
    {dt dt' : Measure (torus G x)} (α : ℝ≥0∞) (h : CartanExponential G x dV dt)
    (hV : dV' = α • dV) (ht : dt' = α • dt) : CartanExponential G x dV' dt' := by
  obtain ⟨U, hU, h0, hex, hW⟩ := h
  refine ⟨U, hU, h0, hex, fun W hWU hWo hW0 => ?_⟩
  rw [hV, ht, Measure.smul_apply, Measure.smul_apply, hW W hWU hWo hW0]

/-- The ambient self-dual measures differ by the square root of the absolute
determinant of `τ`. -/
theorem dx_change (hSD : SelfDualChangeStatement.{u}) [CharZero F]
    {ψ ψ' : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel G ψ')
    (τ : Space G ≃ₗ[F] Space G)
    (hrel : ∀ v w, ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w))) :
    Q.dx = ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (LinearEquiv.det τ : F))) • P.dx :=
  hSD ψ ψ' P.pairing.form Q.pairing.form P.pairing.symmetric P.pairing.nonsingular
    Q.pairing.symmetric Q.pairing.nonsingular τ hrel

/-- The square root of the absolute determinant of `τ` on the Cartan subspace of `x`. -/
def cartanFactor (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (x : Space G) : ℝ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
    (LinearEquiv.det (ChangeCartan.restrictEquiv τ (ChangeCartan.map_lie hG τ hτ) x) : F))

/-- A normalization of `P` gives a normalization of `Q`: the ambient factor is multiplied
by `k / s` and the toral factor at `y` by `c y / r y`. -/
def normalizationChange (hSD : SelfDualChangeStatement.{u}) [CharZero F]
    (hG : IsConnectedReductive G) {ψ ψ' : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (Q : Kernel G ψ') (hP : P.IsKernel) (hQ : Q.IsKernel)
    (τ : Space G ≃ₗ[F] Space G)
    (hrel : ∀ v w, ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {k : ℝ≥0} (hk0 : 0 < k)
    (hk : Q.dg.val = k • P.dg.val) {c : Space G → ℝ}
    (hc : ∀ x (hx : Regular G x), 0 < c x ∧
      (Q.measures x hx).dh = ENNReal.ofReal (c x) • (P.measures x hx).dh)
    (N : P.Normalization) : Q.Normalization where
  a := N.a * k / Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F))
  b y := N.b y * c y / cartanFactor hG τ hτ y
  positive := div_pos (mul_pos N.positive (by exact_mod_cast hk0)) (ChangeCartan.sqrt_det_pos τ)
  ambient := by
    have ha := N.positive
    have hs := ChangeCartan.sqrt_det_pos τ
    have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 hk0
    have hpos : 0 ≤ N.a * k / Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (LinearEquiv.det τ : F)) := (div_pos (mul_pos ha hk') hs).le
    have hdg : Q.dg.val = (k : ℝ≥0∞) • P.dg.val := by rw [hk]; rfl
    refine ambientExponential_smul (k : ℝ≥0∞) N.ambient ?_ hdg
    rw [dx_change hSD P Q τ hrel, smul_smul, smul_smul]
    congr 1
    rw [← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg k)]
    congr 1
    field_simp
  toralPositive y hy :=
    div_pos (mul_pos (N.toralPositive y hy) (hc y hy).1) (ChangeCartan.sqrt_det_pos _)
  toral y hy := by
    have hb := N.toralPositive y hy
    have hcy := (hc y hy).1
    have hr : 0 < cartanFactor hG τ hτ y := ChangeCartan.sqrt_det_pos _
    have hpos : 0 ≤ N.b y * c y / cartanFactor hG τ hτ y := (div_pos (mul_pos hb hcy) hr).le
    refine cartanExponential_smul (ENNReal.ofReal (c y)) (N.toral y hy) ?_ (hc y hy).2
    rw [ChangeMeasures.dZ_change hSD hG P Q τ hrel hτ (hP.haar y hy) (hQ.haar y hy),
      smul_smul, smul_smul]
    congr 1
    rw [← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_mul hcy.le]
    congr 1
    change N.b y * c y / cartanFactor hG τ hτ y * cartanFactor hG τ hτ y = c y * N.b y
    field_simp

/-- A Haar measure on a locally compact group determines nonnegative real multiples. -/
theorem ofReal_smul_injective {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] (m : Measure H)
    [m.IsHaarMeasure] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ENNReal.ofReal a • m = ENNReal.ofReal b • m) : a = b := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : H)
  have h1 := congrArg (fun n : Measure H => n K) h
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  have hpos : m K ≠ 0 := (Measure.measure_pos_of_mem_nhds m hKn).ne'
  have hfin : m K ≠ ⊤ := hK.measure_lt_top.ne
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb] at h2
  exact mul_right_cancel₀ (ENNReal.toReal_pos hpos hfin).ne' h2

/-- Coherent torus measures force the comparison factor `c` to agree at points with
conjugate tori. -/
theorem c_eq_of_sendsTorus {ψ ψ' : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (Q : Kernel G ψ') (hPc : CoherentMeasures G P.dg P.measures)
    (hQc : CoherentMeasures G Q.dg Q.measures) {c : Space G → ℝ}
    (hc : ∀ x (hx : Regular G x), 0 < c x ∧
      (Q.measures x hx).dh = ENNReal.ofReal (c x) • (P.measures x hx).dh)
    {y z : Space G} (hy : Regular G y) (hz : Regular G z) {g : rationalPoints G}
    (hg : SendsTorus G z y g) : c y = c z := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have hP := hPc z y hz hy g hg
  have hQ := hQc z y hz hy g hg
  have hmeas : MeasurableSet (torus G y : Set (rationalPoints G)) :=
    (P.measures y hy).closed.measurableSet
  have hconj : Measurable (fun t : torus G z => g * t.val * g⁻¹) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
  have h1 : ENNReal.ofReal (c y) • (P.measures y hy).dh.map Subtype.val =
      ENNReal.ofReal (c z) • (P.measures y hy).dh.map Subtype.val := by
    rw [← Measure.map_smul _ measurable_subtype_coe.aemeasurable, ← (hc y hy).2, ← hQ,
      (hc z hz).2, Measure.map_smul _ hconj.aemeasurable, hP]
  have h2 : ENNReal.ofReal (c y) • (P.measures y hy).dh =
      ENNReal.ofReal (c z) • (P.measures y hy).dh := by
    apply (MeasurableEmbedding.subtype_coe hmeas).map_injective
    rwa [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  have : LocallyCompactSpace (torus G y) := (P.measures y hy).closed.locallyCompactSpace
  exact ofReal_smul_injective _ (hc y hy).1.le (hc z hz).1.le h2

/-- The pointwise law relating the two normalized kernels at regular `x` and `z`. -/
theorem iHat_change (hTF : TestFourierStatement.{u}) (hSD : SelfDualChangeStatement.{u})
    (hR : RegularLocusStatement.{u}) [CharZero F] (hG : IsConnectedReductive G)
    {ψ ψ' : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel G ψ')
    (hP : P.IsKernel) (hQ : Q.IsKernel) (τ : Space G ≃ₗ[F] Space G)
    (hrel : ∀ v w, ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {c : Space G → ℝ}
    (hc : ∀ x (hx : Regular G x), 0 < c x ∧
      (Q.measures x hx).dh = ENNReal.ofReal (c x) • (P.measures x hx).dh)
    {x z : Space G} (hx : Regular G x) (hz : Regular G z) :
    Q.iHat x z = (↑(c z * cartanFactor hG τ hτ x / (c x * cartanFactor hG τ hτ z)) : ℂ) *
      P.iHat (τ x) z := by
  classical
  set r := cartanFactor hG τ hτ with hr_def
  set s := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F))
    with hs_def
  have hs : 0 < s := ChangeCartan.sqrt_det_pos τ
  have hrpos : ∀ y, 0 < r y := fun y => ChangeCartan.sqrt_det_pos _
  have hlpos : ∀ y, Regular G y → 0 < lieDiscriminantFactor F y := fun y hy =>
    Real.sqrt_pos.mpr (AbsoluteValue.pos _ hy.1)
  have hτx := ChangeCartan.regular_map hG τ hτ hx
  have hτz := ChangeCartan.regular_map hG τ hτ hz
  obtain ⟨N⟩ := hP.normalization
  obtain ⟨k, hk0, hk⟩ := exists_dg_eq_smul P.dg Q.dg
  let N' := normalizationChange hSD hG P Q hP hQ τ hrel hτ hk0 hk hc N
  have hdxP : P.dx.IsAddHaarMeasure := (hTF G ψ P).1
  have hdx : Q.dx = ENNReal.ofReal s • P.dx := dx_change hSD P Q τ hrel
  -- a neighbourhood `U` of `z` on which all the data are constant
  have hτc : Continuous τ := IsModuleTopology.continuous_of_linearMap τ.toLinearMap
  have hRτ : ∀ᶠ y in 𝓝 z, lieDiscriminantFactor F (τ y) = lieDiscriminantFactor F (τ z) :=
    (hτc.tendsto z).eventually (((hR G hG).2.2 (τ z) hτz).2.mono fun y hy => hy.2.1)
  have hPl : ∀ᶠ y in 𝓝 z, P.iHat (τ x) y = P.iHat (τ x) z :=
    ((continuous_const.prodMk continuous_id).tendsto z).eventually
      (hP.locallyConstant (τ x) z hτx hz)
  have hQl : ∀ᶠ y in 𝓝 z, Q.iHat x y = Q.iHat x z :=
    ((continuous_const.prodMk continuous_id).tendsto z).eventually
      (hQ.locallyConstant x z hx hz)
  obtain ⟨U, hUp, hUo, hzU⟩ := eventually_nhds_iff.1
    ((((hR G hG).2.2 z hz).2.and hRτ).and (hPl.and hQl))
  have hregU : ∀ y ∈ U, Regular G y := fun y hy => (hUp y hy).1.1.1
  have hlU : ∀ y ∈ U, lieDiscriminantFactor F y = lieDiscriminantFactor F z :=
    fun y hy => (hUp y hy).1.1.2.1
  have hcU : ∀ y ∈ U, c y = c z := fun y hy => by
    obtain ⟨g, hg⟩ := (hUp y hy).1.1.2.2
    exact c_eq_of_sendsTorus P Q hP.coherent hQ.coherent hc (hregU y hy) hz hg
  have hrU : ∀ y ∈ U, r y = r z := fun y hy => by
    have h1 := ChangeCartan.factor_identity τ (ChangeCartan.map_lie hG τ hτ) y
    have h2 := ChangeCartan.factor_identity τ (ChangeCartan.map_lie hG τ hτ) z
    rw [(hUp y hy).1.2, hlU y hy] at h1
    exact mul_right_cancel₀ (hlpos (τ z) hτz).ne' (h1.trans h2.symm)
  -- a compact open neighbourhood `W` of `z` inside `U`, and its indicator `f`
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have : CompactOpenExhaustion (Space G) :=
    compactOpenExhaustion_of_finiteDimensional F (Space G)
  obtain ⟨L, hLc, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset ((fun v => v + z) ⁻¹' U)
    (((continuous_id.add continuous_const :
      Continuous fun v : Space G => v + z).continuousAt (x := 0)).preimage_mem_nhds
      (by show U ∈ 𝓝 (0 + z); rw [zero_add]; exact hUo.mem_nhds hzU))
  set W : Set (Space G) := (fun y => y - z) ⁻¹' (L : Set (Space G)) with hW_def
  have hWo : IsOpen W := hLo.preimage (continuous_sub_right z)
  have hWcl : IsClosed W :=
    (AddSubgroup.isClosed_of_isOpen L hLo).preimage (continuous_sub_right z)
  have hWc : IsCompact W := (Homeomorph.subRight z).isCompact_preimage.2 hLc
  have hzW : z ∈ W := by
    rw [hW_def, Set.mem_preimage, sub_self]
    exact L.zero_mem
  have hWU : W ⊆ U := fun y hy => by
    have h := hLU hy
    simp only [Set.mem_preimage, sub_add_cancel] at h
    exact h
  have hmem : W.indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhatSubmodule (Space G) := by
    show IsLocallyConstant _ ∧ HasCompactSupport _
    refine ⟨?_, HasCompactSupport.intro' hWc hWcl fun y hy => Set.indicator_of_notMem hy _⟩
    rw [IsLocallyConstant.iff_exists_open]
    intro y
    by_cases hy : y ∈ W
    · exact ⟨W, hWo, hy, fun y' hy' => by
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]⟩
    · exact ⟨Wᶜ, hWcl.isOpen_compl, hy, fun y' hy' => by
        rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]⟩
  let f : SchwartzBruhat (Space G) := ⟨_, hmem⟩
  have hfv : ∀ y, f.val y = W.indicator (fun _ => (1 : ℂ)) y := fun y => rfl
  -- both integrands are multiples of the same function `g`
  set g : Space G → ℝ := W.indicator (fun y => 1 / N.b y) with hg_def
  set AQ : ℂ := ((N.a * k / s * r z / (c z * lieDiscriminantFactor F z) : ℝ) : ℂ) *
    Q.iHat x z with hAQ
  set AP : ℂ := ((N.a / lieDiscriminantFactor F z : ℝ) : ℂ) * P.iHat (τ x) z with hAP
  have hQint : ∀ y, f.val y * Q.density N' x y = AQ * (g y : ℂ) := by
    intro y
    by_cases hy : y ∈ W
    · have hyU := hWU hy
      have hb : N'.b y = N.b y * c z / r z := by
        change N.b y * c y / r y = _
        rw [hcU y hyU, hrU y hyU]
      have ha' : N'.a = N.a * k / s := rfl
      rw [hfv, hg_def, Set.indicator_of_mem hy, Set.indicator_of_mem hy, Kernel.density, hb,
        ha', hlU y hyU, (hUp y hyU).2.2, hAQ]
      push_cast
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring
    · rw [hfv, hg_def, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp only [zero_mul, Complex.ofReal_zero, mul_zero]
  have hPint : ∀ y, f.val y * P.density N (τ x) y = AP * (g y : ℂ) := by
    intro y
    by_cases hy : y ∈ W
    · have hyU := hWU hy
      rw [hfv, hg_def, Set.indicator_of_mem hy, Set.indicator_of_mem hy, Kernel.density,
        hlU y hyU, (hUp y hyU).2.1, hAP]
      push_cast
      ring
    · rw [hfv, hg_def, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp only [zero_mul, Complex.ofReal_zero, mul_zero]
  have hQJ : Q.J x (Q.hat f) = (s : ℂ) * (AQ * ∫ y, (g y : ℂ) ∂P.dx) := by
    rw [(hQ.represents N' x hx f).2]
    simp_rw [hQint]
    rw [hdx, integral_smul_measure, integral_const_mul, ENNReal.toReal_ofReal hs.le,
      Complex.real_smul]
  have hPJ : P.J (τ x) (P.hat f) = AP * ∫ y, (g y : ℂ) ∂P.dx := by
    rw [(hP.represents N (τ x) hτx f).2]
    simp_rw [hPint]
    rw [integral_const_mul]
  have hJ : (c x : ℂ) * Q.J x (Q.hat f) = (((k : ℝ) * r x : ℝ) : ℂ) * P.J (τ x) (P.hat f) :=
    J_change hTF hG P Q hP.coherent τ hrel hτ hk hc hx f
  rw [hQJ, hPJ] at hJ
  by_cases h0 : Q.iHat x z = 0 ∧ P.iHat (τ x) z = 0
  · rw [h0.1, h0.2, mul_zero]
  -- `g` is integrable, and its integral is positive
  have hcz := (hc z hz).1
  have hcx := (hc x hx).1
  have hlz := hlpos z hz
  have ha := N.positive
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 hk0
  have hint : Integrable g P.dx := by
    rcases not_and_or.1 h0 with hQ0 | hP0
    · have h1 := (hQ.represents N' x hx f).1
      simp_rw [hQint] at h1
      rw [hdx, integrable_smul_measure (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top] at h1
      have hA : AQ ≠ 0 := mul_ne_zero (by
        exact_mod_cast (div_pos (mul_pos (div_pos (mul_pos ha hk') hs) (hrpos z))
          (mul_pos hcz hlz)).ne') hQ0
      have h2 := h1.const_mul AQ⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hA, one_mul] at h2
      exact h2.re.congr (Eventually.of_forall fun y => Complex.ofReal_re (g y))
    · have h1 := (hP.represents N (τ x) hτx f).1
      simp_rw [hPint] at h1
      have hA : AP ≠ 0 := mul_ne_zero (by exact_mod_cast (div_pos ha hlz).ne') hP0
      have h2 := h1.const_mul AP⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hA, one_mul] at h2
      exact h2.re.congr (Eventually.of_forall fun y => Complex.ofReal_re (g y))
  have hgpos : ∀ y ∈ W, 0 < 1 / N.b y := fun y hy =>
    one_div_pos.2 (N.toralPositive y (hregU y (hWU hy)))
  have hgnn : 0 ≤ g := fun y => by
    by_cases hy : y ∈ W
    · rw [hg_def, Set.indicator_of_mem hy]
      exact (hgpos y hy).le
    · rw [hg_def, Set.indicator_of_notMem hy]
      exact le_refl _
  have hsupp : Function.support g = W := by
    ext y
    by_cases hy : y ∈ W
    · rw [Function.mem_support, hg_def, Set.indicator_of_mem hy]
      exact iff_of_true (hgpos y hy).ne' hy
    · rw [Function.mem_support, hg_def, Set.indicator_of_notMem hy]
      exact iff_of_false (fun h => h rfl) hy
  have hIpos : 0 < ∫ y, g y ∂P.dx := by
    rw [integral_pos_iff_support_of_nonneg hgnn hint, hsupp]
    exact hWo.measure_pos P.dx ⟨z, hzW⟩
  have hI : (∫ y, (g y : ℂ) ∂P.dx) ≠ 0 := by
    rw [integral_complex_ofReal]
    exact_mod_cast hIpos.ne'
  have key := mul_right_cancel₀ hI (by linear_combination hJ :
    ((c x : ℂ) * s * AQ) * (∫ y, (g y : ℂ) ∂P.dx) =
      (((k : ℝ) * r x : ℝ) : ℂ) * AP * (∫ y, (g y : ℂ) ∂P.dx))
  rw [hAQ, hAP] at key
  have hcx' : (c x : ℂ) ≠ 0 := by exact_mod_cast hcx.ne'
  have hcz' : (c z : ℂ) ≠ 0 := by exact_mod_cast hcz.ne'
  have hrz' : (r z : ℂ) ≠ 0 := by exact_mod_cast (hrpos z).ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hlz' : (lieDiscriminantFactor F z : ℂ) ≠ 0 := by exact_mod_cast hlz.ne'
  have ha' : (N.a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hk'' : ((k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  push_cast at key ⊢
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hcx' hrz')]
  linear_combination (norm := (field_simp; ring))
    ((c z : ℂ) * (lieDiscriminantFactor F z : ℂ) / ((N.a : ℂ) * ((k : ℝ) : ℂ))) * key

end Group

/-- `KernelChangeStatement` holds given the Fourier and regular-locus statements. -/
theorem kernelChange_of (hF : FourierStatement.{u}) (hR : RegularLocusStatement.{u}) :
    KernelChangeStatement.{u} := by
  intro F _ _ _ _ _ G _ _ ψ ψ' P Q hP hQ
  refine ⟨ChangeAutomorphism.existsUnique_pairing_change ψ ψ' P.pairing Q.pairing,
    fun τ hrel => ?_⟩
  have hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x :=
    ChangeAutomorphism.pairing_change_smul hrel
  have hG := hP.reductive
  refine ⟨hτ, cartanFactor hG τ hτ, fun x hx => ⟨ChangeCartan.regular_map hG τ hτ hx,
    ChangeCartan.torus_map τ hτ x, ChangeCartan.sqrt_det_pos _,
    ⟨ChangeCartan.restrictEquiv τ (ChangeCartan.map_lie hG τ hτ) x, fun v => rfl, rfl⟩,
    ChangeMeasures.dZ_change hF.1 hG P Q τ hrel hτ (hP.haar x hx) (hQ.haar x hx),
    ChangeCartan.factor_identity τ (ChangeCartan.map_lie hG τ hτ) x⟩,
    fun c hc x z hx hz => iHat_change hF.2 hF.1 hR hG P Q hP hQ τ hrel hτ hc hx hz⟩

end ChangeReduction

end Langlands.Endoscopy.LieKernel
