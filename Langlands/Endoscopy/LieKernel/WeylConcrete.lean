import Langlands.Endoscopy.LieKernel.WeylOrbitChart
import Langlands.Endoscopy.LieKernel.WeylCartanFacts
import Langlands.Endoscopy.LieKernel.WeylReduction
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.AffineBracketMatrix
import Langlands.Endoscopy.LieKernel.WeylFibres
import Langlands.Endoscopy.LieKernel.WeylLinear
import Langlands.Endoscopy.Weighted.OrbitalSlicesProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # The orbit decomposition of the self-dual measure of a rational Lie algebra -/

noncomputable section
open scoped Topology NNReal ENNReal

namespace Langlands.Endoscopy.LieKernel.WeylConcrete

open Filter Set Metric MeasureTheory Measure WeylCosetChart

section Abstract

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F]
  {A : Type*} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
  [IsUltrametricDist Y]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Haar measures in an exponential chart on all small open sets.** If the Haar measure of
`G` on exponential images of the open neighbourhoods of `0` inside some neighbourhood is `a`
times the Haar measure of `Y`, then the same holds for all open subsets of a smaller
neighbourhood. -/
theorem haar_chart [MeasurableSpace Y] [BorelSpace Y] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (dg : Measure G) [IsHaarMeasure dg] (dX : Measure Y) [IsAddHaarMeasure dX] (a : ℝ)
    (hamb : ∃ U ∈ 𝓝 (0 : Y), ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      dg (e '' W) = ENNReal.ofReal a * dX W) :
    ∃ U ∈ 𝓝 (0 : Y), U ⊆ e.source ∧
      ∀ W ⊆ U, IsOpen W → dg (e '' W) = ENNReal.ofReal a * dX W := by
  have := FiniteDimensional.proper F Y
  have : CompleteSpace Y := FiniteDimensional.complete F Y
  let L := IsUltrametricDist.closedBall_openAddSubgroup Y (zero_lt_one' ℝ)
  obtain ⟨c, -, V, hV, hVs, hm⟩ := Tempered.exponentialLeftHaar dg dX i ρ e L.toAddSubgroup hi
    he h₀ hrep L.isOpen (isCompact_closedBall (0 : Y) 1)
  have hmeas : ∀ U ⊆ interior V, IsOpen U → IsCompact U → (c • dg) (e '' U) = dX U :=
    fun U hUV hUo hUc => by
      have hf1 : (c • dg) (e '' U) ≠ ∞ :=
        (hUc.image_of_continuousOn (e.continuousOn.mono
          (hUV.trans (interior_subset.trans hVs)))).measure_lt_top.ne
      exact (ENNReal.toReal_eq_toReal_iff' hf1 hUc.measure_lt_top.ne).mp
        (hm U (hUV.trans interior_subset) hUo hUc)
  have key : ∀ W ⊆ interior V, IsOpen W → (c • dg) (e '' W) = dX W := fun W hW hWo =>
    AmbientExponentialProof.measure_image_eq_of_compact_open dX (c • dg) e
      (interior_subset.trans hVs) hmeas hWo hW
  obtain ⟨U₀, hU₀, hamb⟩ := hamb
  obtain ⟨W, hWo, h0W, hW1, hW2, hfin⟩ := CartanExponentialProof.exists_small isOpen_interior
    isOpen_interior (mem_interior_iff_mem_nhds.mpr hU₀) (mem_interior_iff_mem_nhds.mpr hV)
  obtain ⟨hW0, hWt⟩ := hfin dX inferInstance
  have e2 := key W hW2 hWo
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    hamb W (hW1.trans interior_subset) hWo h0W, ← mul_assoc] at e2
  have hca : (c : ℝ≥0∞) * ENNReal.ofReal a = 1 :=
    (ENNReal.mul_left_inj hW0 hWt).mp (e2.trans (one_mul _).symm)
  refine ⟨interior V, interior_mem_nhds.mpr hV, interior_subset.trans hVs,
    fun W' hW' hW'o => ?_⟩
  rw [← key W' hW' hW'o, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc,
    mul_comm (ENNReal.ofReal a), hca, one_mul]

/-- **Exponential coordinates separate cosets of a subgroup near `1`.** If the elements of `H`
near `1` are exponentials of small elements of `𝔱`, and `𝔮` is a complement of `𝔱`, then two
small elements of `𝔮` whose exponentials lie in the same right coset of `H` are equal. -/
theorem injective_near (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (𝔱 𝔮 : Submodule F Y) (hc : IsCompl 𝔱 𝔮) (H : Subgroup G)
    (hcov : ∀ V ∈ 𝓝 (0 : 𝔱), ∃ U ∈ 𝓝 (1 : G), ∀ h ∈ H, h ∈ U → ∃ v ∈ V, e v = h) :
    ∃ ε > 0, ∀ w w' : 𝔮, ‖w‖ < ε → ‖w'‖ < ε → e w' * (e w)⁻¹ ∈ H → w = w' := by
  have : CompleteSpace 𝔱 := FiniteDimensional.complete F 𝔱
  have : CompleteSpace 𝔮 := FiniteDimensional.complete F 𝔮
  set Φ : 𝔱 × 𝔮 → Y := fun p => WeylExpChart.law e ((p.1 : Y), (p.2 : Y)) with hΦdef
  have hΦ : HasStrictFDerivAt Φ ((sumEquiv 𝔱 𝔮 hc : (𝔱 × 𝔮) ≃L[F] Y) : 𝔱 × 𝔮 →L[F] Y) 0 := by
    have hl := (WeylExpChart.hasStrictFDerivAt_law i ρ e hi he h₀ hrep).1
    have hinc : HasStrictFDerivAt (fun p : 𝔱 × 𝔮 => ((p.1 : Y), (p.2 : Y)))
        ((𝔱.subtypeL).prodMap (𝔮.subtypeL)) 0 :=
      ((𝔱.subtypeL).prodMap (𝔮.subtypeL)).hasStrictFDerivAt
    have h := HasStrictFDerivAt.comp (x := (0 : 𝔱 × 𝔮)) hl hinc
    have hL' : ((sumEquiv 𝔱 𝔮 hc : (𝔱 × 𝔮) ≃L[F] Y) : 𝔱 × 𝔮 →L[F] Y) =
        (WeylExpChart.plus F).comp ((𝔱.subtypeL).prodMap (𝔮.subtypeL)) := by
      ext p <;> simp [WeylExpChart.plus_apply]
    rw [hL']
    exact h
  let Θ := hΦ.toOpenPartialHomeomorph Φ
  have hO : Θ.source ∈ 𝓝 (0 : 𝔱 × 𝔮) :=
    Θ.open_source.mem_nhds hΦ.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp hO
  obtain ⟨U, hU, hUH⟩ := hcov (ball 0 r) (ball_mem_nhds 0 hr)
  have hc0 : ContinuousAt (fun w : 𝔮 => e (w : Y)) 0 :=
    (e.continuousAt he).comp (f := fun w : 𝔮 => (w : Y)) continuous_subtype_val.continuousAt
  have h2 : ContinuousAt (fun p : 𝔮 × 𝔮 => e (p.2 : Y)) 0 := by
    have h := ContinuousAt.comp_of_eq hc0 (continuousAt_snd (p := (0 : 𝔮 × 𝔮))) rfl
    exact h
  have h1 : ContinuousAt (fun p : 𝔮 × 𝔮 => e (p.1 : Y)) 0 := by
    have h := ContinuousAt.comp_of_eq hc0 (continuousAt_fst (p := (0 : 𝔮 × 𝔮))) rfl
    exact h
  have hcont : ContinuousAt (fun p : 𝔮 × 𝔮 => e (p.2 : Y) * (e (p.1 : Y))⁻¹) 0 :=
    h2.mul h1.inv
  have hU1 : U ∈ 𝓝 (e ((0 : 𝔮 × 𝔮).2 : Y) * (e ((0 : 𝔮 × 𝔮).1 : Y))⁻¹) := by
    simpa [h₀] using hU
  have hU' := hcont.preimage_mem_nhds hU1
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp hU'
  refine ⟨min r s, lt_min hr hs, fun w w' hw hw' hH => ?_⟩
  have hmem : (w, w') ∈ ball (0 : 𝔮 × 𝔮) s := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (hw.trans_le (min_le_right _ _)) (hw'.trans_le (min_le_right _ _))
  obtain ⟨v, hv, hve⟩ := hUH _ hH (hsU hmem)
  have h1 : Φ (v, w) = Φ (0, w') := by
    simp only [hΦdef, WeylExpChart.law]
    rw [hve, inv_mul_cancel_right, Submodule.coe_zero, h₀, one_mul]
  have hvw : (v, w) ∈ Θ.source := hrO (by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hv) (hw.trans_le (min_le_left _ _)))
  have h0w : ((0 : 𝔱), w') ∈ Θ.source := hrO (by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (by rw [norm_zero]; exact hr) (hw'.trans_le (min_le_left _ _)))
  exact (Prod.mk.inj (Θ.injOn hvw h0w h1)).2

end Abstract

section Concrete

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MulAction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
open scoped Langlands.Endoscopy.LieKernel.Instances Matrix

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open HarmonicAnalysis HarmonicAnalysis.UnitConjugation in
omit [CharZero F] in
/-- The self-dual measure of the Lie algebra is invariant under the adjoint action. -/
theorem dx_map_smul {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (g : rationalPoints G) :
    P.dx.map (fun y => g • y) = P.dx := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let c : Space G ≃ₗ[F] Space G :=
    { toFun := fun y => g • y
      invFun := fun y => g⁻¹ • y
      map_add' := (RationalLie.conjugation G g).map_add
      map_smul' := (RationalLie.conjugation G g).map_smul
      left_inv := inv_smul_smul g
      right_inv := smul_inv_smul g }
  exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ P.pairing.form P.pairing.form
    P.pairing.symmetric P.pairing.symmetric P.pairing.nonsingular P.pairing.nonsingular c
    (LinearEquiv.refl F _) (fun v w => P.pairing.invariant g v w)
    (by rw [LinearEquiv.det_refl, map_one])

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- The differential of a matrix representation intertwines the adjoint action with
conjugation by the matrices of the representation. -/
theorem kernelDifferential_smul {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (g : rationalPoints G) (x : Space G) :
    ρ.kernelDifferential F (g • x) =
      (ρ.rationalMatrix g : Matrix (Fin n) (Fin n) F) * ρ.kernelDifferential F x *
        ((ρ.rationalMatrix g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
  let k := AffineWeil.sectionsCoeffEquiv F G g
  let m : GL (Fin n) F := ρ.affineMatrix (.of (CommRingCat.of F) F) k
  have he : ρ.kernelDifferential F (g • x) =
      (m : Matrix (Fin n) (Fin n) F) * ρ.kernelDifferential F x *
        (↑m⁻¹ : Matrix (Fin n) (Fin n) F) :=
    ρ.tangentMatrix_conjugation F k x.toMul
  have hm : ρ.rationalMatrix g = m := by
    rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
    rfl
  rw [he, map_inv, hm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
/-- Elements of the Cartan of a point commute with the point. -/
theorem lie_point_eq_zero {x z : Space G} (hz : z ∈ Cartan G x) : ⁅z, x⁆ = 0 := by
  have h := LinearMap.mem_ker.mp hz
  rw [LieModule.toEnd_apply_apply] at h
  rw [← lie_skew, h, neg_zero]

omit [CharZero F] in
/-- The action of `ad z` on the range of `ad x`, for `z` in the Cartan of `x`, as a linear map
in `z`. -/
def adRange (x : Space G) :
    Cartan G x →ₗ[F] Module.End F (LinearMap.range (LieAlgebra.ad F (Space G) x)) where
  toFun v := (LieAlgebra.ad F (Space G) v.val).restrict
    (fun _ hw => WeylLinear.lie_mem_range (K := F) (lie_point_eq_zero v.2) hw)
  map_add' v w := by
    ext u
    simp
  map_smul' c v := by
    ext u
    simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [LocallyOfFiniteType G.X.hom] in
theorem adRange_apply (x : Space G) (v : Cartan G x)
    (w : LinearMap.range (LieAlgebra.ad F (Space G) x)) :
    (adRange x v w : Space G) = ⁅v.val, (w : Space G)⁆ := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- On the points of the Cartan of a regular point `x` with the same Cartan, the discriminant
is the determinant of the action on the range of `ad x`, and this action is injective. -/
theorem lieDiscriminant_eq_det_adRange {x : Space G} (hx : Regular G x) {v : Cartan G x}
    (hv : Cartan G v.val = Cartan G x) :
    lieDiscriminant F v.val = LinearMap.det (adRange x v) ∧ Function.Injective (adRange x v) := by
  have hc := WeylCartanFacts.isCompl_cartan_range hx
  refine ⟨WeylLinear.lieDiscriminant_eq_det (lie_point_eq_zero v.2) hc hv, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have h1 : (w : Space G) ∈ Cartan G x := by
    rw [← hv]
    rw [WeylCartanFacts.cartan_eq_ker_ad, LinearMap.mem_ker, LieAlgebra.ad_apply,
      ← adRange_apply, LinearMap.mem_ker.mp hw, Submodule.coe_zero]
  exact Subtype.ext ((Submodule.disjoint_def.mp hc.disjoint) _ h1 w.2)

omit [CharZero F] in
open HarmonicAnalysis in
/-- **The determinant factor.** For `z` in the Cartan of a regular point `x` with the same Cartan,
`ad z` is a linear automorphism of the range of `ad x`, and it scales the additive Haar measures
of the range by the inverse of `lieDiscriminantFactor F z ^ 2 = |D(z)|`, which is positive. -/
theorem exists_adRange_equiv {x : Space G} (hx : Regular G x) {v : Cartan G x}
    (hv : Cartan G v.val = Cartan G x) :
    0 < lieDiscriminantFactor F v.val ∧
    ∃ D : LinearMap.range (LieAlgebra.ad F (Space G) x) ≃ₗ[F]
        LinearMap.range (LieAlgebra.ad F (Space G) x),
      (∀ w, (D w : Space G) = ⁅v.val, (w : Space G)⁆) ∧
      ∀ (m : Measure (LinearMap.range (LieAlgebra.ad F (Space G) x))) [m.IsAddHaarMeasure],
        m.map D = (ENNReal.ofReal (lieDiscriminantFactor F v.val ^ 2))⁻¹ • m := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  obtain ⟨hdet, hinj⟩ := lieDiscriminant_eq_det_adRange hx hv
  let D := LinearEquiv.ofInjectiveEndo (adRange x v) hinj
  have hD : (LinearEquiv.det D : F) = lieDiscriminant F v.val := by
    rw [LinearEquiv.coe_det, hdet]
    rfl
  have hne : lieDiscriminant F v.val ≠ 0 := by
    rw [← hD]
    exact (LinearEquiv.det D).ne_zero
  have hsq : lieDiscriminantFactor F v.val ^ 2 =
      ((distribHaarChar F (LinearEquiv.det D) : ℝ≥0) : ℝ) := by
    rw [lieDiscriminantFactor, Real.sq_sqrt (AbsoluteValue.nonneg _ _),
      HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, hD]
  refine ⟨Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos hne), D,
    fun w => rfl, fun m _ => ?_⟩
  have hc0 : distribHaarChar F (LinearEquiv.det D) ≠ 0 := distribHaarChar_pos.ne'
  rw [map_linearEquiv_addHaar m D, hsq, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def,
    ENNReal.coe_inv hc0]

open Plancherel in
/-- The discriminant factor is locally constant on the points of the Cartan of a regular
point `x` that have the same Cartan. -/
theorem eventually_lieDiscriminantFactor_eq {x : Space G} (hx : Regular G x) {z₀ : Cartan G x}
    (hz₀ : z₀ ∈ WeylFibres.generic x) :
    ∀ᶠ v in 𝓝 z₀, lieDiscriminantFactor F v.val = lieDiscriminantFactor F z₀.val := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let 𝔮 := LinearMap.range (LieAlgebra.ad F (Space G) x)
  let b := Module.finBasis F 𝔮
  have : IsModuleTopology F (Matrix (Fin (Module.finrank F 𝔮)) (Fin (Module.finrank F 𝔮)) F) :=
    inferInstanceAs (IsModuleTopology F (Fin _ → Fin _ → F))
  let f : Cartan G x → F := fun v => (LinearMap.toMatrix b b (adRange x v)).det
  have hf : Continuous f :=
    (IsModuleTopology.continuous_of_linearMap
      ((LinearMap.toMatrix b b).toLinearMap ∘ₗ adRange x)).matrix_det
  have hfeq : ∀ v ∈ WeylFibres.generic x, lieDiscriminant F v.val = f v := fun v hv => by
    rw [(lieDiscriminant_eq_det_adRange hx hv).1, ← LinearMap.det_toMatrix b]
  have hne : f z₀ ≠ 0 := by
    rw [← hfeq z₀ hz₀]
    obtain ⟨h, -⟩ := exists_adRange_equiv hx hz₀
    intro h0
    rw [lieDiscriminantFactor, h0, map_zero, Real.sqrt_zero] at h
    exact lt_irrefl _ h
  filter_upwards [(WeylFibres.isOpen_generic hx).mem_nhds hz₀,
    (hf.tendsto z₀).eventually (Unramified.eventually_residueNormalizedAbsoluteValue_eq hne)]
    with v hv hfv
  rw [lieDiscriminantFactor, lieDiscriminantFactor, hfeq v hv, hfeq z₀ hz₀, hfv]

open HarmonicAnalysis HarmonicAnalysis.UnitConjugation in
/-- The self-dual measures of the restricted pairing on the Cartan of a regular point and on the
range of `ad x` are additive Haar measures. -/
theorem isAddHaarMeasure_dZ_dQ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) {x : Space G}
    (hx : Regular G x) :
    (P.dZ x).IsAddHaarMeasure ∧ (pairingSelfDualMeasure ψ (P.pairing.form.restrict
      (LinearMap.range (LieAlgebra.ad F (Space G) x)))).IsAddHaarMeasure := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hc := WeylCartanFacts.isCompl_cartan_range hx
  have hs := P.pairing.symmetric
  have horth : ∀ v ∈ Cartan G x, ∀ w ∈ LinearMap.range (LieAlgebra.ad F (Space G) x),
      P.pairing.form v w = 0 := fun v hv w hw => by
    obtain ⟨u, rfl⟩ := hw
    exact WeylCartanFacts.form_cartan_bracket hx P.pairing hv u
  have horth' : ∀ w ∈ LinearMap.range (LieAlgebra.ad F (Space G) x), ∀ v ∈ Cartan G x,
      P.pairing.form w v = 0 := fun w hw v hv => by
    rw [hs.eq w v]; exact horth v hv w hw
  constructor
  · let 𝔱 := Cartan G x
    have := IsModuleTopology.isTopologicalAddGroup F 𝔱
    have := locallyCompactSpace_of_finiteDimensional F 𝔱
    have := secondCountableTopology_of_finiteDimensional F 𝔱
    have := compactOpenExhaustion_of_finiteDimensional F 𝔱
    exact isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ
      (WeylSplit.isSymm_restrict hs _) (WeylSplit.nondegenerate_restrict hs
        P.pairing.nonsingular hc horth))
  · let 𝔮 := LinearMap.range (LieAlgebra.ad F (Space G) x)
    have := IsModuleTopology.isTopologicalAddGroup F 𝔮
    have := locallyCompactSpace_of_finiteDimensional F 𝔮
    have := secondCountableTopology_of_finiteDimensional F 𝔮
    have := compactOpenExhaustion_of_finiteDimensional F 𝔮
    exact isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ
      (WeylSplit.isSymm_restrict hs _) (WeylSplit.nondegenerate_restrict hs
        P.pairing.nonsingular hc.symm horth'))

open HarmonicAnalysis CartanExponentialProof in
/-- **The torus chart.** Near `0`, the Lie exponential of the Cartan of a regular point `x` is a
continuous map into the torus of `x` that carries `b(x)` times the self-dual measure of the Cartan
to the torus measure on all small open sets, and every element of the torus near `1` is the Lie
exponential of an element of any given neighbourhood of `0`. -/
theorem torus_chart {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (N : P.Normalization)
    {x : Space G} (hx : Regular G x) :
    ∃ U ∈ 𝓝 (0 : Cartan G x), ∃ f : Cartan G x → torus G x, ContinuousOn f U ∧
      (∀ v ∈ U, IsLieExponential G v.val (f v).val) ∧
      (∀ W ⊆ U, IsOpen W →
        (P.measures x hx).dh (f '' W) = ENNReal.ofReal (N.b x) * P.dZ x W) ∧
      ∀ V ∈ 𝓝 (0 : Cartan G x), ∃ O ∈ 𝓝 (1 : rationalPoints G), ∀ h ∈ torus G x, h ∈ O →
        ∃ v ∈ V, IsLieExponential G v.val h := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have hS := (P.measures x hx).closed
  have : LocallyCompactSpace (torus G x) := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (torus G x) :=
    hS.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  obtain ⟨_, _, _⟩ := lie_top (G := G)
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hC := cartan_closed (G := G) x
  have : LocallyCompactSpace (Cartan G x) := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (Cartan G x) :=
    hC.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hdZ : (P.dZ x).IsAddHaarMeasure := (isAddHaarMeasure_dZ_dQ P hx).1
  obtain ⟨-, c, hc⟩ := WeylCartanFacts.exists_toralChart hx
  obtain ⟨a, ha, hv⟩ := c.volume (P.dZ x) (P.measures x hx).dh
  -- the chart constant is `b(x)`
  have hE : CartanExponential G x (a • P.dZ x) (P.measures x hx).dh :=
    of_chart c hc fun A hA hAs => by rw [Measure.smul_apply]; exact hv A hA hAs
  have hab : (a : ℝ≥0∞) = ENNReal.ofReal (N.b x) := by
    obtain ⟨U, hU, h0, -, hm⟩ := hE
    obtain ⟨U', hU', h0', -, hm'⟩ := N.toral x hx
    obtain ⟨W, hWo, h0W, hW, hW', hfin⟩ := exists_small hU hU' h0 h0'
    have e1 := (hm W hW hWo h0W).trans (hm' W hW' hWo h0W).symm
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
      at e1
    exact (ENNReal.mul_left_inj (hfin _ hdZ).1 (hfin _ hdZ).2).mp e1
  refine ⟨c.src, c.op.mem_nhds c.src.zero_mem, c.f, c.cont, hc, fun W hW hWo => ?_,
    fun V hV => ?_⟩
  · rw [hv W hWo hW, ENNReal.smul_def, smul_eq_mul, hab]
  · -- the image of a small open neighbourhood of `0` is open in the torus
    have hVo : IsOpen ((c.src : Set (Cartan G x)) ∩ interior V) := c.op.inter isOpen_interior
    have himg : IsOpen (c.f '' ((c.src : Set (Cartan G x)) ∩ interior V)) := by
      have h := c.chart.isOpen_image_of_subset_source hVo Set.inter_subset_left
      exact h
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp himg
    have h1 : (1 : torus G x) ∈ c.f '' ((c.src : Set (Cartan G x)) ∩ interior V) :=
      ⟨0, ⟨c.src.zero_mem, mem_interior_iff_mem_nhds.mpr hV⟩, c.zero⟩
    refine ⟨O, hO.mem_nhds (by rw [← hOeq] at h1; exact h1), fun h hh hO' => ?_⟩
    have : (⟨h, hh⟩ : torus G x) ∈ c.f '' ((c.src : Set (Cartan G x)) ∩ interior V) := by
      rw [← hOeq]; exact hO'
    obtain ⟨v, ⟨hvs, hvV⟩, hvh⟩ := this
    refine ⟨v, interior_subset hvV, ?_⟩
    have := hc v hvs
    rwa [hvh] at this

open HarmonicAnalysis in
/-- The density on the Cartan of `x`: `b(x) / a · |D(v)|` on the points with the same Cartan as
`x`, and `0` elsewhere. -/
def cartanDensity {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} (N : P.Normalization)
    (x : Space G) (v : Cartan G x) : ℝ≥0 :=
  (WeylFibres.generic x).indicator
    (fun v => Real.toNNReal (N.b x / N.a * lieDiscriminantFactor F v.val ^ 2)) v

open HarmonicAnalysis in
/-- The density `cartanDensity N x` is measurable: it vanishes off the open set of points with the
same Cartan as `x` and is locally constant on it. -/
theorem measurable_cartanDensity {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ}
    (N : P.Normalization) {x : Space G} (hx : Regular G x) :
    Measurable (cartanDensity N x) := by
  classical
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let f : Cartan G x → ℝ≥0 := fun v => Real.toNNReal (N.b x / N.a * lieDiscriminantFactor F v.val ^ 2)
  have hfun : cartanDensity N x = (WeylFibres.generic x).piecewise f 0 := by
    funext v
    exact congrFun (Set.piecewise_eq_indicator (s := WeylFibres.generic x) (f := f)).symm v
  rw [hfun]
  refine ContinuousOn.measurable_piecewise (fun v hv => ?_) continuousOn_const
    (WeylFibres.isOpen_generic hx).measurableSet
  refine ContinuousAt.continuousWithinAt ?_
  refine (continuousAt_const (y := f v)).congr ?_
  filter_upwards [eventually_lieDiscriminantFactor_eq hx hv] with w hw
  simp only [f, hw]

set_option maxHeartbeats 1600000 in
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation AmbientExponentialProof
  CharZeroLocalField CartanExponentialProof Weighted.LocalExp GroupScheme.Lie in
/-- **The orbit decomposition on one Cartan.** For a regular point `x`, the image of the product
of the density `cartanDensity N x` times the self-dual measure of the Cartan with the quotient
measure on `T(F)\G(F)` under `(z, T g) ↦ g⁻¹ • z` is `weylOrder G x` times the self-dual measure
of the Lie algebra restricted to the image of the generic part of the Cartan. -/
theorem map_orbit_cartan {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (N : P.Normalization)
    {x : Space G} (hx : Regular G x) (hw : 0 < weylOrder G x) :
    (((P.dZ x).withDensity (fun v => (cartanDensity N x v : ℝ≥0∞))).prod
        (P.measures x hx).ν).map (WeylFibres.orb hx) =
      (weylOrder G x : ℝ≥0∞) •
        P.dx.restrict (WeylFibres.orb hx '' (WeylFibres.generic x ×ˢ univ)) := by
  classical
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hdx : P.dx.IsAddHaarMeasure := by
    have := IsModuleTopology.isTopologicalAddGroup F (Space G)
    have := locallyCompactSpace_of_finiteDimensional F (Space G)
    have := secondCountableTopology_of_finiteDimensional F (Space G)
    have := compactOpenExhaustion_of_finiteDimensional F (Space G)
    exact isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
  -- the normed structures
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have hmono : Mono ρ.hom.hom := hρ.mono_overHom
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
  have hdi : Function.Injective d := kernelDifferential_injective ρ hmono
  let N0 : NormedAddCommGroup (Space G) :=
    NormedAddCommGroup.induced (Space G) (Matrix (Fin n) (Fin n) F) d hdi
  let M : MetricSpace (Space G) := N0.toMetricSpace.replaceTopology hde.eq_induced
  let NG : NormedAddCommGroup (Space G) :=
    { N0 with toMetricSpace := M, dist_eq := N0.dist_eq }
  let : NormedSpace F (Space G) := ⟨fun c v => by
    change ‖d (c • v)‖ ≤ ‖c‖ * ‖d v‖
    rw [map_smul]
    exact norm_smul_le c (d v)⟩
  let : IsUltrametricDist (Space G) := ⟨fun a b c => by
    change ‖d a - d c‖ ≤ max ‖d a - d b‖ ‖d b - d c‖
    simpa only [dist_eq_norm] using dist_triangle_max (d a) (d b) (d c)⟩
  -- the exponential chart
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hbd := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hbd hρ hp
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
    lieExponential_unique hg (he X hX).1
  -- the decomposition `𝔤 = 𝔱 ⊕ 𝔮`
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
  have hρ : ∀ z₀ ∈ WeylFibres.generic x, ∀ᶠ v in 𝓝 z₀,
      (cartanDensity N x v : ℝ≥0∞) = cartanDensity N x z₀ := fun z₀ hz₀ => by
    filter_upwards [(WeylFibres.isOpen_generic hx).mem_nhds hz₀,
      eventually_lieDiscriminantFactor_eq hx hz₀] with v hv hl
    simp only [cartanDensity, indicator_of_mem hv, indicator_of_mem hz₀, hl]
  have hρ0 : ∀ v ∉ WeylFibres.generic x, (cartanDensity N x v : ℝ≥0∞) = 0 := fun v hv => by
    rw [cartanDensity, indicator_of_notMem hv, ENNReal.coe_zero]
  have hpa := N.positive
  have hpb := N.toralPositive x hx
  have hlin : ∀ z₀ ∈ WeylFibres.generic x, ∃ (dd : Space G →L[F] Space G) (D : 𝔮 ≃L[F] 𝔮)
      (δ : ℝ≥0∞), (∀ m, i (dd m) = i z₀ * i m - i m * i z₀) ∧ (∀ w, (D w : Space G) = dd w) ∧
      dQ.map D = δ • dQ ∧
      (cartanDensity N x z₀ : ℝ≥0∞) * ENNReal.ofReal (N.a / N.b x) * δ = 1 := fun z₀ hz₀ => by
    obtain ⟨hpos, D, hD, hm⟩ := exists_adRange_equiv hx hz₀
    refine ⟨LinearMap.toContinuousLinearMap (LieAlgebra.ad F (Space G) z₀.val),
      LinearEquiv.toContinuousLinearEquiv D,
      (ENNReal.ofReal (lieDiscriminantFactor F z₀.val ^ 2))⁻¹,
      fun m => ρ.kernelDifferential_commutator F z₀.val m, fun w => hD w, hm dQ, ?_⟩
    have hL : 0 < lieDiscriminantFactor F z₀.val ^ 2 := pow_pos hpos 2
    have h1 : N.b x / N.a * lieDiscriminantFactor F z₀.val ^ 2 * (N.a / N.b x) =
        lieDiscriminantFactor F z₀.val ^ 2 := by
      field_simp
    rw [cartanDensity, indicator_of_mem hz₀]
    show ENNReal.ofReal (N.b x / N.a * lieDiscriminantFactor F z₀.val ^ 2) *
      ENNReal.ofReal (N.a / N.b x) * (ENNReal.ofReal (lieDiscriminantFactor F z₀.val ^ 2))⁻¹ = 1
    rw [← ENNReal.ofReal_mul (by positivity), h1]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top
  have := sFinite_measures_ν P.dg P.measures x hx
  have hS := (P.measures x hx).closed
  let := rationalPoint_secondCountableTopology F G
  have : LocallyCompactSpace (torus G x) := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (torus G x) :=
    hS.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : (P.measures x hx).dh.Regular := inferInstance
  exact WeylOrbitChart.map_orbit i ρ' e hde h0 he0 hrep hact 𝔱 𝔮 hc (torus G x)
    (P.measures x hx).closed P.dg.val (P.measures x hx).dh (P.measures x hx).ν
    (P.measures x hx).compat P.dx (P.dZ x) dQ hX (dx_map_smul P) N.a (N.b x) hpb hdg hH₀ hQ
    (WeylFibres.generic x) (WeylFibres.isOpen_generic hx) _ hρ hρ0 hlin (WeylFibres.orb hx)
    (WeylFibres.continuous_orb hx) (fun v g => rfl) (weylOrder G x) hw
    (fun y hy => WeylFibres.card_fibre hx hy)

end Concrete

end Langlands.Endoscopy.LieKernel.WeylConcrete
