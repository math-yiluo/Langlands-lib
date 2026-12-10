import Langlands.Shimura.Unitary.HarrisClozelAdelicFibreCentralizers
import Langlands.Shimura.Unitary.HarrisClozelUnitaryFibreCoset
import Langlands.Shimura.Unitary.HarrisClozelDivisionFibreCoset
import Langlands.TraceFormula.GeneralLinearBaseChangeFullMatching

/-! # Matching of orbital integrals on a regular twisted norm fibre over `ℚ`

Let `a ∈ Aˣ` be unitary and regular, `y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a`, and `y' ∈ G₀(𝔸_ℚ)`
whose image in `G_ℚ(𝔸_ℚ)` is `g⁻¹ (1 ⊗ a) g`. Let `T` be a finite set of places of `ℚ` outside
of which `y`, `y'` and `g` are integral and the coset conditions for the good levels hold. If the
test functions on `G_ℚ(𝔸_ℚ)` and `G₀(𝔸_ℚ)` are restricted tensor products over `T` of local
functions with matching local orbital integrals at every place of `T`, for local centralizer
measures that correspond under the local centralizer correspondences, then the global twisted
orbital integral at `y` and the global orbital integral at `y'` are compared as follows
(`divisionUnitaryOrbital_matching`). Let `M`, `M'` be measures on the global centralizers such
that the image of `M` under the adelic centralizer correspondence is `s M'`, and let `ν`, `ν'` be
quotient measures compatible with the ambient Haar measures and `M`, `M'`. Then
`(s c_F) · TO_y(φ) = c_E · O_{y'}(f)`, where `c_E`, `c_F` are the ratios of ambient to product
Haar measures. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'
  QuotientIntegration.isMulRightInvariant_map

section Split

variable {K : Type} [Field K] [NumberField K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] {T : Finset (Place K)} {m : ℕ} (d : Fin m ≃ T)
  (Θ : AdelicGroupPoints K G →* AdelicGroupPoints K G)
  (θ : ∀ i, PlaceGroupPoints K G i →* PlaceGroupPoints K G i)
  (hΘ : ∀ x i, atPlace K G i (Θ x) = θ i (atPlace K G i x)) (δ : AdelicGroupPoints K G)

/-- Commutativity of the full twisted centralizer descends to the twisted centralizer of the
component of `δ` away from `T`. -/
theorem awayCentralizer_mul_comm
    (hcomm : ∀ c e : twistedCentralizer Θ δ, c * e = e * c)
    (a b : twistedCentralizer (awayKernelTwist (T := T) Θ θ hΘ)
      ((finiteSetDecompositionFin K G T d).symm δ).2) :
    a * b = b * a := by
  let P := twistedCentralizerProductEquiv (finiteSetDecompositionFin K G T d)
    (piTwist fun k => θ (d k)) (awayKernelTwist (T := T) Θ θ hΘ) Θ
    (twist_finiteSetDecompositionFin (e := d) Θ θ hΘ) δ
  let lift : twistedCentralizer (awayKernelTwist (T := T) Θ θ hΘ)
      ((finiteSetDecompositionFin K G T d).symm δ).2 →* twistedCentralizer Θ δ :=
    P.toMonoidHom.comp
      { toFun := fun c => ⟨(1, c.val), Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, c.property⟩⟩
        map_one' := rfl
        map_mul' := fun c b => Subtype.ext (Prod.ext (one_mul _).symm rfl) }
  have hInj : Function.Injective lift := by
    intro c b h
    apply Subtype.ext
    exact congrArg (fun p => p.val.2) (P.injective h)
  apply hInj
  rw [map_mul, map_mul]
  exact hcomm _ _

/-- Membership in a box of the split twisted centralizer, in terms of components at places. -/
theorem mem_splitCentralizerBox_iff_atPlace
    (B : ∀ k : Fin m, Set (twistedCentralizer (θ (d k)) (atPlace K G (d k) δ)))
    (U : ∀ i, Subgroup (PlaceGroupPoints K G i)) (c : twistedCentralizer Θ δ) :
    c ∈ splitCentralizerBox (finiteSetDecompositionFin K G T d) (fun k => θ (d k))
        (awayKernelTwist (T := T) Θ θ hΘ) Θ (twist_finiteSetDecompositionFin (e := d) Θ θ hΘ) δ
        B (Subtype.val ⁻¹' (awayUnitSubgroup (T := T) U : Set _)) ↔
      (∀ k, centralizerAtPlace Θ θ hΘ (d k) c ∈ B k) ∧
        ∀ i ∉ T, atPlace K G i c.val ∈ U i := by
  change ((∀ k, centralizerAtPlace Θ θ hΘ (d k) c ∈ B k) ∧
    ((finiteSetDecompositionFin K G T d).symm c.val).2 ∈ awayUnitSubgroup U) ↔ _
  rw [mem_awayUnitSubgroup]
  exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem K G T d c.val hi]

/-- A box of the split twisted centralizer cut out by measurable sets at the places of `T` and
an open subgroup away from `T` is measurable. -/
theorem measurableSet_splitCentralizerBox_of_openSubgroup [LocallyOfFiniteType G.X.hom]
    (B : ∀ k : Fin m, Set (twistedCentralizer (θ (d k)) (atPlace K G (d k) δ)))
    (hB : ∀ k, MeasurableSet (B k)) (U : OpenSubgroup (awayKernel K G T)) :
    MeasurableSet (splitCentralizerBox (finiteSetDecompositionFin K G T d) (fun k => θ (d k))
      (awayKernelTwist (T := T) Θ θ hΘ) Θ (twist_finiteSetDecompositionFin (e := d) Θ θ hΘ) δ
      B (Subtype.val ⁻¹' (U : Set _))) := by
  have heq : splitCentralizerBox (finiteSetDecompositionFin K G T d) (fun k => θ (d k))
      (awayKernelTwist (T := T) Θ θ hΘ) Θ (twist_finiteSetDecompositionFin (e := d) Θ θ hΘ) δ
      B (Subtype.val ⁻¹' (U : Set _)) =
      (⋂ k, (fun c : twistedCentralizer Θ δ => splitCentralizerEval
        (finiteSetDecompositionFin K G T d) (fun j => θ (d j)) (awayKernelTwist (T := T) Θ θ hΘ)
        Θ (twist_finiteSetDecompositionFin (e := d) Θ θ hΘ) δ c k) ⁻¹' B k) ∩
        (fun c : twistedCentralizer Θ δ => ((finiteSetDecompositionFin K G T d).symm c.val).2) ⁻¹'
          (U : Set (awayKernel K G T)) := by
    ext c
    simp only [splitCentralizerBox, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [heq]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    apply (hB k).preimage
    apply Continuous.measurable
    apply continuous_induced_rng.mpr
    exact (atPlace K G (d k)).continuous.comp continuous_subtype_val
  · exact U.isOpen.measurableSet.preimage (continuous_snd.comp
      ((finiteSetDecompositionFin K G T d).symm.continuous.comp continuous_subtype_val)).measurable

end Split

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "jA" => AdelicGroupPoints.map ℚ G₀ GQ (unitaryDivisionInclusion D)

section Local

/-- **Local matching on a regular twisted norm fibre.** At a place `v` of `ℚ`, with local
measures `mG` on `G_ℚ(ℚ_v)` and `mG'` on `G₀(ℚ_v)`, the twisted orbital integral of `φ` at `y`
equals the orbital integral of `f` at `y'` for every Haar measure `mC` on the twisted centralizer
of `y`, its image under the local centralizer correspondence `placeFibreCentralizerEquiv` on the
centralizer of `y'`, and all quotient measures compatible with these. -/
def IsPlaceFibreMatching {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    {y' : PlaceGroupPoints ℚ G₀ v} {g : PlaceGroupPoints ℚ GQ v}
    (hy' : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y' =
      g⁻¹ * divisionRationalLocalPoint D v a * g)
    (mG : Measure (PlaceGroupPoints ℚ GQ v)) (mG' : Measure (PlaceGroupPoints ℚ G₀ v))
    (φ : PlaceGroupPoints ℚ GQ v → ℂ) (f : PlaceGroupPoints ℚ G₀ v → ℂ) : Prop :=
  ∀ (mC : Measure (twistedCentralizer (divisionRationalLocalTwist D v) y))
    [mC.IsHaarMeasure] [mC.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (divisionRationalLocalTwist D v) y)))
      (ν₂ : Measure (LeftQuotient
        (twistedCentralizer (MonoidHom.id (PlaceGroupPoints ℚ G₀ v)) y'))),
      IsCompatible _ mG mC ν₁ →
      IsCompatible _ mG' (Measure.map (placeFibreCentralizerEquiv D ha hreg v hy hy') mC) ν₂ →
      twistedOrbitalIntegral (divisionRationalLocalTwist D v) y ν₁ φ =
        twistedOrbitalIntegral (MonoidHom.id (PlaceGroupPoints ℚ G₀ v)) y' ν₂ f

/-- The twisted centralizer at `v` of a point on the local fibre of a regular unitary `a` is
commutative. -/
theorem localTwistedCentralizer_mul_comm {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    (c e : twistedCentralizer (divisionRationalLocalTwist D v) y) : c * e = e * c := by
  have hc := (mem_twistedCentralizer_divisionRationalLocalTwist_iff D ha hreg v hy c).mp c.2
  have he := (mem_twistedCentralizer_divisionRationalLocalTwist_iff D ha hreg v hy e).mp e.2
  exact Subtype.ext (commute_of_commute_divisionRationalLocalPoint D hreg v c e hc.2 he.2).eq

/-- The centralizer at `v` of a point of `G₀(ℚ_v)` conjugate to the point of a regular unitary
`a` is commutative. -/
theorem localUnitaryCentralizer_mul_comm {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    {y' : PlaceGroupPoints ℚ G₀ v} {g : PlaceGroupPoints ℚ GQ v}
    (hy' : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y' =
      g⁻¹ * divisionRationalLocalPoint D v a * g)
    (c e : twistedCentralizer (MonoidHom.id (PlaceGroupPoints ℚ G₀ v)) y') : c * e = e * c := by
  let P := placeFibreCentralizerEquiv D ha hreg v hy hy'
  have h := localTwistedCentralizer_mul_comm D ha hreg v hy (P.symm c) (P.symm e)
  have h' := congrArg P h
  rwa [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply] at h'

end Local

section Global

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Global matching on a regular twisted norm fibre.** Let `a ∈ Aˣ` be unitary and regular,
`y ∈ G_ℚ(𝔸_ℚ)` with `y θ(y) = 1 ⊗ a` and `y' ∈ G₀(𝔸_ℚ)` with image `g⁻¹ (1 ⊗ a) g` in
`G_ℚ(𝔸_ℚ)`. Let `NE`, `NF` be local Haar measures giving the good levels volume one outside `S`,
and `T ⊇ S` finite such that outside `T`: `y_v`, `y'_v` and `g_v` lie in the good levels and the
coset conditions for the good levels hold at `y_v` and `y'_v`. Suppose `φ` and `f` are restricted
tensor products over `T` of local functions whose local orbital integrals match at every place
of `T` (`IsPlaceFibreMatching`). If the image of the centralizer measure `M` under the adelic
centralizer correspondence is `s M'`, then for compatible quotient measures
`s c_F · TO_y(φ) = c_E · O_{y'}(f)`, with `c_E`, `c_F` the ratios of ambient Haar measure to the
product measures of `NE`, `NF`. -/
theorem divisionUnitaryOrbital_matching
    [(haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant]
    [(haar : Measure (AdelicGroupPoints ℚ G₀)).IsMulRightInvariant]
    {S : Finset (Place ℚ)} (NE : AdelicHaarFactors ℚ GQ (divisionGoodLevels D) S)
    (NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S)
    {a : Aˣ} (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    {y : AdelicGroupPoints ℚ GQ}
    (hy : y * divisionRationalAdelicTwist D y = divisionRationalAdelicPoint D a)
    {y' : AdelicGroupPoints ℚ G₀} {g : AdelicGroupPoints ℚ GQ}
    (hy' : jA y' = g⁻¹ * divisionRationalAdelicPoint D a * g)
    (T : Finset (Place ℚ)) (hST : S ⊆ T)
    (htail : ∀ i ∉ T,
      atPlace ℚ GQ i y ∈ divisionGoodLevels D i ∧
      IsTwistedCosetCondition (divisionRationalLocalTwist D i) (atPlace ℚ GQ i y)
        (divisionGoodLevels D i : Set (PlaceGroupPoints ℚ GQ i)) ∧
      atPlace ℚ G₀ i y' ∈ unitaryGoodLevels D i ∧
      IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i)) (atPlace ℚ G₀ i y')
        (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) ∧
      atPlace ℚ GQ i g ∈ divisionGoodLevels D i)
    (φT : ∀ i, PlaceGroupPoints ℚ GQ i → ℂ) (fT : ∀ i, PlaceGroupPoints ℚ G₀ i → ℂ)
    (hloc : ∀ i ∈ T, IsPlaceFibreMatching D ha hreg i
      (atPlace_mul_divisionRationalLocalTwist D hy i) (affinePointsTarget_atPlace_eq_conj D hy' i)
      (NE.localMeasure i) (NF.localMeasure i) (φT i) (fT i))
    (φ : AdelicGroupPoints ℚ GQ → ℂ) (hφ : IsAdelicFactorization ℚ T φT (divisionGoodLevels D) φ)
    (f : AdelicGroupPoints ℚ G₀ → ℂ) (hf : IsAdelicFactorization ℚ T fT (unitaryGoodLevels D) f)
    (M : Measure (twistedCentralizer (divisionRationalAdelicTwist D) y))
    [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (M' : Measure (twistedCentralizer (MonoidHom.id (AdelicGroupPoints ℚ G₀)) y'))
    [M'.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M'] [M'.IsOpenPosMeasure]
    (s : ℝ≥0) (hM : Measure.map (adelicFibreCentralizerEquiv D ha hreg hy hy') M = s • M')
    (ν : Measure (LeftQuotient (twistedCentralizer (divisionRationalAdelicTwist D) y)))
    (hν : IsCompatible _ haar M ν)
    (ν' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (AdelicGroupPoints ℚ G₀)) y')))
    (hν' : IsCompatible _ haar M' ν') :
    ((s * NF.scalar : ℝ≥0) : ℂ) * twistedOrbitalIntegral (divisionRationalAdelicTwist D) y ν φ =
      (NE.scalar : ℂ) * twistedOrbitalIntegral (MonoidHom.id (AdelicGroupPoints ℚ G₀)) y' ν' f := by
  classical
  let d := T.equivFin.symm
  let ΘW := divisionRationalAdelicTwist D
  let θW := divisionRationalLocalTwist D
  let hW := divisionRationalAdelicTwist_atPlace D
  let idG := MonoidHom.id (AdelicGroupPoints ℚ G₀)
  let θG : ∀ i, PlaceGroupPoints ℚ G₀ i →* PlaceGroupPoints ℚ G₀ i :=
    fun i => MonoidHom.id (PlaceGroupPoints ℚ G₀ i)
  have hG : ∀ x i, atPlace ℚ G₀ i (idG x) = θG i (atPlace ℚ G₀ i x) := fun _ _ => rfl
  let DW := finiteSetDecompositionFin ℚ GQ T d
  let DG := finiteSetDecompositionFin ℚ G₀ T d
  let JW := awayKernelTwist (T := T) ΘW θW hW
  let JG := awayKernelTwist (T := T) idG θG hG
  let yJ := (DW.symm y).2
  let y'J := (DG.symm y').2
  let UW := awayUnitOpenSubgroup (T := T) (divisionGoodLevels D) (NE.away_unit_open T)
  let UG := awayUnitOpenSubgroup (T := T) (unitaryGoodLevels D) (NF.away_unit_open T)
  let hDW := twist_finiteSetDecompositionFin (e := d) ΘW θW hW
  let hDG := twist_finiteSetDecompositionFin (e := d) idG θG hG
  let E := adelicFibreCentralizerEquiv D ha hreg hy hy'
  let e (i : Place ℚ) := placeFibreCentralizerEquiv D ha hreg i
    (atPlace_mul_divisionRationalLocalTwist D hy i) (affinePointsTarget_atPlace_eq_conj D hy' i)
  have hΘc : Continuous ΘW := continuous_divisionRationalAdelicTwist D
  have hJc := continuous_awayKernelTwist (T := T) ΘW θW hW hΘc
  have hJc' := continuous_awayKernelTwist (T := T) idG θG hG continuous_id
  have hθWc : ∀ i, Continuous (θW i) := fun i => continuous_divisionRationalLocalTwist D i
  have hUW : IsCompact (UW : Set (awayKernel ℚ GQ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NE.uniformlyIntegral
      (fun i hi => NE.unit_compact i (fun hs => hi (hST hs)))
  have hUG : IsCompact (UG : Set (awayKernel ℚ G₀ T)) :=
    isCompact_awayUnitSubgroup (T := T) _ NF.uniformlyIntegral
      (fun i hi => NF.unit_compact i (fun hs => hi (hST hs)))
  have hyJ : yJ ∈ UW := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi]
    exact (htail i hi).1
  have hy'J : y'J ∈ UG := fun i hi => by
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ G₀ T d y' hi]
    exact (htail i hi).2.2.1
  have hJW : ∀ k ∈ UW, JW k ∈ UW := fun k hk i hi => by
    change atPlace ℚ GQ i (ΘW k.val) ∈ divisionGoodLevels D i
    rw [hW k.val i]
    exact divisionRationalLocalTwist_mem_divisionGoodLevels D i (hk i hi)
  have hJG : ∀ k ∈ UG, JG k ∈ UG := fun _ hk => hk
  have hcJW : IsTwistedCosetCondition JW yJ (UW : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ ΘW θW hW NE.uniformlyIntegral yJ
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ GQ T d y hi]
    exact (htail i hi).2.1
  have hcJG : IsTwistedCosetCondition JG y'J (UG : Set _) := by
    apply isTwistedCosetCondition_awayUnit _ idG θG hG NF.uniformlyIntegral y'J
    intro i hi
    rw [atPlace_finiteSetDecompositionFin_symm_snd_of_not_mem ℚ G₀ T d y' hi]
    exact (htail i hi).2.2.2.1
  have hCWL (k : Fin T.card) := (isClosed_twistedCentralizer (θW (d k)) (hθWc (d k))
    (atPlace ℚ GQ (d k) y)).locallyCompactSpace
  have hCGL (k : Fin T.card) := (isClosed_twistedCentralizer (θG (d k)) continuous_id
    (atPlace ℚ G₀ (d k) y')).locallyCompactSpace
  have := (isClosed_twistedCentralizer JW hJc yJ).locallyCompactSpace
  have := (isClosed_twistedCentralizer JG hJc' y'J).locallyCompactSpace
  let mW (k : Fin T.card) : Measure (twistedCentralizer (θW (d k)) (atPlace ℚ GQ (d k) y)) :=
    Measure.haar
  let mG (k : Fin T.card) := Measure.map (e (d k)) (mW k)
  let mJW : Measure (twistedCentralizer JW yJ) := Measure.haar
  let mJG : Measure (twistedCentralizer JG y'J) := Measure.haar
  have mWHaar : ∀ k, (mW k).IsHaarMeasure := fun k => inferInstanceAs (Measure.haar : Measure
    (twistedCentralizer (θW (d k)) (atPlace ℚ GQ (d k) y))).IsHaarMeasure
  have mGHaar : ∀ k, (mG k).IsHaarMeasure := fun k => by
    have := mWHaar k
    exact (e (d k)).isHaarMeasure_map (mW k)
  have mWRight : ∀ k, (mW k).IsMulRightInvariant := fun k => by
    have := mWHaar k
    exact isMulRightInvariant_of_forall_mul_comm (mW k)
      (localTwistedCentralizer_mul_comm D ha hreg (d k)
        (atPlace_mul_divisionRationalLocalTwist D hy (d k)))
  have mGRight : ∀ k, (mG k).IsMulRightInvariant := fun k => by
    have := mGHaar k
    exact isMulRightInvariant_of_forall_mul_comm (mG k)
      (localUnitaryCentralizer_mul_comm D ha hreg (d k)
        (atPlace_mul_divisionRationalLocalTwist D hy (d k))
        (affinePointsTarget_atPlace_eq_conj D hy' (d k)))
  have : mJW.IsHaarMeasure :=
    inferInstanceAs (Measure.haar : Measure (twistedCentralizer JW yJ)).IsHaarMeasure
  have : mJG.IsHaarMeasure :=
    inferInstanceAs (Measure.haar : Measure (twistedCentralizer JG y'J)).IsHaarMeasure
  have hcommW : ∀ c c' : twistedCentralizer ΘW y, c * c' = c' * c :=
    centralizerAtPlace_mul_comm ΘW θW hW fun i =>
      localTwistedCentralizer_mul_comm D ha hreg i (atPlace_mul_divisionRationalLocalTwist D hy i)
  have hcommG : ∀ c c' : twistedCentralizer idG y', c * c' = c' * c :=
    centralizerAtPlace_mul_comm idG θG hG fun i =>
      localUnitaryCentralizer_mul_comm D ha hreg i (atPlace_mul_divisionRationalLocalTwist D hy i)
        (affinePointsTarget_atPlace_eq_conj D hy' i)
  have : mJW.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJW
    (awayCentralizer_mul_comm d ΘW θW hW y hcommW)
  have : mJG.IsMulRightInvariant := isMulRightInvariant_of_forall_mul_comm mJG
    (awayCentralizer_mul_comm d idG θG hG y' hcommG)
  have : (NE.tailMeasure hST).IsMulRightInvariant := NE.tail_rightInvariant hST
  have : (NF.tailMeasure hST).IsMulRightInvariant := NF.tail_rightInvariant hST
  -- Compare the two centralizer measures on a product of compact neighbourhoods and tail units.
  have hex (k : Fin T.card) : ∃ B : Set (twistedCentralizer (θW (d k))
      (atPlace ℚ GQ (d k) y)), IsCompact B ∧ B ∈ 𝓝 1 := exists_compact_mem_nhds _
  choose B hBc hBn using hex
  let B' (k : Fin T.card) := e (d k) '' B k
  have hB : ∀ k, MeasurableSet (B k) := fun k => (hBc k).isClosed.measurableSet
  have hB' : ∀ k, MeasurableSet (B' k) := fun k =>
    ((hBc k).image (e (d k)).continuous).isClosed.measurableSet
  have hBB' : ∀ k, mW k (B k) = mG k (B' k) := by
    intro k
    have hm : Measurable (e (d k)) := (e (d k)).continuous.measurable
    change _ = Measure.map (e (d k)) (mW k) (B' k)
    rw [Measure.map_apply hm (hB' k)]
    change mW k (B k) = mW k ((e (d k)) ⁻¹' ((e (d k)) '' B k))
    rw [Set.preimage_image_eq _ (e (d k)).injective]
  let boxW := splitCentralizerBox DW (fun k => θW (d k)) JW ΘW hDW y B
    (Subtype.val ⁻¹' (UW : Set _))
  let boxG := splitCentralizerBox DG (fun k => θG (d k)) JG idG hDG y' B'
    (Subtype.val ⁻¹' (UG : Set _))
  have hpre : E ⁻¹' boxG = boxW := by
    ext c
    have hg := mem_splitCentralizerBox_iff_atPlace d idG θG hG y' B' (unitaryGoodLevels D) (E c)
    have hw := mem_splitCentralizerBox_iff_atPlace d ΘW θW hW y B (divisionGoodLevels D) c
    change E c ∈ boxG ↔ _ at hg
    change c ∈ boxW ↔ _ at hw
    refine hg.trans (Iff.trans ?_ hw.symm)
    refine and_congr (forall_congr' fun k => ?_)
      (forall_congr' fun i => imp_congr_right fun hi => ?_)
    · have hEk : centralizerAtPlace idG θG hG (d k) (E c) =
          e (d k) (centralizerAtPlace ΘW θW hW (d k) c) :=
        Subtype.ext (atPlace_adelicFibreCentralizerEquiv D ha hreg hy hy' c (d k))
      rw [hEk]
      change e (d k) (centralizerAtPlace ΘW θW hW (d k) c) ∈ (e (d k)) '' B k ↔ _
      rw [(e (d k)).injective.mem_set_image]
    · change atPlace ℚ G₀ i (E c : AdelicGroupPoints ℚ G₀) ∈ unitaryGoodLevels D i ↔ _
      rw [atPlace_adelicFibreCentralizerEquiv D ha hreg hy hy' c i]
      exact placeFibreCentralizerEquiv_mem_unitaryGoodLevels_iff D ha hreg i _ _
        (htail i hi).2.2.2.2 _
  have hbox : M boxW = (s : ℝ≥0∞) * M' boxG := by
    have hmeas : MeasurableSet boxG :=
      measurableSet_splitCentralizerBox_of_openSubgroup d idG θG hG y' B' hB' UG
    have hEm : Measurable E := E.continuous.measurable
    rw [← hpre, ← Measure.map_apply hEm hmeas, hM, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  have hφT := splitProductFunction_eq_of_factorization d (Finset.Subset.refl T) hφ
    (f' := φT) (fun _ _ => rfl) (fun _ hi hi' => (hi' hi).elim)
  have hfT := splitProductFunction_eq_of_factorization d (Finset.Subset.refl T) hf
    (f' := fT) (fun _ _ => rfl) (fun _ hi hi' => (hi' hi).elim)
  rw [← hφT, ← hfT]
  exact splitOrbital_matching DW (fun k => θW (d k)) (fun k => hθWc (d k))
    JW hJc ΘW hDW y DG (fun k => θG (d k)) (fun _ => continuous_id) JG hJc' idG hDG y'
    (fun k => NE.localMeasure (d k)) (fun k => NF.localMeasure (d k)) mW mG
    (hμ := fun k => NE.local_isHaar (d k)) (hμ' := fun k => NF.local_isHaar (d k))
    (hrμ := fun k => NE.local_rightInvariant (d k))
    (hrμ' := fun k => NF.local_rightInvariant (d k))
    (hmC := mWHaar) (hrmC := mWRight) (hmC' := mGHaar) (hrmC' := mGRight)
    (fun k => φT (d k)) (fun k => fT (d k))
    (fun k ν₁ ν₂ h₁ h₂ => by
      have := mWHaar k
      have := mWRight k
      exact hloc (d k) (d k).2 (mW k) ν₁ ν₂ h₁ h₂)
    B hB B' hB' hBB' (fun k => by
      have := mWHaar k
      exact (Measure.measure_pos_of_mem_nhds (mW k) (hBn k)).ne')
    (fun k => by
      have := mWHaar k
      exact (hBc k).measure_lt_top.ne)
    (NE.tailMeasure hST) UW hUW hJW hyJ mJW hcJW (NF.tailMeasure hST) UG hUG hJG hy'J mJG hcJG
    ((NE.tailMeasure_unit hST).trans (NF.tailMeasure_unit hST).symm)
    NE.scalar NF.scalar s Measure.haar (NE.ambient_eq_smul hST d) Measure.haar
    (NF.ambient_eq_smul hST d) M M' hbox ν hν ν' hν'

end Global

end Langlands.Shimura.HarrisClozel
