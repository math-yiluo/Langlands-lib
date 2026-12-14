import Langlands.BaseChange.Unitary.SimilitudeRealOrbitalComparison
import Langlands.BaseChange.Unitary.SimilitudeRealCyclicChartProof
import Langlands.BaseChange.Unitary.CyclicProductCentralMatchingProof
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.TraceFormula.PositivePowerMeasure
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.BaseChange.Unitary.SimilitudeSectorConvolution
import Langlands.Global.AdelicGroupPolish

/-! # Real orbital integrals in cyclic similitude charts -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3500
set_option quotPrecheck false

open MeasureTheory Topology Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Transfer

variable {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

local notation "ι" => MonoidHom.id X

omit [IsTopologicalGroup Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] in
private theorem conjugate_measures (σ : Y →* Y) (μ : Measure X) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (x b u : X) (y : Y) (hb : u⁻¹ * x * u = b)
    (e : twistedCentralizer ι x ≃ₜ* twistedCentralizer σ y)
    (p : twistedCentralizer σ y ≃ₜ* twistedCentralizer ι b)
    (hp : ∀ z, (p (e z)).val = u⁻¹ * z.val * u)
    (μX : Measure (twistedCentralizer ι x)) [μX.IsHaarMeasure] [μX.IsMulRightInvariant]
    (μY : Measure (twistedCentralizer σ y)) (he : Measure.map e μX = μY)
    (ν : Measure (LeftQuotient (twistedCentralizer ι x))) (hν : IsCompatible _ μ μX ν) :
    ∃ (μZ : Measure (twistedCentralizer ι b)) (_ : μZ.IsHaarMeasure)
      (hRight : μZ.IsMulRightInvariant) (νZ : Measure (LeftQuotient (twistedCentralizer ι b))),
      letI := hRight
      IsCompatible _ μ μZ νZ ∧ MeasurePreserving p μY μZ ∧
      ∀ f : X → ℂ, twistedOrbitalIntegral ι b νZ f = twistedOrbitalIntegral ι x ν f := by
  change twistedConj ι u x = b at hb
  subst b
  let E := Langlands.TraceFormula.twistedCentralizerConj ι u x
  refine ⟨Measure.map E μX, E.isHaarMeasure_map μX, inferInstance,
    Measure.map (twistedQuotientConj ι u x) ν,
    isCompatible_twistedQuotientConj ι u x μX μ ν hν, ⟨p.continuous.measurable, ?_⟩,
    twistedOrbitalIntegral_twistedQuotientConj ι u x ν⟩
  rw [← he, Measure.map_map (show Measurable p from p.continuous.measurable)
    (show Measurable e from e.continuous.measurable)]
  exact congrArg (fun r => Measure.map r μX) (funext fun z => Subtype.ext (hp z))

private theorem central_prod {G : Type} [Group G] {s : G} (h : ∀ x, Commute s x)
    {l : ℕ} (f : Fin l → G) :
    (List.ofFn (fun i => s * f i)).prod = s ^ l * (List.ofFn f).prod := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ih (fun i => f i.succ), pow_succ', mul_assoc, ← mul_assoc (f 0),
      ((h (f 0)).pow_left l).symm.eq]
    simp only [mul_assoc]

set_option maxHeartbeats 900000 in
private theorem chart_transfer {l : ℕ} (hl : 0 < l)
    {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [SecondCountableTopology K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [CommGroup R] [TopologicalSpace R] (a : X ≃ₜ* (R × K))
    (ρ : Measure K) [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ]
    (σ : Y →* Y) (hσ : Continuous σ) (κ : Y ≃ₜ* (Fin l → X))
    (hrot : ∀ y i, κ (σ y) i = κ y (finRotate l i))
    (μ : Measure X) (η : Measure Y) (m : SimilitudeLocalOrbitalMeasures ι μ)
    (m' : SimilitudeLocalOrbitalMeasures σ η) (f : C_c(X, ℂ)) (φ : C_c(Y, ℂ))
    (hmatch : ∀ q : C_c(X, ℂ), (∀ x y, q (y⁻¹ * x * y) = q x) →
      (∫ x, f x * q x ∂μ) = ∫ y, φ y * q (List.ofFn (κ y)).prod ∂η)
    (x : X) (y c : Y) (e : twistedCentralizer ι x ≃ₜ* twistedCentralizer σ y)
    (hx : (κ c ⟨0, hl⟩)⁻¹ * x * κ c ⟨0, hl⟩ = (List.ofFn (κ y)).prod)
    (hz : ∀ z, κ (e z).val ⟨0, hl⟩ = (κ c ⟨0, hl⟩)⁻¹ * z.val * κ c ⟨0, hl⟩)
    (he : Measure.map e (m.centralizer x) = m'.centralizer y)
    {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (ξ : Measure A) [IsFiniteMeasureOnCompacts ξ] (s : A →* X) (t : A →* Y)
    (hr : IsClosedEmbedding (fun b : A => b ^ l))
    (hd : Measure.map (fun b : A => b ^ l) ξ = (l : ℝ≥0)⁻¹ • ξ)
    (hs : IsClosedEmbedding s) (hcen : ∀ b x, Commute (s b) x) (ht : Continuous t)
    (hts : ∀ b i, κ (t b) i = s b) :
    m'.value (fun z => ∫ b, φ (t b * z) ∂ξ) y =
      m.value (fun z => ∫ b, f (s b * z) ∂ξ) x / l := by
  cases l with
  | zero => exact (Nat.not_lt_zero _ hl).elim
  | succ n =>
    let j : K →* X := a.symm.toMonoidHom.comp (MonoidHom.inr R K)
    have hj : Continuous j := a.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have horb (w z : X) : ∃ k, z⁻¹ * w * z = (j k)⁻¹ * w * j k := by
      refine ⟨(a z).2, a.injective ?_⟩
      have hj' (k : K) : a (j k) = (1, k) := a.apply_symm_apply _
      simp only [map_mul, map_inv, hj']
      apply Prod.ext
      · simp [mul_comm, mul_assoc]
      · rfl
    have hshift (z : Y) (i : Fin n) : κ (σ z) i.castSucc = κ z i.succ := by
      rw [hrot, show finRotate (n + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    have hwrap (z : Y) : κ (σ z) (Fin.last n) = ι (κ z 0) := by
      rw [hrot, finRotate_last]; rfl
    let p := cyclicProductCentralizerEquiv κ σ ι hshift hwrap y
    let := m.haar
    let := m.rightInvariant
    let := m'.haar
    let := m'.rightInvariant
    let := m.centralizerHaar x
    let := m.centralizerRightInvariant x
    let := m'.centralizerHaar y
    let := m'.centralizerRightInvariant y
    obtain ⟨μZ, hHaar, hHaar', νZ, hZ, hp, ho⟩ := conjugate_measures σ μ x _ _ y hx e p hz
      (m.centralizer x) (m'.centralizer y) he (m.quotient x) (m.compatible x)
    have hprod (b : A) (z : Y) : (List.ofFn (κ (t b * z))).prod =
        s (b ^ (n + 1)) * (List.ofFn (κ z)).prod := by
      rw [map_mul, map_pow, show κ (t b) * κ z = fun i => s b * κ z i from
        funext fun i => congrArg (· * κ z i) (hts b i)]
      exact central_prod (hcen b) _
    have result := cyclicProductCentralMatching μ η ρ j hj horb κ σ hshift hwrap hσ f φ hmatch
      y (m'.centralizer y) μZ (m'.quotient y) νZ (m'.compatible y) hZ hp ξ _ _ s t hr hd hs
      hcen ht hprod
    rw [ho, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm, ← div_eq_mul_inv] at result
    exact result

end Transfer

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.NumberField
open _root_.Algebra
open Langlands.Global.PositiveRealTorus Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

section Positive
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "E" => splitTorus.gmIso (Spec (CommRingCat.of k))

private theorem closed_real_diagonal (i : (T).toGrp ⟶ G) (d : SimilitudeTraceNormalization k G i) :
    IsClosedEmbedding (fun b => infinite k G (positivePointMap k G T i b)) := by
  let := d.finiteIndex
  let L := positiveAmbientLogEquiv k G T i d.injective PUnit E
  let f := L.symm ∘ characterLogHom k G ∘ ofInfinite k G
  have hf : Continuous f := L.symm.continuous.comp
    ((characterLogHom k G).continuous.comp (ofInfinite k G).continuous)
  apply Function.LeftInverse.isClosedEmbedding (f := f) _ hf
    ((infinite k G).continuous.comp (positivePointMap k G T i).continuous)
  intro b
  have h := RepresentationGrowth.finite_positivePointMap k T i isSplitTorus_gm b
  change L.symm (characterLogHom k G (ofInfinite k G
    (infinite k G (positivePointMap k G T i b)))) = b
  rw [ofInfinite_eq_pair, ← h, pair_projections,
    characterLogHom_positivePointMap k G T i d.injective PUnit E]
  exact L.symm_apply_apply _

private theorem finite_real_diagonal
    (c : ∃ u : ℝ≥0, 0 < u ∧ positiveHaarMeasure k T PUnit E = u • similitudeDiagonalHaar k) :
    IsFiniteMeasureOnCompacts (similitudeDiagonalHaar k) := by
  obtain ⟨u, hu, he⟩ := c
  let := positiveHaarMeasure_isHaarMeasure k T PUnit E
  rw [show similitudeDiagonalHaar k = u⁻¹ • positiveHaarMeasure k T PUnit E from by
    rw [he, inv_smul_smul₀ hu.ne']]
  infer_instance

end Positive
section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "X" => InfiniteAdelicGroupPoints k G
local notation "Y" => InfiniteAdelicGroupPoints k H
local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "j" => GroupScheme.affinePointsTarget G (AffineWeil.unit k L G) A
local notation "θ" => GroupScheme.affinePointsTarget H (unitGaloisAut k L G D.generator).asIso.hom A
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "T" => Gm (Spec (CommRingCat.of k))

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

local notation "E" => splitTorus.gmIso (Spec (CommRingCat.of k))

set_option maxHeartbeats 2600000 in
/-- The diagonal power accounts for the degree in real orbital matching. -/
theorem similitudeRealOrbitalComparison : SimilitudeRealOrbitalComparison D := by
  intro d d' S U W f φ a hd hmatch m m' x y c e hx hz he
  let := positiveIsTopologicalGroup k T PUnit E
  let := positiveLocallyCompactSpace k T PUnit E
  let := positiveSecondCountableTopology k T PUnit E
  let : IsFiniteMeasureOnCompacts (similitudeDiagonalHaar k) := by
    obtain ⟨u, hu, heq, _⟩ := hd.1
    exact finite_real_diagonal ⟨u, hu, heq⟩
  let := a.base.measureCompactHaar
  let := a.base.measureCompactProbability
  let s := (infinite k G).comp (positivePointMap k G T iG)
  let t := (infinite k H).comp (positivePointMap k H T iH)
  have hσ : Continuous θ := (H).continuous_affinePointsTarget A
    (unitGaloisAut k L G D.generator).asIso.hom
  obtain ⟨κ, hrot, hj, hprod, hnorm⟩ := similitudeRealCyclicChart D a
  refine chart_transfer D.cyclic.pos a.base.coordinates a.base.measureCompact θ hσ κ hrot
    U.infiniteMeasure W.infiniteMeasure m m' f.arch φ.arch ?_ x y c e ?_ ?_ he
    (similitudeDiagonalHaar k) s.toMonoidHom t.toMonoidHom ?_ hd.2.1
    (closed_real_diagonal iG d) ?_ t.continuous ?_
  · intro q hq
    simp_rw [hprod]
    exact hmatch q hq
  · have h := congrArg (fun z : Y => κ z ⟨0, D.cyclic.pos⟩) hx
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hj, hnorm] at h
    exact h.trans (hprod y).symm
  · intro z
    rw [← hz]
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hj]
  · exact (powHomeomorph (positiveLogCoordinateEquiv k T PUnit E) D.cyclic.pos.ne').isClosedEmbedding
  · intro b w
    have h := (positivePointMap_commute k G T iG d.central b (ofInfinite k G w)).map (infinite k G)
    rw [infinite_ofInfinite] at h
    exact h
  · intro b i
    have htt : t b = j (s b) := by
      change infinite k H (positivePointMap k H T iH b) =
        j (infinite k G (positivePointMap k G T iG b))
      simp only [positivePointMap_apply, infinite_map', affinePointsTarget_apply,
        restrictedScalarTorus, Grp.comp_hom_hom, Category.assoc]
    change κ (t b) i = s b
    rw [htt, hj]

end Global

end Langlands.BaseChange.Unitary
