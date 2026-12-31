import Langlands.Stabilization.Local.WeightedPadic.IntertwiningPicture
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.Representation.Plancherel.OppositeIntertwiningDualAdjunction
import Langlands.Representation.Smooth.Transfer.GroupEquivalence

/-! # Comparison of the weak integrals and their quotient measures -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel Aubert.General QuotientIntegration HarmonicAnalysis.SmoothWeakIntegral
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition
open Plancherel.DynamicCommonLeviCompact Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v u r

private theorem quotient_scalar {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (U V U' V' : Subgroup G) (hu : U = U') (hv : V = V') (hV : IsClosed (V : Set G))
    (dg : Measure V) (m : OrbitMeasure dg (U.subgroupOf V))
    (ν : Measure (LeftQuotient (U'.subgroupOf V'))) (hν : ν ≠ 0) (hreg : ν.Regular)
    (htr : ∀ t : V', MeasurePreserving (rightTranslate (U'.subgroupOf V') t) ν ν) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : LeftQuotient (U.subgroupOf V) → ℂ)
      (g : LeftQuotient (U'.subgroupOf V') → ℂ),
      (∀ (x : V) (y : V'), x.val = y.val → f (leftQuotientMap _ x) = g (leftQuotientMap _ y)) →
      MeasureTheory.Integrable g ν → MeasureTheory.Integrable f m.ν ∧
        (∫ x, f x ∂m.ν) = c * (∫ x, g x ∂ν) := by
  subst U' V'
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : LocallyCompactSpace (U.subgroupOf V) := m.closed.locallyCompactSpace
  let : SecondCountableTopology V := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (U.subgroupOf V) := IsEmbedding.subtypeVal.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace (U.subgroupOf V) := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : m.dh.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have := m.compat.regular
  obtain ⟨c,hc,he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient _ m.closed m.dh
    m.ν ν m.compat.nonzero hν m.compat.right_invariant htr
  refine ⟨c,by exact_mod_cast hc.ne',?_⟩
  intro f g hfg hg
  have h : f = g := by
    funext x
    induction x using Quotient.inductionOn with
    | _ u => exact hfg u u rfl
  rw [h,he,integral_smul_measure,ENNReal.toReal_ofReal hc.le,Complex.real_smul]
  exact ⟨hg.smul_measure ENNReal.ofReal_ne_top,rfl⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M) (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
  {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
  (s : Realizes χ χ L.L.incl L.L.levi L.L.radical)
  (t : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical)
  (E₀ : rationalPoints M.G ≃ₜ* levi χ) (hE₀ : ∀ m, (E₀ m).val = L.L.chart.i m)
  (φ : ComplexTwist Λ → unramifiedCharacters (normCharacters χ))
  (hφ : ∀ z m, ((parameterTransport χ (φ z)).val (E₀ m) : ℂ) =
    twistValues z (e ((twistedHeight M.α).height m)))
  (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
  {N : OpenSubgroup (rationalPoints X.G)} (flat : FlatLevel L N)
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (i : H →ₗ[ℂ] sections L e τ 0) (hi : FixedBlock L e τ N i)

local notation "G₀" => rationalPoints X.G
local notation "A" => inducing τ E₀
local notation "B" z => Plancherel.ActualCommonLeviTensor.twistObject χ (φ z) A
local notation "inp" => input L e τ s rfl E₀ hE₀ φ hφ flat i hi
local notation "d" => commonDecomposition χ χ rfl

attribute [local instance high] commonLeviRadicalMeasurableSpace commonLeviIntersectionMeasurableSpace
  commonLeviRadicalBorelSpace commonLeviIntersectionBorelSpace

include t in
theorem measure_transfer (m : RadicalMeasure L Q) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (z : ComplexTwist Λ) (v : H) (k : G₀) (w : τ.π),
      HasIntegral (B z).representation (pairQuotientMeasure K hK χ ψ)
        (StandardIntertwining.integrand d (radical_isClosed χ) (radical ψ) (B z) k (inp z v)) w →
      HasIntegral τ.π.representation m.ν
        (fun x => twistValues z (qHeight L e Q k x) • qSection L e τ Q (i v) k x) (c • w) := by
  have hm := pairQuotientMeasure_isCompatible K hK χ ψ
  obtain ⟨c,hc,hc'⟩ := quotient_scalar _ _ _ _ (radical_eq s) (radical_eq t) Q.L.chart.closed
    Q.L.chart.du m (pairQuotientMeasure K hK χ ψ) hm.nonzero hm.regular hm.right_invariant
  refine ⟨c,hc,?_⟩
  intro z v k w hw ℓ
  let l : SmoothDual (A).representation := ⟨ℓ.val,
    (isSmoothVector_dual_comp_continuousMulEquiv_iff τ.π.representation E₀.symm ℓ.val).mpr ℓ.property⟩
  let l' := OppositeIntertwiningDualAdjunction.twistDualFunctional («A» := A)
    (parameterTransport χ (φ z)).val.toMonoidHom (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ (φ z))) l
  let g := fun q => l'.val
    (StandardIntertwining.integrand d (radical_isClosed χ) (radical ψ) (B z) k (inp z v) q)
  let f := fun q => ℓ.val (twistValues z (qHeight L e Q k q) • qSection L e τ Q (i v) k q)
  have hfg (x : Q.L.chart.U) (y : radical ψ) (h : x.val = y.val) :
      f (leftQuotientMap _ x) = g (leftQuotientMap _ y) := by
    change ℓ.val (shifted L e τ z (i v).val (x.val * k)) = ℓ.val (shifted L e τ z (i v).val (y.val * k))
    rw [h]
  obtain ⟨ha,hb⟩ := hc' f g hfg (hw l').1
  refine ⟨ha,hb.trans ?_⟩
  rw [map_smul,smul_eq_mul]
  exact congrArg (c * ·) (hw l').2

end Langlands.Stabilization.Local.WeightedPadic.StandardChart
