import Langlands.Covering.KazhdanPatterson.KPFiniteInvariantFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCutoff
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Analysis.SphericalIntegratedAction
import Langlands.Group.GL.LeviCentralQuotientMeasure

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis
open private compactlySupportedStar compactlySupportedStar_apply inner_compactlySupportedStar
  from Langlands.Analysis.SphericalIntegratedAction

private theorem integrated_products {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (m : Measure G) [m.IsHaarMeasure] [m.IsInvInvariant]
    (π : G →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => π g x) {n : ℕ} (f : C_c(G, ℂ))
    (u v : Fin n → C_c(G, ℂ))
    (hf : ∀ g, f g = ∑ i, ∫ a, u i a * star (v i (g⁻¹ * a)) ∂m) :
    let T := compactlySupportedIntegratedAction m π hn hc
    T f = ∑ i, T (u i) * (T (v i)).adjoint := by
  intro T
  let d (i : Fin n) := compactlySupportedMulConvolution m (u i) (compactlySupportedStar (v i))
  have hd (g : G) : f g = ∑ i, d i g := by
    simp only [d, compactlySupportedMulConvolution_apply, compactlySupportedStar_apply,
      mul_inv_rev, inv_inv, hf]
  have he (i : Fin n) : T (d i) = T (u i) * (T (v i)).adjoint := by
    unfold d T
    rw [compactlySupportedIntegratedAction_convolution]
    congr 1
    ext1 x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inner_compactlySupportedStar m π hn hc (v i) y x).symm
  apply ContinuousLinearMap.ext
  intro x
  simp only [← he, _root_.sum_apply, T, compactlySupportedIntegratedAction_apply, hd,
    Finset.sum_smul]
  exact integral_finsetSum _ fun i _ => isometricActionIntegrand_integrable m π hn
    (fun y => (hc y).aestronglyMeasurable) (d i)
    ((d i).continuous.integrable_of_hasCompactSupport (d i).hasCompactSupport) x

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.RestrictionSplitCentre
open private adelic_smul from Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryCutoff
variable {F : Type} [Field F] [NumberField F]
private theorem canonical_products {L : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom] (hL : IsConnectedReductive L)
    {n : ℕ} (f : C_c(AdelicGroupPoints F L, ℂ))
    (u v : Fin n → C_c(AdelicGroupPoints F L, ℂ))
    (hf : ∀ g, f g = ∑ i, ∫ a, u i a * star (v i (g⁻¹ * a)) ∂Measure.haar) :
    let T := fun d : C_c(AdelicGroupPoints F L, ℂ) => canonicalL2IntegratedAction hL d
      (d.continuous.integrable_of_hasCompactSupport d.hasCompactSupport)
    T f = ∑ i, T (u i) * (T (v i)).adjoint := by
  have := adelicHaarUnimodularity.2 F L hL
  have := Langlands.isInvInvariant_of_isMulRightInvariant (Measure.haar : Measure (AdelicGroupPoints F L))
  exact integrated_products Measure.haar (canonicalL2BoundedRightAction hL)
    (norm_canonicalL2RightAction hL) (continuous_canonicalL2RightAction_orbit hL) f u v hf

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (1+1))

private theorem place_finite (w : FinitePlace F) (k : FiniteLocalGL F 2 w) :
    ∃ b : FiniteAdelicGroupPoints F G, ofFinite F G b = kpLinearPlaceMap F 1 w k := by
  refine ⟨(finiteHomeomorph F 2).symm (FiniteAdelicGL.localInclusion F 2 w k), ?_⟩
  apply (adelicHomeomorph F 2).injective
  rw [kpLinearPlaceMap_adelic, adelicHomeomorph_ofFinite, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- Factor a scalar multiple of an ordinary test action with all first factors
fixed on the left at every outside place. -/
theorem ordinaryAction_smoothFactors {V : Finset (FinitePlace F)} {f : C_c(H, ℂ)}
    (hf : IsAdelicTestFunction F G f) (hV : LeftFixedOutside V f) (a : ℂ) :
    ∃ (n : ℕ) (u v : Fin n → C_c(H, ℂ)),
      (∀ i, IsAdelicTestFunction F G (u i) ∧ LeftFixedOutside V (u i) ∧ IsAdelicTestFunction F G (v i)) ∧
      a • ordinaryAction f = ∑ i, ordinaryAction (u i) * (ordinaryAction (v i)).adjoint := by
  obtain ⟨n,u,v,ht,hfix,he⟩ := kpFiniteInvariantFactorization F G hGL _ (adelic_smul a hf)
  refine ⟨n,u,v,fun i => ⟨(ht i).1,?_,(ht i).2⟩,?_⟩
  · intro w k x
    obtain ⟨b,hb⟩ := place_finite w.val k.val
    rw [← hb]
    refine hfix b ?_ i x
    intro y
    rw [hb]
    exact congrArg (a * ·) (hV w k y)
  rw [← ordinaryAction_smul]
  exact canonical_products hGL (a • f) u v he

end Langlands.KazhdanPatterson.RankTwoMoments
