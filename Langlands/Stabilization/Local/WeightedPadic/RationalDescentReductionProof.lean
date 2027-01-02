import Langlands.Stabilization.Local.WeightedPadic.RationalDescentReduction
import Langlands.Stabilization.Local.WeightedPadic.SimultaneousFacesProof
import Langlands.Stabilization.Local.WeightedPadic.ShiftedStageWeightProof
import Langlands.Stabilization.Local.WeightedPadic.InducedTempered
import Langlands.Stabilization.Local.WeightedPadic.CofinalWeightedCharacterProof
import Langlands.Stabilization.Local.WeightedPadic.VirtualWeightedFromBlocksProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedProof

/-! # Rational descent from the single-Levi inputs -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology ContDiff

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily HarmonicAnalysis
open TraceFormula.Ordinary.WeightedCharacter WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w r

open Hecke.TestFunction Aubert.General.RepresentedParabolic
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open private DescentGeometry.faces_exist DescentGeometry.face_continuous
  DescentGeometry.face_zero DescentGeometry.weighted_map DescentGeometry.zero_trace
  DescentGeometry.trace_origin DescentGeometry.zero_germ DescentGeometry.zero_weight from
  Langlands.Stabilization.Local.WeightedPadic.DescentFromBlocksProof

namespace DescentGeometry
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L e R b}
variable [CharZero F] (G : DescentGeometry C Q d)

private theorem from_weights (hb : BlockRegularityStatement.{u,v,r}) (hb' : BlockRegularityStatement.{u,w,r})
    (hvan : CentralVanishingStatement.{u,w,r}) (hΛ : FullLattice Λ) (hΓ : FullLattice Γ)
    (hX : UnitaryCharacter X) (ha : AdmissibleCharacter N) {τ : TemperedOmega.{u} N}
    {π : RealTorus Γ → TemperedOmega.{u} M} (hπ : ∀ ν, Nonempty (InnerModel Q d τ ν (π ν)))
    {J : RationalFamily.{u} X M Λ} (hJ : C.IsWeightedFamily J)
    {f : SchwartzBruhat (rationalPoints X.G)} (H : G.FaceData.{u} f) :
    (∃ S : Set (RealTorus Γ), Dense S ∧ ∀ ν ∈ S,
      ∃ c : Finset B → StrongDual ℝ G.a → ℂ, IsFamilyGerm R G.a c ∧
        HasWeight R b (inducedFamily R b G.a c) (J (π ν) 0 f) ∧
        ∀ Z, G.factor Z ≠ 0 → faceWeight R G.a c (G.piece Z).S = H.value τ Z ν) ∧
    ∀ ν, J (π ν) 0 f = ∑ Z, G.factor Z * H.value τ Z ν := by
  have hA := (hvan G.P hX).2.1 ha
  have hw : RationalWeightedCharacterStatement.{u,w,0,r} := rationalWeightedCharacter_of_blockRegularity hb'
  have hw' : RationalWeightedCharacterStatement.{u,v,0,r} := rationalWeightedCharacter_of_blockRegularity hb
  let g := fun ν => ∑ Z, G.factor Z * H.value τ Z ν
  have hg : Continuous g := continuous_finsetSum _ fun Z _ =>
    continuous_const.mul (DescentGeometry.face_continuous G hvan hw hΓ ha H τ Z)
  obtain ⟨J₀,hJ₀⟩ := simultaneousFaces hb' hvan G hΓ hX ha f
  let K₀ : OpenSubgroup (rationalPoints X.G) := ⟨G.A.baseChart.L.chart.K, G.A.A.openCompact⟩
  obtain ⟨K,hk,-,hf⟩ := commonCompactOpenBiInvariance _ {f} (J₀ ⊓ K₀)
  have hk' : K ≤ K₀ := hk.trans inf_le_right
  obtain ⟨S,-,hd,hS⟩ := hJ₀ K (hk.trans inf_le_left) H τ
  have hweight (ν) (A : G.A.Compression τ ν f) (hν : ν ∈ A.S)
      (h : ∀ Z, faceWeight R G.a A.raw (G.piece Z).S = H.value τ Z ν) :
      HasWeight R b (inducedFamily R b G.a A.raw) (g ν) := by
    have hc := A.raw_germ hν
    have hW := (leviWeights R G.a G.A.A.roots G.A.A.flat A.raw hc).2.2.2.2 b C.A.flat
      G.le G.ξ G.relative G.generic
    have he : _ = g ν := G.determinant_sum (k := fun Z => H.value τ Z ν) hc hW (fun Z _ => h Z)
    rw [← he]
    exact hW
  have hall (ν) : J (π ν) 0 f = g ν := by
    obtain ⟨m⟩ := hπ ν
    have hj := ((hw' C hΛ hA).2.2 _ hJ |>.1 (π ν) f).2
    apply shiftedStageWeight hb hb' G m hΛ hΓ hA J hJ f hj K hk' (hf f (Finset.mem_singleton_self f)) g hg S hd
    intro t ht
    obtain ⟨A,hl,ha',he⟩ := hS t ht
    exact ⟨A,hl,ha',hweight t A ha' he⟩
  refine ⟨⟨S,hd,fun ν hν => ?_⟩,hall⟩
  obtain ⟨A,_,ha',he⟩ := hS ν hν
  refine ⟨A.raw,A.raw_germ ha',?_,fun Z _ => he Z⟩
  rw [hall]
  exact hweight ν A ha' he

end DescentGeometry

open DescentGeometry in
/-- The single-Levi statements imply rational descent for arbitrary trace representatives. -/
theorem rationalDescentReduction : RationalDescentReductionStatement.{u,v,w,r} := by
  intro hB hB' hv hvan
  have hi : TwistedInductionStatement.{u,w,0} := twistedInduction
  have hw : RationalWeightedCharacterStatement.{u,w,0,r} := rationalWeightedCharacter_of_blockRegularity hB'
  have hvirt : VirtualWeightedStatement.{u,v,r} := virtualWeightedFromBlocks (by
    intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ hΛ
    exact (hB C τ hΛ).1)
  intro F _ _ _ _ _ X M N L Q E _ _ Λ D _ _ Γ e d B _ _ _ R b C G hΛ hΓ hX
  have hM := (hv L hX).1
  have hN := hvan Q hM
  refine ⟨DescentGeometry.faces_exist G hvan hw hΓ, ?_, ?_⟩
  · intro τ
    by_cases ha : AdmissibleCharacter N
    · have hind := hi Q d τ (hN.2.1 ha) hΓ
      obtain ⟨R₀, hR⟩ := hind.1.exists
      obtain ⟨I, hI⟩ := (hind.2 _ hR).1.exists
      exact ⟨R₀, I, hR, hI⟩
    · exact ((((hN.2.2 ha).2.2.2 d hΓ).2.2.1) τ).1
  intro τ R₀ I hR hI
  by_cases ha : AdmissibleCharacter N
  · obtain ⟨π,hπ,hm⟩ := realizesWithModel hi (hN.2.1 ha) hΓ hR hI
      (fun ν => inducedTemperedConstituents Q d τ R₀ I (hN.2.1 ha) hI ν normalizedExponentAnalyticTempered)
    refine ⟨⟨π, hπ⟩, ?_⟩
    intro π' hπ' J hJ f H
    obtain ⟨w, he⟩ := DescentGeometry.weighted_map hv hvirt hΛ hX hJ
    have ht (ν) : traceVector e (π' ν) 0 = traceVector e (π ν) 0 := by
      apply Subtype.ext
      exact (DescentGeometry.trace_origin _ e).trans ((hπ' ν).trans ((hπ ν).symm.trans (DescentGeometry.trace_origin _ e).symm))
    have hj (ν) : J (π' ν) 0 = J (π ν) 0 := by rw [← he, ← he (π ν), ht]
    simp only [hj]
    exact G.from_weights hB hB' hvan hΛ hΓ hX ha hm hJ H
  · have hz := ((((hN.2.2 ha).2.2.2 d hΓ).2.2.1) τ).2 R₀ I hR hI
    obtain ⟨π, hπ⟩ := DescentGeometry.zero_trace.{u} M
    refine ⟨⟨fun _ => π, fun ν => hπ.trans (hz ν).symm⟩, ?_⟩
    intro π' hπ' J hJ f H
    obtain ⟨w, he⟩ := DescentGeometry.weighted_map hv hvirt hΛ hX hJ
    have hj (ν) : J (π' ν) 0 = 0 := by
      have ht : traceVector e (π' ν) 0 = 0 :=
        Subtype.ext ((DescentGeometry.trace_origin _ e).trans ((hπ' ν).trans (hz ν)))
      rw [← he, ht, map_zero]
    have hf := DescentGeometry.face_zero G hvan hΓ ha H τ
    refine ⟨⟨Set.univ, dense_univ, fun ν _ => ⟨fun _ _ => 0, DescentGeometry.zero_germ R G.a, ?_, ?_⟩⟩, ?_⟩
    · rw [hj]
      have hzero : inducedFamily R b G.a (fun _ _ => 0) = fun _ _ => 0 := by
        funext T x
        unfold GMFamily.inducedFamily
        split <;> rfl
      rw [hzero]
      exact DescentGeometry.zero_weight R b
    · intro Z _
      rw [hf]
      exact (LeviWeights.hasWeight_iff (G.piece Z).system.A.roots (G.piece Z).system.A.flat
        (DescentGeometry.zero_germ _ _) 0).mp (DescentGeometry.zero_weight _ _)
    · intro ν
      simp only [hj, hf, mul_zero, Finset.sum_const_zero, LinearMap.zero_apply]

end Langlands.Stabilization.Local.WeightedPadic
