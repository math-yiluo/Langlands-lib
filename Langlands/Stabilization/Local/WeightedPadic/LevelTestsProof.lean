import Langlands.Stabilization.Local.WeightedPadic.LevelTests
import Langlands.Stabilization.Local.WeightedPadic.ProjectedEstimates
import Langlands.Stabilization.Local.WeightedPadic.CompareScaled
import Langlands.Stabilization.Local.WeightedPadic.StandardReturnProof
import Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof

/-! # Separating pairs from irreducible compact pictures -/
noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial GMFamily
open Plancherel Plancherel.ActualCommonLeviV3 Plancherel.ActualCommonLeviTensor
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviPresentationComparison
open Plancherel.DynamicCommonLeviComposition
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType

set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
universe u v

open StandardChart StandardChart.Return
open scoped ComplexConjugate
open private StandardChart.compactMap from Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective
open private StandardChart.Return.test_ext from Langlands.Stabilization.Local.WeightedPadic.ReturnKernels
open private RationalChambers.continuous_fraction from Langlands.Stabilization.Local.WeightedPadic.ChamberWallProof

private theorem rescale_tests {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {v u : V} {w t : W} {k c d : ℂ} {C : ℝ} (hc : c ≠ 0)
    (h : inner ℂ u v = k * inner ℂ w t ∧ ‖v‖ ≤ C * ‖t‖) :
    inner ℂ (d • u) v = (conj d * k / c) * inner ℂ w (c • t) ∧ ‖v‖ ≤ C / ‖c‖ * ‖c • t‖ := by
  rw [inner_smul_left,inner_smul_right,h.1,norm_smul,← mul_assoc _ ‖c‖,
    div_mul_cancel₀ C (norm_ne_zero_iff.mpr hc),← mul_assoc _ c,div_mul_cancel₀ _ hc,mul_assoc]
  exact ⟨rfl,h.2⟩

/-- The tests on the two blocks come from one intertwiner to irreducible
inducing data, followed by restriction to the common compact subgroup. -/
theorem levelTests : LevelTestsStatement.{u,v} := by
  intro F _ _ _ _ _ X M L Q E _ _ Λ e τ N S H _ _ _ H' _ _ _ i j D D' hL hn hd hd' x₀ y₀ hne
  have hsep : ∃ B : SmoothRep.{0,0,u} ℂ (rationalPoints M.G), B.IsIrreducible ∧ B.IsAdmissible ∧
      IsUnitarizable B.representation ∧ ∃ T : τ.π.representation.IntertwiningMap B.representation,
      test T i x₀ ≠ 0 ∨ test T j y₀ ≠ 0 := by
    by_contra hn'
    apply hne.elim
    · intro hx
      apply hx
      apply StandardChart.Return.test_ext hd.1.1
      intro B hi ha hu T
      rw [map_zero]
      exact Classical.by_contradiction fun ht => hn' ⟨B,hi,ha,hu,T,Or.inl ht⟩
    · intro hy
      apply hy
      apply StandardChart.Return.test_ext hd.2.1.1
      intro B hi ha hu T
      rw [map_zero]
      exact Classical.by_contradiction fun ht => hn' ⟨B,hi,ha,hu,T,Or.inr ht⟩
  obtain ⟨B,hiB,haB,huB,T,ht⟩ := hsep
  obtain ⟨hi,hj,m,J,hJ,hr,hv⟩ := hd
  obtain ⟨_,_,m',J',hJ',hr',hv'⟩ := hd'
  obtain ⟨χ,s⟩ := exists_presentation L
  obtain ⟨ψ,t⟩ := exists_presentation Q
  have hc := common_centralizer hL s t
  let t' : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical := ⟨t.parabolic,t.levi.trans hc,t.radical⟩
  obtain ⟨K,hK,hl⟩ := enlarge L
  have hq : Q.L.chart.K ≤ K.toSubgroup := hL.2.2 ▸ hl
  have hχK := iwasawa s hl
  have hψK := iwasawa t hq
  have fl := flat_of_le L hK hl (show N ≤ K from hn.trans hl)
  have fq := flat_of_le Q hK hq (show N ≤ K from hn.trans hl)
  obtain ⟨φ,a,Ω,hφ,ha,hΩ⟩ := commonStart.{v,u} L Q e s t hc K hK hχK hψK hL
  let E₀ := leviEquiv s
  have h₁ := leviEquiv_val s
  have h₂ : ∀ x, (E₀ x).val = Q.L.chart.i x := fun x => (h₁ x).trans (common_inclusion hL x)
  let A := inducing τ E₀
  obtain ⟨had,hf,hu⟩ := inducing_good τ E₀
  obtain ⟨p,hp⟩ := hΩ A had hf hu
  obtain ⟨Ω',ha',hΩ'⟩ := starts.{v,u} Q L e t' s hc rfl K hK hψK hχK E₀ h₂ φ hφ.2
    ⟨hL.1.symm,hL.2.1.symm,hL.2.2.symm⟩
  obtain ⟨p',hp'⟩ := hΩ' A had hf hu
  obtain ⟨c,hc₀,U,ho,hdU,hU⟩ := compare_scaled L Q e τ s t' rfl hc E₀ h₁ h₂ φ hφ.2 K hK hχK hψK hl hq
    p m fl fq i j hi hj hφ.1 ⟨a * unitary 0,hp.symm ▸ ha 0⟩ J hJ
  obtain ⟨d,hd₀,U',_,hdU',hU'⟩ := compare_scaled Q L e τ t' s hc rfl E₀ h₂ h₁ φ hφ.2 K hK hψK hχK hq hl
    p' m' fq fl j i hj hi hφ.1 (hp'.symm ▸ ha') J' hJ'
  let I := pack L e τ s rfl E₀ h₁ φ hφ.2 K hK hχK hl fl i hi
  let I' := pack Q e τ t' hc E₀ h₂ φ hφ.2 K hK hψK hq fq j hj
  let B₀ := SmoothRep.pullback E₀.symm B
  let T₀ : A.representation.IntertwiningMap B₀.representation := {
    toLinearMap := T.toLinearMap
    isIntertwining' := fun g => T.isIntertwining' (E₀.symm g) }
  have hi₀ : B₀.IsIrreducible := (SmoothRep.isIrreducible_pullbackFunctor_obj_iff E₀.symm B).mpr hiB
  have ha₀ : B₀.IsAdmissible := isAdmissible_comp_continuousMulEquiv B.representation E₀.symm haB
  have hu₀ : IsUnitarizable B₀.representation := huB.comp E₀.symm.toMonoidHom
  obtain ⟨q,hqr⟩ := hΩ B₀ ha₀ (SmoothRep.hasFiniteLength_of_isIrreducible hi₀) hu₀
  obtain ⟨q',hqr'⟩ := hΩ' B₀ ha₀ (SmoothRep.hasFiniteLength_of_isIrreducible hi₀) hu₀
  let G := StandardChart.compactMap χ A K χ rfl T₀
  let G' := StandardChart.compactMap χ A K ψ hc T₀
  let b := hu₀.some
  let P := compactNormModel χ X.D.reductive B₀ K hK χ rfl hχK b
  let P' := compactNormModel χ X.D.reductive B₀ K hK ψ hc hψK b
  let f := P.toLinearMap.comp (G.comp I)
  let g := P'.toLinearMap.comp (G'.comp I')
  obtain ⟨k,C,hk,hest⟩ := projected_estimates χ X.D.reductive A K hK χ rfl hχK ψ hc hψK
    p q T₀ p' q' (hqr.trans hp.symm) (hqr'.trans hp'.symm) hi₀ ha₀ b
  refine ⟨_,_,_,_,_,_,f,g,conj d * k / c,C / ‖c‖,?_,
    div_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hd₀) hk) hc₀,?_⟩
  · rcases ht with ht | ht
    · left
      intro hz
      have hz' : G (I x₀) = 0 := P.injective (hz.trans (map_zero P).symm)
      apply ht
      apply test_zero
      intro l hl'
      let u : K := ⟨l,hl hl'⟩
      change T ((i x₀).val u.val) = 0
      rw [← cpt_input L e τ s rfl E₀ h₁ φ hφ.2 K hK hχK hl fl i hi 1 x₀ u]
      change Induction.eval _ _ (G (I x₀)) u = 0
      rw [hz']
      rfl
    · right
      intro hz
      have hz' : G' (I' y₀) = 0 := P'.injective (hz.trans (map_zero P').symm)
      apply ht
      apply test_zero
      intro l hl'
      let u : K := ⟨l,hq hl'⟩
      change T ((j y₀).val u.val) = 0
      rw [← cpt_input Q e τ t' hc E₀ h₂ φ hφ.2 K hK hψK hq fq j hj 1 y₀ u]
      change Induction.eval _ _ (G' (I' y₀)) u = 0
      rw [hz']
      rfl
  intro z hz
  rw [hv z hz,hv' z hz]
  have hpair (v : H) (u : H') :
      inner ℂ (f (J'.imaginary z u)) (f v) = (conj d * k / c) * inner ℂ (g u) (g (J.imaginary z v)) ∧
        ‖f v‖ ≤ C / ‖c‖ * ‖g (J.imaginary z v)‖ := by
    refine tests_at (f v) (g u) _ _ (fun w => g (J.imaginary w v)) (fun w => f (J'.imaginary w u))
      (g.toContinuousLinearMap.continuous.continuousAt.comp
        ((RationalChambers.continuous_fraction J (hr hz)).clm_apply continuousAt_const))
      (f.toContinuousLinearMap.continuous.continuousAt.comp
        ((RationalChambers.continuous_fraction J' (hr' hz)).clm_apply continuousAt_const))
      (hdU.inter_of_isOpen_left hdU' ho) ?_
    rintro w ⟨hw₀,hw₁⟩
    obtain ⟨hwJ,heJ⟩ := hU w hw₀
    obtain ⟨hwO,heO⟩ := hU' w hw₁
    have hw : (φ (unitary w)).val ∈ unitaryCharacters (rationalPoints (parameterScheme χ)) := by
      intro g
      obtain ⟨x,hx⟩ := parameter_monomial e E₀ φ hφ.2 g
      rw [hx,val_unitary]
      exact Complex.norm_exp_ofReal_mul_I _
    let y : unitaryUnramifiedCharacters (normCharacters χ) :=
      ⟨(φ (unitary w)).val,(φ (unitary w)).property,hw⟩
    have hJv : g (J.imaginary w v) = c • P' (G' (p.presentation.continuedOperator
        ⟨φ (unitary w),hwJ⟩ (I v))) := by
      change P' (G' (I' _)) = _
      rw [heJ,map_smul,map_smul]
    have hOu : f (J'.imaginary w u) = d • P (G (p'.presentation.continuedOperator
        ⟨φ (unitary w),hwO⟩ (I' u))) := by
      change P (G (I _)) = _
      rw [heO,map_smul,map_smul]
    rw [hJv,hOu]
    exact rescale_tests hc₀ (hest y hwJ hwO (I v) (I' u))
  exact ⟨fun v u => (hpair v u).1,fun v => (hpair v 0).2⟩

end Langlands.Stabilization.Local.WeightedPadic
