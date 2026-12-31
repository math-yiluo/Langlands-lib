import Langlands.Stabilization.Local.WeightedPadic.ReturnBlock
import Langlands.Stabilization.Local.WeightedPadic.ReturnContinuation
import Langlands.Stabilization.Local.WeightedPadic.ReturnKernels
import Langlands.Stabilization.Local.WeightedPadic.ReturnScalar

/-! # Naturality of the return operator across twists -/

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

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
universe u v r

namespace StandardChart.Return

open private compactMap from Langlands.Stabilization.Local.WeightedPadic.IntertwiningInjective

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  {H' : Type} [NormedAddCommGroup H'] [NormedSpace ℂ H'] [FiniteDimensional ℂ H']

omit [FiniteDimensional ℂ H'] in
/-- Pass projected scalarity through a generically proportional comparison in
both directions, extending before dividing by the two block denominators. -/
private theorem block_limit {V V' W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    (J : IntertwinerFraction Λ H H') (J' : IntertwinerFraction Λ H' H)
    (I : H →ₗ[ℂ] V) (I' : H' →ₗ[ℂ] V') (T : V →ₗ[ℂ] W)
    (p : RealTorus Λ → V →ₗ[ℂ] V') (p' : RealTorus Λ → V' →ₗ[ℂ] V)
    {U U' : Set (RealTorus Λ)} (hd : Dense (U ∩ U'))
    (hu : ∀ b ∈ U, ∃ a : ℂ, ∀ x, I' (laurent J.num (fun z => phase z b) x) = a • p b (I x))
    (hu' : ∀ b ∈ U', ∃ a : ℂ, ∀ x, I (laurent J'.num (fun z => phase z b) x) = a • p' b (I' x))
    (hp : ∀ b, ∃ c : ℂ, ∀ v, T (p' b (p b v)) = c • T v) (s : RealTorus Λ) :
    ∃ c : ℂ, ∀ x, T (I (J'.imaginary s (J.imaginary s x))) = c • T (I x) := by
  let f := T.comp I
  let n := fun b : RealTorus Λ => laurent J.num (fun z => phase z b)
  let n' := fun b : RealTorus Λ => laurent J'.num (fun z => phase z b)
  have hs : ∃ c : ℂ, ∀ x, f (n' s (n s x)) = c • f x := by
    refine scalar_of_dense f (fun b x => f (n' b (n b x))) ?_ hd ?_ s
    · intro x l
      exact (l.comp f).toContinuousLinearMap.continuous.comp
        ((continuous_imaginary J'.num).clm_apply ((continuous_imaginary J.num).clm_apply
          (continuous_const (y := x))))
    · rintro b ⟨hb,hb'⟩
      obtain ⟨a,ha⟩ := hu b hb
      obtain ⟨a',ha'⟩ := hu' b hb'
      obtain ⟨c,hc⟩ := hp b
      refine ⟨a' * (a * c),fun x => ?_⟩
      dsimp only [f,n,n',LinearMap.comp_apply]
      rw [ha',ha,map_smul,map_smul,map_smul,hc,mul_smul,mul_smul]
  obtain ⟨c,hc⟩ := hs
  refine ⟨(laurent J'.den (fun z => phase z s))⁻¹ *
    ((laurent J.den (fun z => phase z s))⁻¹ * c),fun x => ?_⟩
  change f (J'.imaginary s (J.imaginary s x)) = _ • f x
  rw [IntertwinerFraction.imaginary,IntertwinerFraction.value,IntertwinerFraction.imaginary,
    IntertwinerFraction.value,smul_apply,smul_apply,map_smul,map_smul,map_smul,hc,mul_smul,mul_smul]

private theorem block_scalar {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L Q : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
    {N : OpenSubgroup (rationalPoints X.G)} {S : Set (RealTorus Λ)}
    {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
    {D : RealTorus Λ → H →L[ℂ] H'} {D' : RealTorus Λ → H' →L[ℂ] H}
    (hL : CommonLevi L Q) (hn : N.toSubgroup ≤ L.L.chart.K)
    (hd : IsStandardFamily L Q e τ N S i j D) (hd' : IsStandardFamily Q L e τ N S j i D')
    (b : RealTorus Λ) (hb : b ∈ S)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints M.G)) (hiB : B.IsIrreducible) (haB : B.IsAdmissible)
    (huB : IsUnitarizable B.representation) (T : τ.π.representation.IntertwiningMap B.representation) :
    ∃ c : ℂ, ∀ x, test T i (((D' b).comp (D b)) x) = c • test T i x := by
  obtain ⟨hi,hj,m,J,hJ,_,hv⟩ := hd
  obtain ⟨_,_,m',J',hJ',_,hv'⟩ := hd'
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
  obtain ⟨U,ho,hdU,hU⟩ := compare_num L Q e τ s t' rfl hc E₀ h₁ h₂ φ hφ.2 K hK hχK hψK hl hq
    p m fl fq i j hi hj hφ.1 ⟨a * unitary 0,hp.symm ▸ ha 0⟩ J hJ
  obtain ⟨U',_,hdU',hU'⟩ := compare_num Q L e τ t' s hc rfl E₀ h₂ h₁ φ hφ.2 K hK hψK hχK hq hl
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
  let G := compactMap χ A K χ rfl T₀
  have hy (w : RealTorus Λ) : ∃ c : ℂ, ∀ f, G (p'.presentation.numerator (φ (unitary w))
      (p.presentation.numerator (φ (unitary w)) f)) = c • G f := by
    have hw : (φ (unitary w)).val ∈ unitaryCharacters (rationalPoints (parameterScheme χ)) := by
      intro g
      obtain ⟨x,hx⟩ := parameter_monomial e E₀ φ hφ.2 g
      rw [hx,val_unitary]
      exact Complex.norm_exp_ofReal_mul_I _
    let y : unitaryUnramifiedCharacters (normCharacters χ) :=
      ⟨(φ (unitary w)).val,(φ (unitary w)).property,hw⟩
    exact projected_scalar χ X.D.reductive A K hK χ rfl hχK ψ hc hψK p q T₀ p' q'
      (hqr.trans hp.symm) (hqr'.trans hp'.symm) hi₀ ha₀ hu₀ y
  obtain ⟨c,hc'⟩ := block_limit J J' I I' G (fun w => p.presentation.numerator (φ (unitary w)))
    (fun w => p'.presentation.numerator (φ (unitary w))) (hdU.inter_of_isOpen_left hdU' ho) hU hU' hy b
  rw [hv b hb,hv' b hb]
  refine ⟨c,fun x => ?_⟩
  rw [← map_smul,← sub_eq_zero,← map_sub]
  apply test_zero
  intro g hg
  let k : K := ⟨g,hl hg⟩
  let v := J'.imaginary b (J.imaginary b x) - c • x
  have hz : G (I v) = 0 := by
    dsimp only [v]
    rw [map_sub,map_smul,map_sub,map_smul,hc',sub_self]
  change T ((i v).val k.val) = 0
  rw [← cpt_input L e τ s rfl E₀ h₁ φ hφ.2 K hK hχK hl fl i hi 1 v k]
  change Induction.eval _ _ (G (I v)) k = 0
  rw [hz]
  rfl

end StandardChart.Return

/-- The continued return in a rational chamber system transports across all
regular twists by a single endomorphism of the destination block. -/
theorem standardReturn : StandardReturnStatement.{u,v,r} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e B _ _ _ R a C τ _ N hn S P Q T H _ _ _ K _ _ _ W _ _ _
    i j k A A' D D' ha ha' hd hd' s hs
  apply StandardChart.Return.transport hd hd' s hs
  apply StandardChart.Return.block_scalar _ _ ha ha' s hs
  · exact ⟨(C.inclusions P).trans (C.inclusions Q).symm, (C.origins P).trans (C.origins Q).symm,
      (C.A.sameCompact P).trans (C.A.sameCompact Q).symm⟩
  · change _ ≤ (C.A.parabolic P).chart.K
    rw [C.A.sameCompact P]
    exact hn

end Langlands.Stabilization.Local.WeightedPadic
