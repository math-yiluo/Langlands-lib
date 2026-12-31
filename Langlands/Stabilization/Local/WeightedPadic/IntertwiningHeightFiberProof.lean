import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeightFiber
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeightBound
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningContinuation

/-! # Compactness from decay on the opposite radical -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.StandardChart
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Langlands.AlgebraicGeometry.PointTopology
open Plancherel Aubert.General Plancherel.StandardIntertwining
open Plancherel.DynamicOppositeStandardIntertwining
open Plancherel.DynamicCommonLeviComposition Plancherel.DynamicCommonLeviCompact
open Plancherel.DynamicCommonLeviContinuation Plancherel.ActualCommonLeviTensor
open Plancherel.DynamicCommonLeviPresentationComparison Plancherel.DynamicCommonLeviStructuralComparison
open Plancherel.DynamicCommonLeviPresentationReduction Plancherel.DynamicCommonLeviPresentations
open Plancherel.UnramifiedOperatorFamily GroupScheme.MatrixRepresentation
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  equalitySubgroupMeasurable equalitySubgroupBorel equalityIntersectionMeasurable equalityIntersectionBorel
  equalityQuotientMeasurable equalityQuotientBorel

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option quotPrecheck false
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] {Λ : AddSubgroup E}
  (L Q : SourceLevi X M) (e : HeightImage M.α ≃+ Λ)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ M.G}
  (r : ParabolicRootPresentation L.L.incl L.L.levi a)
  (r' : ParabolicRootPresentation Q.L.incl Q.L.levi a)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "β₀" => rationalPoints.mapEquiv M.α
local notation "Mp" => parabolicLeviPointSubgroup L.L.incl L.L.levi
local notation "Up" => (SubgroupFunctor.range (L.L.radical ≫ L.L.incl)).carrier (Over.mk (𝟙 _))
local notation "Vp" => (SubgroupFunctor.range (Q.L.radical ≫ Q.L.incl)).carrier (Over.mk (𝟙 _))
local notation "Pp" => (SubgroupFunctor.range L.L.incl).carrier (Over.mk (𝟙 _))
local notation "Pq" => (SubgroupFunctor.range Q.L.incl).carrier (Over.mk (𝟙 _))
local notation "Z" => QuotientSpace (U := Up) Vp
local notation "ρM" => parabolicLeviRationalNormCharacters r

include r' in
private theorem decay_bound (hL : CommonLevi L Q)
    (h : IsSemidirectDecomposition Pp Mp Up) (hU : IsClosed (Up : Set G₀))
    (h' : IsSemidirectDecomposition Pq Mp Vp) (K : OpenSubgroup G₀) (hl : L.L.chart.K ≤ K.toSubgroup)
    {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation X.G (Fin N)) (hρ : IsClosedSubgroup ρ)
    (C : ℝ → Set (unramifiedCharacters ρM)) (hne : ∀ R, (C R).Nonempty)
    (hd : ParabolicOppositeCharacterDecay r (U'pt := Vp) h hU K ρ C) : HasDecay L Q := by
  have := X.D.reductive.smooth
  obtain ⟨t,ht⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  have hc := parabolic_isOpenCellContraction r r' hL.1 L.L.unipotent Q.L.unipotent rfl rfl rfl h' t ht
  let σ : Z → Vp := fun q => (hc.quotientChart.symm q : Vp)
  have hσ : ∀ q, Quotient.mk _ (σ q) = q := fun q => by
    have eq := hc.quotientChart.apply_symm_apply q
    rw [HarishChandraSchwartz.IsOpenCellContraction.quotientChart_apply] at eq
    exact eq
  obtain ⟨R,hR⟩ := hd 1
  obtain ⟨χ,hχ⟩ := hne R
  obtain ⟨S,hS,B,hB⟩ := hR σ hσ (fun q => (hc.quotientChart.symm q).2) χ hχ
  let δ := HaarModulus.closedHalfCharacter Up hU Mp h.levi_le_normalizer
  have hδ : Continuous δ := Weil.continuous_of_open_kernel _
    (HaarModulus.isOpen_ker_closedHalfCharacter Up hU Mp h.levi_le_normalizer)
  let δ₀ : parameters M := ⟨⟨parabolicLeviHalfModulus r h hU,
    hδ.comp (parabolicLeviPointHomeomorph r).continuous⟩,
    rationalCommonNormKernel_le_ker_parabolicLeviHalfModulus r L.L.unipotent rfl X.D.reductive h hU⟩
  let χ₀ := (parabolicLeviUnramifiedCharactersHomeomorph r).symm χ
  have hu : L.L.chart.U = Up := L.L.range
  have hv : Q.L.chart.U = Vp := Q.L.range
  refine ⟨δ₀ * χ₀, rationalMatrixNorm F ρ, B, one_le_rationalMatrixNorm F ρ,
    isCompact_rationalMatrixNorm_le F ρ hρ, fun v => ?_⟩
  let v' : Vp := ⟨v.val,hv ▸ v.property⟩
  let q : Z := Quotient.mk _ v'
  refine ⟨⟨(σ q).val,hv.symm ▸ (σ q).property⟩, ?_, fun m a k hk hy => ?_⟩
  · rw [hu]
    have rel : σ q * v'⁻¹ ∈ (Up).subgroupOf (Vp) :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact (hσ q).symm)
    exact rel
  let m' := parabolicLeviPointHomeomorph r m
  have hm : (m' : G₀) = L.L.chart.i m := by
    rw [L.L.points]
    exact parabolicLeviPointHomeomorph_apply_coe r m
  let u : Up := ⟨a.val, hu ▸ a.property⟩
  let p : Pp := ⟨m', h.levi_le m'.property⟩ * (⟨u, h.unipotent_le u.property⟩ : Pp)
  have hp : h.projection p = m' := h.projection_mul m' u
  have he : ((σ q : Vp) : G₀) = (p : G₀) * ((⟨k,hl hk⟩ : K) : G₀) := by
    change (σ q).val = m'.val * a.val * k
    rw [hm]
    exact hy
  have he' := hB _ (mem_of_mem_nhds hS) q p ⟨k,hl hk⟩ he
  let x := rationalMatrixNorm F ρ (σ q).val
  have hx : 0 < x := zero_lt_one.trans_le (one_le_rationalMatrixNorm F ρ _)
  rw [hp, mul_one] at he'
  change ‖(δ m' : ℂ)‖ * ‖(χ.val m' : ℂ)‖ ≤ B * x ^ (-(1 : ℝ)) at he'
  rw [Real.rpow_neg hx.le, Real.rpow_one, ← div_eq_mul_inv, le_div_iff₀ hx] at he'
  change ‖((δ m' * χ₀.val m : ℂˣ) : ℂ)‖ * x ≤ B
  rw [Units.val_mul, norm_mul, show χ₀.val m = χ.val m' from rfl]
  exact he'

variable
  {χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ X.G}
  (s : Realizes χ χ L.L.incl L.L.levi L.L.radical)
  (t : Realizes ψ ψ Q.L.incl Q.L.levi Q.L.radical)
  (hc : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (K : OpenSubgroup (rationalPoints X.G)) (hK : IsCompact (K : Set (rationalPoints X.G)))
  (hχK : ∀ g : rationalPoints X.G, ∃ p : parabolic χ, ∃ k : K, g = p.val * k.val)
  (hψK : ∀ g : rationalPoints X.G, ∃ p : parabolic ψ, ∃ k : K, g = p.val * k.val)

include s t hc r r' hK hχK hψK in
private theorem bound_aux (hL : CommonLevi L Q) (hl : L.L.chart.K ≤ K.toSubgroup) :
    HasDecay L Q := by
  let t' : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical := ⟨t.parabolic,t.levi.trans hc,t.radical⟩
  let g := presentationPointData F X.G X.D.reductive χ χ ψ rfl hc T M.G L.L.P Q.L.P _ _
    L.L.incl L.L.levi Q.L.incl Q.L.levi a L.L.radical Q.L.radical r s t' K hχK hψK
  let : Fintype (relativeWeylGroup r.data.i) := g.weyl
  have := X.D.reductive.smooth
  have := X.D.reductive.isSeparated
  let : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.mono
  let : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
    let := r.isCompatible.splitComponent.1.isSplitSubtorus.mono
    let := r.isCompatible.levi.isClosedSubgroup.mono
    let := r.isCompatible.parabolic.isClosedSubgroup.mono
    have : Mono (a ≫ L.L.levi ≫ L.L.incl).hom.hom.left := by
      change Mono (a.hom.hom.left ≫ L.L.levi.hom.hom.left ≫ L.L.incl.hom.hom.left)
      infer_instance
    exact mono_of_mono_fac (congrArg (fun z => z.hom.hom.left) r.isCompatible.factor_comp)
  let B := weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
    r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i
  let o := oppositeData X.D.reductive
    (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ Q.L.levi ≫ Q.L.incl)
  let C := parabolicPointUnramifiedIntertwiningRegion r B L.L.radical o.q o.v
  obtain ⟨N,ρ,hρ,hdecay⟩ := parabolicCharacterDecayInput_of_statements relativeRootSystem
    centralSplitTorusCharacter F X.G X.D.reductive T M.G L.L.P Q.L.P o.Q _ _ o.V
    L.L.incl L.L.levi Q.L.incl Q.L.levi a L.L.radical Q.L.radical o.q o.v r r'
    hL.1 L.L.unipotent Q.L.unipotent o.represented o.radical g.decomposition g.radical_closed K hK
    g.factorization
  let : Nonempty (Fin (N+1)) := ⟨0⟩
  have hne : ∀ R, (C R).Nonempty := parabolicPointUnramifiedIntertwiningRegion_nonempty
    r r' hL.1 L.L.unipotent o.represented o.radical B (weylInducedCharacterForm_nondegenerate _ _ _ _)
  exact decay_bound L Q r r' hL g.decomposition g.radical_closed g.decomposition' K hl ρ hρ C hne hdecay

private theorem bound (hL : CommonLevi L Q) : HasDecay L Q := by
  obtain ⟨χ,s⟩ := exists_presentation L
  obtain ⟨ψ,t⟩ := exists_presentation Q
  have hc := common_centralizer hL s t
  obtain ⟨K,hK,hl⟩ := enlarge L
  have hq : Q.L.chart.K ≤ K.toSubgroup := hL.2.2 ▸ hl
  obtain ⟨T,a,ha⟩ := (splitComponentStatement F M.G M.D.reductive).1
  obtain ⟨r⟩ := parabolicRootPresentationExistence F X.G X.D.reductive L.L.P M.G T
    L.L.incl L.L.levi a L.L.parabolic L.L.rational ha
  obtain ⟨r'⟩ := parabolicRootPresentationExistence F X.G X.D.reductive Q.L.P M.G T
    Q.L.incl Q.L.levi a Q.L.parabolic Q.L.rational ha
  exact bound_aux L Q r r' s t hc K hK (iwasawa s hl) (iwasawa t hq) hL hl

end Langlands.Stabilization.Local.WeightedPadic.StandardChart

namespace Langlands.Stabilization.Local.WeightedPadic

theorem intertwiningHeightFiber : IntertwiningHeightFiberStatement.{v} := by
  intro F _ _ _ _ _ X M E _ _ Λ L Q e hc k x
  exact StandardChart.HasDecay.compact L Q hc (StandardChart.bound L Q hc) e k x

end Langlands.Stabilization.Local.WeightedPadic
