import Langlands.Stabilization.Local.WeightedCharacters.QuasiAutomorphicGrowth
import Langlands.Stabilization.Local.WeightedCharacters.RankOneProof
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Scalar bounds by factorization of the adjoint Euler polynomials -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.LocalFactor
open Global.FunctionalEquationComparison TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open Filter MeasureTheory _root_.Polynomial Module.End
open scoped _root_.Topology Matrix.Norms.Operator

universe u v w t r b

namespace OppositeWeights

variable {ι : Type} {N : ι → ℕ} {I : Type} [Fintype I]

private lemma logRatio_sum {p : ι → ℂ[X]} {q : I → ι → ℂ[X]} {L : ℂ → ℂ} {M : I → ℂ → ℂ}
    (hL : HasPartialL N p L) (hM : ∀ i, HasPartialL N (q i) (M i))
    (hp : ∀ a, p a = ∏ i, q i a) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, logDeriv (weightRatio L) s = ∑ i, logDeriv (weightRatio (M i)) s := by
  have he := hL.unique (HasPartialL.prod Finset.univ q M hp (fun i _ => hM i))
  have ht : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] z) (𝓝[≠] (z + 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, add_left_inj] using hs
  have hr : weightRatio L =ᶠ[𝓝[≠] z] ∏ i, weightRatio (M i) := by
    filter_upwards [he z, ht.eventually (he (z + 1))] with s h0 h1
    simp only [weightRatio, h0, h1, Finset.prod_apply, Finset.prod_div_distrib]
  have ha (i : I) : ∀ᶠ s in 𝓝[≠] z, weightRatio (M i) s ≠ 0 ∧
      DifferentiableAt ℂ (weightRatio (M i)) s := by
    have hm := weightRatio_nonzero (hM i).nonzeroMeromorphic
    filter_upwards [hm.eventually_ne_zero z, (hm.1 z).eventually_analyticAt]
      with s hn hs using ⟨hn, hs.differentiableAt⟩
  filter_upwards [logDeriv_congr_nhdsNE hr, eventually_all.mpr ha] with s hd hs
  exact hd.trans (logDeriv_prod (f := fun i => weightRatio (M i)) (s := Finset.univ)
    (fun i _ => (hs i).1) (fun i _ => (hs i).2))

private lemma conj_prod {p : ι → ℂ[X]} (B : I → OppositeWeights ι N)
    (hp : ∀ a, p a = ∏ i, (B i).p a) (a : ι) :
    (p a).map (starRingEnd ℂ) = ∏ i, ((B i).p a).map (starRingEnd ℂ) := by
  rw [hp, Polynomial.map_prod]

/-- Equality on punctured germs extends to the regular values on the axis. -/
lemma regularPair_prod (hN : ∀ a, 1 < N a) (D : OppositeWeights ι N) (B : I → OppositeWeights ι N)
    (hp : ∀ a, D.p a = ∏ i, (B i).p a) (z : ℂ) (hz : z.re = 0) :
    D.regularPair z = ∑ i, (B i).regularPair z := by
  have han : AnalyticAt ℂ (fun s => ∑ i, (B i).regularPair s) z :=
    Finset.analyticAt_fun_sum _ fun i _ => (B i).regularPair_analytic hN hz
  have ht : Tendsto (fun w : ℂ => -w) (𝓝[≠] z) (𝓝[≠] (-z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs
  apply Filter.EventuallyEq.eq_of_nhds
  apply ((D.regularPair_normal z).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds han.meromorphicNFAt).mp
  filter_upwards [D.regularPair_eq z, eventually_all.mpr (fun i => (B i).regularPair_eq z),
    logRatio_sum D.forward (fun i => (B i).forward) hp z,
    ht.eventually (logRatio_sum D.backward (fun i => (B i).backward) (conj_prod B hp) (-z))]
    with s hd hb hf hg
  simp only [hd, hb, pairedLogDeriv, hf, hg]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

lemma bounded_prod (hN : ∀ a, 1 < N a) (D : OppositeWeights ι N) (B : I → OppositeWeights ι N)
    (hp : ∀ a, D.p a = ∏ i, (B i).p a) (hB : ∀ i, (B i).Bounded) : D.Bounded := by
  unfold Bounded at hB
  choose n hn using hB
  refine ⟨Finset.univ.sup n, ?_⟩
  have h (x : ℝ) := regularPair_prod hN D B hp (x * Complex.I) (by simp)
  unfold WeightedL1
  simp_rw [h, Finset.sum_div]
  exact integrable_finsetSum _ fun i hi => (hn i).mono (Finset.le_sup hi)

lemma hasBound_prod (hN : ∀ a, 1 < N a) (p : ι → ℂ[X]) (B : I → OppositeWeights ι N)
    (hp : ∀ a, p a = ∏ i, (B i).p a) (hB : ∀ i, (B i).Bounded) :
    ∃ D : OppositeWeights ι N, D.p = p ∧ D.Bounded := by
  let D : OppositeWeights ι N := {
    slope := 1, ne := one_ne_zero, p := p, L := ∏ i, (B i).L, M := ∏ i, (B i).M
    forward := HasPartialL.prod Finset.univ (fun i => (B i).p) _ hp (fun i _ => (B i).forward)
    backward := HasPartialL.prod Finset.univ (fun i a => ((B i).p a).map (starRingEnd ℂ)) _
      (conj_prod B hp) (fun i _ => (B i).backward) }
  exact ⟨D, rfl, bounded_prod hN D B hp hB⟩

lemma bounded_congr (hN : ∀ a, 1 < N a) {D B : OppositeWeights ι N} (hp : D.p = B.p)
    (h : B.Bounded) : D.Bounded := by
  apply bounded_prod hN D (fun _ : Unit => B) _ (fun _ => h)
  intro a
  simp [hp]

end OppositeWeights
variable {F : Type} [Field F] [NumberField F] {W : Type u} [Group W]
  {V : Finset (Langlands.Global.FinitePlace F)} {Fr : Outside V → W}
  {R : TwistedMatrixLGroup W} {n m : ℕ}

private lemma ad_comp (g h : ComplexGL n) (X : Mat n) :
    matrixAd (g * h) X = matrixAd g (matrixAd h X) := by
  change (g * h).val * (X * ((g * h)⁻¹).val) = g.val * (h.val * (X * (h⁻¹).val) * (g⁻¹).val)
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

private lemma ad_id (X : Mat n) : matrixAd 1 X = X := by
  change (1 : ComplexGL n).val * (X * ((1 : ComplexGL n)⁻¹).val) = X
  simp

private lemma stable (A : AdjointTest R) (a : ComplexGL R.n × W) (ha : a ∈ R.group)
    (X : Mat R.n) (hX : X ∈ A.space) : matrixAd a.1 X ∈ A.space := by
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun z => mem_eigenspace_iff.mpr ?_⟩
  · obtain ⟨c, hc, hc0, dc⟩ := hX.1
    refine ⟨fun s => a.1 * c s * a.1⁻¹,
      fun s => (Subgroup.mem_normalizer_iff.mp (A.normal a ha) _).mp (hc s), by simp [hc0], ?_⟩
    have h := (dc.const_mul a.1.val).mul_const (a.1⁻¹).val
    rw [mul_assoc] at h
    exact h
  · have hc : MonoidHom.inl _ W z.val ∈ Subgroup.centralizer (R.group : Set _) := z.property.1.2
    have he : a.1 * z.val = z.val * a.1 := congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hc _ ha)
    have hv := mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hX.2) z)
    rw [← ad_comp, ← he, ad_comp, hv, map_smul]

private def dualActionOnWeight (A : AdjointTest R) (g : ComplexGL R.n) (hg : g ∈ R.dual) :
    A.space ≃ₗ[ℂ] A.space where
  toFun := (matrixAd g).restrict (stable A (g, 1) hg)
  invFun := (matrixAd g⁻¹).restrict (stable A (g⁻¹, 1) (R.dual.inv_mem hg))
  left_inv X := by
    apply Subtype.ext
    change matrixAd g⁻¹ (matrixAd g X.val) = X.val
    rw [← ad_comp, inv_mul_cancel, ad_id]
  right_inv X := by
    apply Subtype.ext
    change matrixAd g (matrixAd g⁻¹ X.val) = X.val
    rw [← ad_comp, mul_inv_cancel, ad_id]
  map_add' := map_add _
  map_smul' := map_smul _

private lemma euler_equiv {U : Submodule ℂ (Mat n)} {U' : Submodule ℂ (Mat m)}
    {ι : Type} {g : ι → ComplexGL n} {g' : ι → ComplexGL m}
    (h : ∀ i, ∀ X ∈ U, matrixAd (g i) X ∈ U) (h' : ∀ i, ∀ X ∈ U', matrixAd (g' i) X ∈ U')
    (i : ι) (e : U ≃ₗ[ℂ] U')
    (he : ∀ X : U, (e ((matrixAd (g i)).restrict (h i) X)).val = matrixAd (g' i) (e X).val) :
    adjointEuler U g h i = adjointEuler U' g' h' i := by
  have eq : e.conj ((matrixAd (g i)).restrict (h i)) = (matrixAd (g' i)).restrict (h' i) := by
    apply LinearMap.ext
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact Subtype.ext (he X)
  unfold adjointEuler
  rw [← eq, eulerPolynomial_conj]

private lemma dualAction_val (A : AdjointTest R) (g : ComplexGL R.n) (hg : g ∈ R.dual)
    (X : A.space) : (dualActionOnWeight A g hg X).val = matrixAd g X.val := rfl

private lemma conjugacy_action (A : AdjointTest R) (x y g : ComplexGL R.n)
    (hg : g ∈ R.dual) (he : y = g * x * g⁻¹)
    (h : ∀ X ∈ A.space, matrixAd x X ∈ A.space) (X : A.space) :
    (dualActionOnWeight A g hg ((matrixAd x).restrict h X)).val =
      matrixAd y (dualActionOnWeight A g hg X).val := by
  rw [dualAction_val, dualAction_val, LinearMap.restrict_apply]
  rw [← ad_comp, ← ad_comp, he, inv_mul_cancel_right]

private lemma change_rep {x y : FrobeniusFamily Fr R} (same : x.Conjugate y)
    (A : AdjointTest R) (hx : A.HasBound x) : A.HasBound y := by
  obtain ⟨h, D, hp, hb⟩ := hx
  have k : ∀ i, ∀ X ∈ A.space, matrixAd (y.matrix i) X ∈ A.space :=
    fun i => stable A (y.matrix i, Fr i) (y.mem i)
  have eq : adjointEuler A.space x.matrix h = adjointEuler A.space y.matrix k := by
    funext i
    obtain ⟨g, hg, he⟩ := same i
    exact euler_equiv (g := x.matrix) (g' := y.matrix) h k i (dualActionOnWeight A g hg)
      (conjugacy_action A _ _ g hg he (h i))
  exact ⟨k, D, hp.trans eq, hb⟩

variable [TopologicalSpace W]

private lemma transfer_piece {M N : SphericalModel.{u,v,w,t} Fr}
    {T : SphericalTransfer M N} {x : FrobeniusFamily Fr M.R} {y : FrobeniusFamily Fr N.R}
    (hxy : T.Matches x y) {U : Submodule ℂ (Mat M.R.n)} {B : AdjointTest N.R}
    (idU : T.Identifies U B) (hy : B.HasBound y)
    (k : ∀ i, ∀ X ∈ U, matrixAd (x.matrix i) X ∈ U) :
    ∃ D : OppositeWeights (Outside V) (fun v => Ideal.absNorm v.val.asIdeal),
      D.p = adjointEuler U x.matrix k ∧ D.Bounded := by
  obtain ⟨e, he⟩ := idU
  obtain ⟨h, D, hp, hb⟩ := hy
  refine ⟨D, hp.trans ?_, hb⟩
  symm
  funext i
  obtain ⟨hi, hval⟩ := hxy i
  apply euler_equiv k h i e
  intro X
  rw [← hval]
  exact he ⟨(x.matrix i, Fr i), hi⟩ X _ rfl

private lemma transfer_step {M N : SphericalModel.{u,v,w,t} Fr}
    {T : SphericalTransfer M N} {x : FrobeniusFamily Fr M.R} {y : FrobeniusFamily Fr N.R}
    (hxy : T.Matches x y) (A : AdjointTest M.R)
    (hc : ∀ w, T.E.cocycle w ∈ Subgroup.centralizer (A.G : Set _))
    (hU : ∀ z, A.centralizer T.E.s z ≠ ⊥ →
      ∃ B, T.Identifies (A.centralizer T.E.s z) B ∧ B.HasBound y) : A.HasBound x := by
  classical
  let Q := twistFixed M.R ⧸ A.α.ker
  let P : Q → Submodule ℂ (Mat M.R.n) := adjointPiece A.G (twistFixed M.R) A.α T.E.s
  let qv := fun i : Outside V => Ideal.absNorm i.val.asIdeal
  have hmem : ∀ i, (x.matrix i, Fr i) ∈ T.E.group := fun i => (hxy i).choose
  obtain ⟨h, k, S, hS, factor, _⟩ := adjointLFactorization T.E A.G A.inc A.twist A.α A.onto
    qv (fun i => NumberField.HeightOneSpectrum.one_lt_absNorm i.val)
    (fun i => (x.matrix i, Fr i)) hmem (fun i => A.normal _ (x.mem i)) (fun i => hc (Fr i))
  have heq : ∀ z : twistFixed M.R, P (QuotientGroup.mk z) = A.centralizer T.E.s z :=
    (adjointWeightDecomposition T.E A.G A.inc A.twist A.α A.onto).1
  have aux : ∀ q : ↥S, ∃ D : OppositeWeights (Outside V) qv,
      D.p = adjointEuler (P q.val) x.matrix (k q.val) ∧ D.Bounded := by
    intro q
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective q.val
    have ep : P q.val = A.centralizer T.E.s z := hz ▸ heq z
    have hn : P q.val ≠ ⊥ := (hS q.val).mp q.property
    obtain ⟨B, e, hB⟩ := hU z (ep ▸ hn)
    have idP : T.Identifies (P q.val) B := ep.symm ▸ e
    exact transfer_piece hxy idP hB (k q.val)
  choose D hD hBound using aux
  refine ⟨h, OppositeWeights.hasBound_prod (N := qv)
    (fun i => NumberField.HeightOneSpectrum.one_lt_absNorm i.val) _ D ?_ hBound⟩
  intro i
  rw [factor i, ← Finset.prod_attach S, ← Finset.univ_eq_attach]
  exact Finset.prod_congr rfl fun q _ => congrFun (hD q).symm i

lemma QuasiAutomorphic.hasBound {J : Type r} {S : SphericalSystem.{u,v,w,t,r} Fr J}
    {i : J} {x : FrobeniusFamily Fr (S.model i).R} (hx : QuasiAutomorphic S i x)
    {T : ∀ a, Set (AdjointTest (S.model a).R)} (hT : S.Compatible T) (hbase : S.AutomorphicBounds T) :
    ∀ A ∈ T i, A.HasBound x := by
  induction hx with
  | automorphic occurs => exact hbase _ _ occurs
  | representative same _ ih =>
    intro A hA
    exact change_rep same A (ih A hA)
  | transfer U rel unr hxy _ ih =>
    intro A hA
    obtain ⟨hc, hs⟩ := hT _ _ U rel unr A hA
    apply transfer_step hxy A hc
    intro z hz
    obtain ⟨B, hB, e⟩ := hs z hz
    exact ⟨B, e, ih B hB⟩

theorem quasiAutomorphicGrowth : QuasiAutomorphicGrowthStatement.{u,v,w,t,r,b} := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι N hN I _ D B hp
    exact ⟨D.regularPair_prod hN B hp, D.bounded_prod hN B hp⟩
  · intro F _ _ W _ _ V Fr J S T hT hb i x hx
    exact hx.hasBound hT hb
  · intro C T hT hb E _ _ U _ _ axis A B hB
    cases B with
    | base | absent => exact ⟨trivial, trivial⟩
    | line D p q hq hk hp =>
      constructor
      · intro j
        obtain ⟨A, _, h, he⟩ := hB j
        exact ⟨A, h, he⟩
      · intro j
        obtain ⟨A, hA, h, he⟩ := hB j
        obtain ⟨k, d, hd, hbound⟩ := C.quasi.hasBound hT hb A hA
        exact OppositeWeights.bounded_congr (N := C.N)
          (fun v => NumberField.HeightOneSpectrum.one_lt_absNorm v.val) (he.trans hd.symm) hbound

end Langlands.Stabilization.Local.WeightedCharacters
