import Langlands.AlgebraicGeometry.PointManifold.CompactImageDependenceStatement
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent
import Langlands.AlgebraicGeometry.AffineComplementLocalEquations
import Langlands.Analysis.SeveralComplex.LineBundleSectionCounting
import Langlands.CommutativeAlgebra.RegularLocalFactorialProof
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk

/-! # Algebraic dependence of regular functions along a compact complex manifold

Proof of `CompactImageAlgebraicDependenceStatement`. Near every point of the smooth scheme
`T` the complement of the affine open `W` is cut out by one local equation `f`, and every
regular function `bᵢ` on `W` is `gᵢ / f ^ N` there. The cleared denominator `f ^ (N + 1)`
and numerators `f * gᵢ` form a tuple of regular functions on each of finitely many affine
opens. On an overlap the tuples agree up to a common scalar multiplier, a power of a regular
section `v` with `f = v * f'`; the multiplier need not be a unit and may vanish. Pulled back
along the holomorphic map `s` and read in finitely many charts of the compact Hausdorff
manifold `M`, the multipliers are bounded on compact intersections of chart balls in `M`, so
the tuples satisfy the hypotheses of the Siegel counting argument
`LineBundleSectionCounting.exists_ne_zero_eval_ratio_eq_zero`, whose ratios are the values
of the `bᵢ`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Metric Filter Set
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology

attribute [local instance] rationalSchemeTopology

/-! ## Local values

Auxiliary facts about `localValue` used in the proof. They are kept in the namespace
`CompactImageDependence`, apart from the versions over `ℂ` with the same names in
`Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families`. -/

namespace CompactImageDependence

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
variable {X : Over (Spec (CommRingCat.of K))}

omit [CompleteSpace K] in
/-- Values of a restricted section agree with values of the section. -/
theorem localValue_res {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U))
    {p : RationalPoint K X} (hp : p.left (IsLocalRing.closedPoint K) ∈ V) :
    localValue X V (X.left.presheaf.map (homOfLE h).op a) p = localValue X U a p := by
  rw [localValue_of_mem _ hp, localValue_of_mem _ (h hp),
    X.left.presheaf.germ_res_apply (homOfLE h) _ hp a]

omit [CompleteSpace K] in
theorem localValue_pow {U : X.left.Opens} (a : Γ(X.left, U)) (k : ℕ) {p : RationalPoint K X}
    (hp : p.left (IsLocalRing.closedPoint K) ∈ U) :
    localValue X U (a ^ k) p = localValue X U a p ^ k := by
  rw [localValue_of_mem _ hp, localValue_of_mem _ hp, map_pow, map_pow]

omit [CompleteSpace K] in
/-- A section has a nonzero value exactly on its basic open. -/
theorem localValue_ne_zero_iff {U : X.left.Opens} (a : Γ(X.left, U)) {p : RationalPoint K X}
    (hp : p.left (IsLocalRing.closedPoint K) ∈ U) :
    localValue X U a p ≠ 0 ↔ p.left (IsLocalRing.closedPoint K) ∈ X.left.basicOpen a := by
  rw [localValue_of_mem a hp, X.left.mem_basicOpen a _ hp, ← isUnit_iff_ne_zero]
  constructor
  · intro h
    have h1 : IsUnit ((p.left.stalkMap (Picard.basePoint (k := K))).hom
        (X.left.presheaf.germ U _ hp a)) :=
      (MulEquiv.isUnit_map (Picard.closedStalkEquiv (k := K))).mp h
    have : IsLocalHom (p.left.stalkMap (Picard.basePoint (k := K))).hom := inferInstance
    exact (isUnit_map_iff _ _).mp h1
  · intro h
    exact h.map _

/-- Stalk values of a local section are analytic in the charts of a manifold, near points that
the holomorphic map sends into the open of the section. -/
theorem analyticAt_localValue_comp {N n : ℕ} (hX : SmoothOfRelativeDimension N X.hom)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → K) M]
    [IsManifold 𝓘(K, Fin n → K) ω M] (s : M → RationalPoint K X)
    (hs : letI := smoothSchemePointCharts hX
      ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin N → K) ω s)
    (c : M) {U : X.left.Opens} (a : Γ(X.left, U)) {w : Fin n → K}
    (hw : w ∈ (chartAt (Fin n → K) c).target)
    (hU : (s ((chartAt (Fin n → K) c).symm w)).left (IsLocalRing.closedPoint K) ∈ U) :
    AnalyticAt K (fun w => localValue X U a (s ((chartAt (Fin n → K) c).symm w))) w := by
  let := smoothSchemePointCharts hX
  have h1 : ContMDiffAt 𝓘(K, Fin N → K) 𝓘(K, K) ω (localValue X U a)
      (s ((chartAt (Fin n → K) c).symm w)) :=
    contMDiffAt_of_pointEval hX U a _ (fun p hp => localValue_of_mem a hp) _ hU
  have h2 : ContMDiffAt 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω (chartAt (Fin n → K) c).symm w :=
    (contMDiffOn_chart_symm (I := 𝓘(K, Fin n → K)) (x := c)).contMDiffAt
      ((chartAt (Fin n → K) c).open_target.mem_nhds hw)
  have h3 := h1.comp w ((hs _).comp w h2)
  exact (contMDiffAt_iff_contDiffAt.mp h3).analyticAt

end CompactImageDependence

open CompactImageDependence AffineComplementLocalEquations
  Analysis.SeveralComplex.LineBundleSectionCounting in
/-- **Siegel's bound along a compact complex manifold.** Any `n + 1` regular functions on an
affine open `W` of a smooth separated quasi-compact complex scheme satisfy a nonzero polynomial
relation at every point of a compact complex `n`-manifold that a holomorphic map sends into
`W`. -/
theorem compactImageAlgebraicDependence : CompactImageAlgebraicDependenceStatement := by
  intro T N hT hsep _ n M _ _ _ _ _ s hs W hW b
  classical
  let := smoothSchemePointCharts hT
  -- the scheme `T.left`
  have : SmoothOfRelativeDimension N T.hom := hT
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth N T.hom
  have : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have : T.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from T.hom]; infer_instance⟩
  have hreg (x : T.left) : IsRegularLocalRing (T.left.presheaf.stalk x) :=
    Smooth.isRegularLocalRing_stalkFLT (f := T.hom) x
  have hdom (x : T.left) : IsDomain (T.left.presheaf.stalk x) := by
    have := hreg x
    exact IsRegularLocalRing.isDomainFLT _
  have hufd (x : T.left) : UniqueFactorizationMonoid (T.left.presheaf.stalk x) :=
    Langlands.CommutativeAlgebra.regularLocalFactorial _ (hreg x)
  -- local equations, numerators and overlap multipliers
  choose U hxU f hf using exists_localEquation hdom hufd hW
  have hD (x : T.left) : T.left.basicOpen (f x) = (U x).1 ⊓ W := basicOpen_eq_inf (hf x)
  have hDW (x : T.left) : T.left.basicOpen (f x) ≤ W := (hD x).trans_le inf_le_right
  choose Nx g hg using fun (x : T.left) (i : Fin (n + 1)) =>
    exists_mul_pow_eq (U x).2 (f x) (T.left.presheaf.map (homOfLE (hDW x)).op (b i))
  have hfmem (x : T.left) : f x ∈ (complementIdeal W).ideal (U x) := by
    rw [hf x]
    exact Ideal.mem_span_singleton_self _
  choose v hv using fun (x x' : T.left) =>
    exists_transition (complementIdeal W) ((U x).2.inf (U x').2) (hfmem x) (hf x')
  -- pointwise values
  let cp := IsLocalRing.closedPoint ℂ
  let E (x : T.left) (p : RationalPoint ℂ T) : ℂ := localValue T (U x).1 (f x) p
  let G (x : T.left) (i : Fin (n + 1)) (p : RationalPoint ℂ T) : ℂ :=
    localValue T (U x).1 (g x i) p
  let V (x x' : T.left) (p : RationalPoint ℂ T) : ℂ :=
    localValue T ((U x).1 ⊓ (U x').1) (v x x') p
  have hEne (x : T.left) (p : RationalPoint ℂ T) (hp : p.left cp ∈ (U x).1) :
      E x p ≠ 0 ↔ p.left cp ∈ W := by
    rw [localValue_ne_zero_iff _ hp, hD x]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  have hGB (x : T.left) (i : Fin (n + 1)) (p : RationalPoint ℂ T) (hp : p.left cp ∈ (U x).1)
      (hpW : p.left cp ∈ W) :
      localValue T W (b i) p * E x p ^ Nx x i = G x i p := by
    have hpD : p.left cp ∈ T.left.basicOpen (f x) := by
      rw [hD x]
      exact ⟨hp, hpW⟩
    have h := congrArg (fun a => localValue T (T.left.basicOpen (f x)) a p) (hg x i)
    simp only at h
    rw [localValue_mul, localValue_pow _ _ hpD, localValue_res _ _ hpD, localValue_res _ _ hpD,
      localValue_res _ _ hpD] at h
    exact h
  have hEV (x x' : T.left) (p : RationalPoint ℂ T) (hp : p.left cp ∈ (U x).1 ⊓ (U x').1) :
      E x p = V x x' p * E x' p := by
    have h := congrArg (fun a => localValue T ((U x).1 ⊓ (U x').1) a p) (hv x x')
    simp only at h
    rw [localValue_res _ _ hp, localValue_mul, localValue_res _ _ hp] at h
    exact h
  -- charts of `M`
  have hscont : Continuous s := hs.continuous
  let a (m : M) : T.left := (s m).left cp
  have hnhds (m : M) : (chartAt (Fin n → ℂ) m).target ∩ (chartAt (Fin n → ℂ) m).symm ⁻¹'
      (s ⁻¹' {p | p.left cp ∈ (U (a m)).1}) ∈ 𝓝 (chartAt (Fin n → ℂ) m m) := by
    let e := chartAt (Fin n → ℂ) m
    have hm : m ∈ e.source := mem_chart_source _ m
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hm)) ?_
    refine (e.continuousAt_symm (e.map_source hm)).preimage_mem_nhds ?_
    rw [e.left_inv hm]
    exact hscont.continuousAt.preimage_mem_nhds
      (eventually_mem_open hT (U (a m)).1 (s m) (hxU (a m)))
  choose R hR hRsub using fun m => Metric.nhds_basis_closedBall.mem_iff.mp (hnhds m)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun m => (chartAt (Fin n → ℂ) m).source ∩
      (chartAt (Fin n → ℂ) m) ⁻¹' ball (chartAt (Fin n → ℂ) m m) (R m / 2))
    (fun m => Filter.inter_mem ((chartAt (Fin n → ℂ) m).open_source.mem_nhds
      (mem_chart_source _ m)) (((chartAt (Fin n → ℂ) m).continuousAt
        (mem_chart_source _ m)).preimage_mem_nhds (ball_mem_nhds _ (half_pos (hR m)))))
  have hcover (m : M) : ∃ c ∈ t, m ∈ (chartAt (Fin n → ℂ) c).source ∧
      chartAt (Fin n → ℂ) c m ∈ ball (chartAt (Fin n → ℂ) c c) (R c / 2) := by
    have hm : m ∈ ⋃ c ∈ t, (chartAt (Fin n → ℂ) c).source ∩
        (chartAt (Fin n → ℂ) c) ⁻¹' ball (chartAt (Fin n → ℂ) c c) (R c / 2) := by
      rw [ht]
      trivial
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, exists_prop] at hm
    exact hm
  -- the uniform exponent
  let Nm : ℕ := t.sup fun c => Finset.univ.sup fun i => Nx (a c) i
  have hNm (c : M) (hc : c ∈ t) (i : Fin (n + 1)) : Nx (a c) i ≤ Nm :=
    (Finset.le_sup (f := fun i => Nx (a c) i) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun c => Finset.univ.sup fun i => Nx (a c) i) hc)
  -- the tuples and their overlap multipliers
  let S (x : T.left) (k : Fin (n + 2)) (p : RationalPoint ℂ T) : ℂ :=
    Fin.cases (E x p ^ (Nm + 1)) (fun i => E x p * (G x i p * E x p ^ (Nm - Nx x i))) k
  have hS (c c' : M) (hc : c ∈ t) (hc' : c' ∈ t) (p : RationalPoint ℂ T)
      (hp : p.left cp ∈ (U (a c)).1) (hp' : p.left cp ∈ (U (a c')).1) (k : Fin (n + 2)) :
      S (a c) k p = V (a c) (a c') p ^ (Nm + 1) * S (a c') k p := by
    have hEV' := hEV (a c) (a c') p ⟨hp, hp'⟩
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [S, Fin.cases_zero]
      rw [hEV', mul_pow]
    · simp only [S, Fin.cases_succ]
      by_cases hW' : p.left cp ∈ W
      · rw [← hGB _ i p hp hW', ← hGB _ i p hp' hW', hEV']
        have e1 : Nx (a c) i + (Nm - Nx (a c) i) = Nm := Nat.add_sub_cancel' (hNm c hc i)
        have e2 : Nx (a c') i + (Nm - Nx (a c') i) = Nm := Nat.add_sub_cancel' (hNm c' hc' i)
        calc V (a c) (a c') p * E (a c') p *
              (localValue T W (b i) p * (V (a c) (a c') p * E (a c') p) ^ Nx (a c) i *
                (V (a c) (a c') p * E (a c') p) ^ (Nm - Nx (a c) i))
            = localValue T W (b i) p * (V (a c) (a c') p * E (a c') p) ^ (Nm + 1) := by
              rw [mul_assoc (localValue T W (b i) p), ← pow_add, e1, pow_succ]; ring
          _ = V (a c) (a c') p ^ (Nm + 1) * (E (a c') p * (localValue T W (b i) p *
                E (a c') p ^ Nx (a c') i * E (a c') p ^ (Nm - Nx (a c') i))) := by
              rw [mul_assoc (localValue T W (b i) p), ← pow_add, e2, mul_pow, pow_succ]; ring
      · have h0 : E (a c) p = 0 := by
          by_contra h
          exact hW' ((hEne _ p hp).mp h)
        have h0' : E (a c') p = 0 := by
          by_contra h
          exact hW' ((hEne _ p hp').mp h)
        rw [h0, h0', zero_mul, zero_mul, mul_zero]
  -- the data for the counting argument
  let C := { c : M // c ∈ t }
  let z (c : C) : Fin n → ℂ := chartAt (Fin n → ℂ) c.1 c.1
  let σ (c : C) (w : Fin n → ℂ) : RationalPoint ℂ T := s ((chartAt (Fin n → ℂ) c.1).symm w)
  let gg (c : C) (k : Fin (n + 2)) (w : Fin n → ℂ) : ℂ := S (a c.1) k (σ c w)
  have hball (c : C) {w : Fin n → ℂ} (hw : w ∈ closedBall (z c) (R c.1)) :
      w ∈ (chartAt (Fin n → ℂ) c.1).target ∧ (σ c w).left cp ∈ (U (a c.1)).1 :=
    hRsub c.1 hw
  have hgana (c : C) (k : Fin (n + 2)) (w : Fin n → ℂ) (hw : w ∈ closedBall (z c) (R c.1)) :
      AnalyticAt ℂ (gg c k) w := by
    obtain ⟨hwt, hwU⟩ := hball c hw
    have hE := analyticAt_localValue_comp hT s hs c.1 (f (a c.1)) hwt hwU
    refine Fin.cases ?_ (fun i => ?_) k
    · exact hE.pow _
    · have hG := analyticAt_localValue_comp hT s hs c.1 (g (a c.1) i) hwt hwU
      exact hE.mul (hG.mul (hE.pow _))
  -- a bound for the overlap multipliers
  have hbound (c c' : C) : ∃ B : ℝ, ∀ m ∈ (chartAt (Fin n → ℂ) c.1).symm '' closedBall (z c) (R c.1) ∩
      (chartAt (Fin n → ℂ) c'.1).symm '' closedBall (z c') (R c'.1 / 2),
      ‖V (a c.1) (a c'.1) (s m) ^ (Nm + 1)‖ ≤ B := by
    have hK1 : IsCompact ((chartAt (Fin n → ℂ) c.1).symm '' closedBall (z c) (R c.1)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt (Fin n → ℂ) c.1).continuousOn_symm.mono fun w hw => (hball c hw).1)
    have hK2 : IsCompact ((chartAt (Fin n → ℂ) c'.1).symm '' closedBall (z c') (R c'.1 / 2)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt (Fin n → ℂ) c'.1).continuousOn_symm.mono fun w hw =>
          (hball c' (closedBall_subset_closedBall (half_le_self (hR c'.1).le) hw)).1)
    refine (hK1.inter hK2).exists_bound_of_continuousOn ?_
    rintro m ⟨⟨w, hw, rfl⟩, ⟨w', hw', hm⟩⟩
    have hp : (s ((chartAt (Fin n → ℂ) c.1).symm w)).left cp ∈ (U (a c.1)).1 ⊓ (U (a c'.1)).1 := by
      refine ⟨(hball c hw).2, ?_⟩
      have := (hball c' (closedBall_subset_closedBall (half_le_self (hR c'.1).le) hw')).2
      rwa [show σ c' w' = s ((chartAt (Fin n → ℂ) c.1).symm w) from congrArg s hm] at this
    have hV := (contMDiffAt_of_pointEval hT _ (v (a c.1) (a c'.1)) _
      (fun p hp => localValue_of_mem _ hp) _ hp).continuousAt
    exact ((hV.pow _).comp hscont.continuousAt).continuousWithinAt
  choose Bd hBd using hbound
  let B : ℝ := ∑ q : C × C, |Bd q.1 q.2|
  have htr (c : C) (w : Fin n → ℂ) (hw : w ∈ closedBall (z c) (R c.1)) :
      ∃ c' : C, ∃ w' ∈ closedBall (z c') (R c'.1 / 2), ∃ μ : ℂ, ‖μ‖ ≤ B ∧
        ∀ k, gg c k w = μ * gg c' k w' := by
    set m := (chartAt (Fin n → ℂ) c.1).symm w with hmdef
    obtain ⟨c', hc't, hmsrc, hmball⟩ := hcover m
    have hw' : chartAt (Fin n → ℂ) c' m ∈ closedBall (z ⟨c', hc't⟩) (R c' / 2) :=
      ball_subset_closedBall hmball
    have hσ' : σ ⟨c', hc't⟩ (chartAt (Fin n → ℂ) c' m) = s m := by
      simp only [σ]
      rw [(chartAt (Fin n → ℂ) c').left_inv hmsrc]
    have hp : (s m).left cp ∈ (U (a c.1)).1 := (hball c hw).2
    have hp' : (s m).left cp ∈ (U (a c')).1 := by
      have := (hball ⟨c', hc't⟩
        (closedBall_subset_closedBall (half_le_self (hR c').le) hw')).2
      rwa [hσ'] at this
    refine ⟨⟨c', hc't⟩, _, hw', V (a c.1) (a c') (s m) ^ (Nm + 1), ?_, fun k => ?_⟩
    · have hmK : m ∈ (chartAt (Fin n → ℂ) c.1).symm '' closedBall (z c) (R c.1) ∩
          (chartAt (Fin n → ℂ) c').symm '' closedBall (z ⟨c', hc't⟩) (R c' / 2) :=
        ⟨⟨w, hw, rfl⟩, ⟨_, hw', (chartAt (Fin n → ℂ) c').left_inv hmsrc⟩⟩
      exact (hBd c ⟨c', hc't⟩ m hmK).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun q : C × C => |Bd q.1 q.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (c, ⟨c', hc't⟩))))
    · change S (a c.1) k (s m) = _ * S (a c') k (σ ⟨c', hc't⟩ (chartAt (Fin n → ℂ) c' m))
      rw [hσ']
      exact hS c.1 c' c.2 hc't (s m) hp hp' k
  obtain ⟨P, hP0, hP⟩ := exists_ne_zero_eval_ratio_eq_zero z (fun c => R c.1) (fun c => hR c.1)
    gg hgana B htr
  refine ⟨P, hP0, fun x hx => ?_⟩
  obtain ⟨c, hct, hxsrc, hxball⟩ := hcover x
  have hwx : chartAt (Fin n → ℂ) c x ∈ closedBall (z ⟨c, hct⟩) (R c) :=
    closedBall_subset_closedBall (half_le_self (hR c).le) (ball_subset_closedBall hxball)
  have hσx : σ ⟨c, hct⟩ (chartAt (Fin n → ℂ) c x) = s x := by
    simp only [σ]
    rw [(chartAt (Fin n → ℂ) c).left_inv hxsrc]
  have hxU : (s x).left cp ∈ (U (a c)).1 := by
    have := (hball ⟨c, hct⟩ hwx).2
    rwa [hσx] at this
  have hE0 : E (a c) (s x) ≠ 0 := (hEne _ _ hxU).mpr hx
  have h0 : gg ⟨c, hct⟩ 0 (chartAt (Fin n → ℂ) c x) ≠ 0 := by
    change S (a c) 0 (σ ⟨c, hct⟩ (chartAt (Fin n → ℂ) c x)) ≠ 0
    rw [hσx]
    exact pow_ne_zero _ hE0
  have h := hP ⟨c, hct⟩ _ hwx h0
  convert h using 3
  funext i
  change _ = S (a c) i.succ (σ ⟨c, hct⟩ (chartAt (Fin n → ℂ) c x)) /
    S (a c) 0 (σ ⟨c, hct⟩ (chartAt (Fin n → ℂ) c x))
  rw [hσx]
  simp only [S, Fin.cases_succ, Fin.cases_zero]
  rw [← hGB _ i _ hxU hx, ← localValue_of_mem (b i) hx]
  have e1 : Nx (a c) i + (Nm - Nx (a c) i) = Nm := Nat.add_sub_cancel' (hNm c hct i)
  rw [mul_assoc, ← pow_add, e1]
  field_simp
  ring

end Langlands.AlgebraicGeometry.PointManifold
