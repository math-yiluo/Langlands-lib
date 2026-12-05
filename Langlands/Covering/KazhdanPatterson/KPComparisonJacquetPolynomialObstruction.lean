import Langlands.Covering.KazhdanPatterson.KPComparisonJacquetNormObstruction

/-! # The Jacquet norm obstruction from annihilating polynomials -/

noncomputable section

open _root_.Polynomial

namespace Langlands.ModuleEnd

universe uV

variable {W : Type uV} [AddCommGroup W] [Module ℂ W]

/-- A nonzero polynomial annihilating an endomorphism of a nonzero complex vector space has a
root that is an eigenvalue. -/
theorem exists_eigenvector_of_aeval_eq_zero [Nontrivial W] (T : Module.End ℂ W) :
    ∀ (p : ℂ[X]), p ≠ 0 → aeval T p = 0 →
      ∃ c : ℂ, p.IsRoot c ∧ ∃ x : W, x ≠ 0 ∧ T x = c • x := by
  intro p
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ N ih =>
    intro hp0 hp
    by_cases hN : p.natDegree = 0
    · exfalso
      rw [Polynomial.eq_C_of_natDegree_eq_zero hN, aeval_C] at hp
      have hc : p.coeff 0 ≠ 0 := by
        intro h0
        apply hp0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hN, h0, map_zero]
      obtain ⟨x, hx⟩ := exists_ne (0 : W)
      have h1 := congrArg (fun L : Module.End ℂ W => L x) hp
      simp only [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
        LinearMap.zero_apply] at h1
      exact hx ((smul_eq_zero.mp h1).resolve_left hc)
    · have hdeg0 : 0 < p.degree := by
        rw [Polynomial.degree_eq_natDegree hp0]
        exact_mod_cast Nat.pos_of_ne_zero hN
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg0.ne'
      set q := p /ₘ (X - C r) with hq
      have hfac : (X - C r) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := by
        intro h
        apply hp0
        rw [← hfac, h, mul_zero]
      by_cases hqT : aeval T q = 0
      · have hlt : q.natDegree < N := by
          rw [← hdeg]
          have := Polynomial.natDegree_divByMonic p (monic_X_sub_C r)
          rw [natDegree_X_sub_C] at this
          rw [← hq] at this
          omega
        obtain ⟨c, hc, x, hx, hTx⟩ := ih q.natDegree hlt q rfl hq0 hqT
        refine ⟨c, ?_, x, hx, hTx⟩
        rw [← hfac]
        exact Polynomial.root_mul_left_of_isRoot _ hc
      · obtain ⟨y, hy⟩ : ∃ y, aeval T q y ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hqT (LinearMap.ext hcon)
        refine ⟨r, hr, aeval T q y, hy, ?_⟩
        have h1 := congrArg (fun L : Module.End ℂ W => L y) hp
        rw [← hfac, map_mul] at h1
        simp only [map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply,
          LinearMap.zero_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          Module.End.one_apply] at h1
        exact sub_eq_zero.mp h1

/-- A linear functional transforming by `a` under an endomorphism `T` turns `p(T)` into
multiplication by `p(a)`. -/
theorem linearFunctional_aeval (T : Module.End ℂ W) (f : W →ₗ[ℂ] ℂ) (a : ℂ)
    (hf : ∀ y, f (T y) = a * f y) (p : ℂ[X]) (y : W) :
    f (aeval T p y) = p.eval a * f y := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, smul_eq_mul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, eval_add, add_mul, hp, hq]
  | monomial k c hk =>
    have hpow : ∀ j : ℕ, ∀ y, f ((T ^ j) y) = a ^ j * f y := by
      intro j
      induction j with
      | zero => intro y; simp
      | succ j ihj =>
        intro y
        rw [pow_succ', Module.End.mul_apply, hf, ihj, pow_succ']
        ring
    simp only [map_mul, aeval_C, map_pow, aeval_X, Module.End.mul_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, map_smul,
      smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X, hpow]
    ring

/-- The scalar of a nonzero linear functional transforming by `a` under an endomorphism is a root
of every polynomial annihilating that endomorphism. -/
theorem isRoot_of_eigenfunctional (T : Module.End ℂ W) (p : ℂ[X]) (hp : aeval T p = 0)
    (f : W →ₗ[ℂ] ℂ) (hf0 : f ≠ 0) (a : ℂ) (hf : ∀ y, f (T y) = a * f y) : p.IsRoot a := by
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf0 (LinearMap.ext hcon)
  have h := linearFunctional_aeval T f a hf p y
  rw [hp, LinearMap.zero_apply, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hy

end Langlands.ModuleEnd

namespace Langlands.Aubert.General

universe uG uV uH

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  (U M O : Subgroup G) (hU : IsClosed (U : Set G)) (hO : IsClosed (O : Set G))
  (hMU : M ≤ Subgroup.normalizer U) (hMO : M ≤ Subgroup.normalizer O)
  (g : G) (hc : ∀ m ∈ M, m * g = g * m)
  (hBasis : Jacquet.HasOppositeIwahoriContractionBasis U M O g)
  (hδ : ∀ m : M,
    HaarModulus.closedRestrictCharacter U hU M hMU m *
      HaarModulus.closedRestrictCharacter O hO M hMO m = 1)

set_option quotPrecheck false

local notation "rU" => normalizedJacquetFunctor U M hU hMU
local notation "rO" => normalizedJacquetFunctor O M hO hMO

include hc hBasis hδ in
/-- **Opposite Jacquet obstruction from annihilating polynomials.** Suppose a nonzero polynomial
`p` annihilates the action of `m` on the nonzero normalized `U`-Jacquet module of an admissible
`A`, and a polynomial `p'` annihilates the action of `m'` on a representation `X` identified with
the normalized `O`-Jacquet module, the identification carrying `m` to `m'`. If every root `c` of
`p` and every root `c'` of `p'` satisfy `‖c‖⁻¹ < ‖c'‖`, then `A` has no invariant positive form. -/
theorem not_isUnitarizable_of_oppositeJacquet_polynomial_norms
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsAdmissible)
    (m : M) {H : Type uH} [Group H] [TopologicalSpace H]
    (X : SmoothRep.{0, uH, uV} ℂ H) (m' : H) (e : (rO).obj A ≃ₗ[ℂ] X)
    (he : ∀ y, e (((rO).obj A).representation m y) = X.representation m' (e y))
    [Nontrivial ((rU).obj A)] (p p' : ℂ[X]) (hp0 : p ≠ 0)
    (hp : aeval (((rU).obj A).representation m) p = 0)
    (hp' : aeval (X.representation m') p' = 0)
    (hgap : ∀ c c' : ℂ, p.IsRoot c → p'.IsRoot c' → ‖c‖⁻¹ < ‖c'‖) :
    ¬ IsUnitarizable A.representation := by
  rintro ⟨b⟩
  obtain ⟨c, hc', x, hx, hix⟩ :=
    Langlands.ModuleEnd.exists_eigenvector_of_aeval_eq_zero _ p hp0 hp
  have hci : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hix
    apply hx
    have h' := congrArg (fun y => ((rU).obj A).representation m⁻¹ y) hix
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at h'
  obtain ⟨f, hf, hfm⟩ := exists_oppositeJacquet_eigenfunctional
    U M O hU hO hMU hMO g hc hBasis hδ A hA b m (Units.mk0 c hci) x hx hix
  let F := f.comp e.symm.toLinearMap
  have hF : F ≠ 0 := by
    intro h
    apply hf
    ext y
    have hy := congrArg (fun l : X →ₗ[ℂ] ℂ => l (e y)) h
    simpa [F] using hy
  have hFm (y : X) :
      F (X.representation m' y) = (starRingEnd ℂ c)⁻¹ * F y := by
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← he z]
    simpa [F] using hfm z
  have hroot := Langlands.ModuleEnd.isRoot_of_eigenfunctional (X.representation m') p' hp' F hF
    _ hFm
  have hg := hgap c _ hc' hroot
  rw [norm_inv, Complex.norm_conj] at hg
  exact (lt_irrefl _) hg

end Langlands.Aubert.General

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open Aubert.General

/-- Every root of `p` has the centered norm `reducibilityComparisonCenteredNorm k a b` of the last
label of some comparison shuffle. -/
def IsComparisonLastLabelPolynomial (k : ℕ) (a b : ℝ) (p : ℂ[X]) : Prop :=
  ∀ c, p.IsRoot c → ∃ q : Equiv.Perm (Fin (k + 2)), IsReducibilityComparisonShuffle q ∧
    ‖c‖ = reducibilityComparisonCenteredNorm k a b
      (reducibilityComparisonWord k a (q (Fin.last (k + 1))))

/-- Every root of `p` has the centered norm `reducibilityComparisonCenteredNorm k a b` of the first
label of some permutation of the comparison word. -/
def IsComparisonFirstLabelPolynomial (k : ℕ) (a b : ℝ) (p : ℂ[X]) : Prop :=
  ∀ c, p.IsRoot c → ∃ q : Equiv.Perm (Fin (k + 2)),
    ‖c‖ = reducibilityComparisonCenteredNorm k a b (reducibilityComparisonWord k a (q 0))

universe u v
attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : GeneralLinear.BlockShape r)

/-- **The comparison obstruction from annihilating polynomials.** For a positive integer `k`,
`k < a < k + 1` and `0 < b < 1`, suppose a nonzero polynomial whose roots have the centered norms
of the last labels of comparison shuffles annihilates the action of `z` on the nonzero normalized
Jacquet module of `π` along `B`, and a polynomial whose roots have the centered norms of the first
labels of permutations annihilates the action of the block-reversed element on the normalized
Jacquet module along the reversed shape. Then the admissible `π` is not unitarizable. -/
theorem kp_not_isUnitarizable_of_comparisonJacquetPolynomials
    {k : ℕ} {a b : ℝ} (hk : 0 < k) (ha : (k : ℝ) < a) (ha' : a < (k : ℝ) + 1)
    (hb : 0 < b) (hb' : b < 1)
    (w : σ.Extension) (hw : projection σ w = B.reverseMatrix F)
    (g : σ.Extension) (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    let U := kpParabolicTriple σ D hn B
    let O := kpOppositeParabolicTriple σ D hn B
    let X := ((kpNormalizedJacquet σ D hn ε B).obj π).obj
    let Y := ((kpNormalizedJacquet σ D hn ε B.reverse).obj π).obj
    (∀ m ∈ U.M, m * g = g * m) →
    Jacquet.HasOppositeIwahoriContractionBasis U.U U.M O.U g →
    π.obj.IsAdmissible → Nontrivial X →
    ∀ (z : leviPreimage B σ) (p p' : ℂ[X]), p ≠ 0 →
      aeval (X.representation z) p = 0 →
      aeval (Y.representation (kpReverseLeviEquiv σ B w hw D z)) p' = 0 →
      IsComparisonLastLabelPolynomial k a b p →
      IsComparisonFirstLabelPolynomial k a b p' →
      ¬ IsUnitarizable π.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro U O X Y hcentral hBasis hAdm hX z p p' hp0 hp hp' hlast hfirst
  let e := SmoothRep.equivOfIso (kpOppositeNormalizedJacquetReversalIso σ B w hw D hn ε π).symm
  let m' := kpReverseLeviEquiv σ B w hw D z
  have : Nontrivial ((normalizedJacquetFunctor U.U U.M U.closed_U U.normalizes).obj π.obj) := hX
  have hr (m : U.M) : U.modulus m * O.modulus m = 1 :=
    kpParabolicModulus_mul_opposite σ D hn B m
  apply not_isUnitarizable_of_oppositeJacquet_polynomial_norms U.U U.M O.U
    U.closed_U O.closed_U U.normalizes O.normalizes g hcentral hBasis hr π.obj hAdm z Y m'
    e.toLinearEquiv (fun y => e.toIntertwiningMap.isIntertwining _ _ z y) p p' hp0 hp hp'
  intro c c' hc hc'
  obtain ⟨q, hq, hi⟩ := hlast c hc
  obtain ⟨q', hj⟩ := hfirst c' hc'
  rw [hi, hj]
  exact inv_last_norm_lt_first_norm hk ha ha' hb hb' (q := q') hq

end Langlands.KazhdanPatterson
