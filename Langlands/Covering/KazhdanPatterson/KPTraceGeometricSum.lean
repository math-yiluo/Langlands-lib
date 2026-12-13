import Langlands.Covering.KazhdanPatterson.KPTraceClassParameters
import Langlands.Covering.KazhdanPatterson.KPEllipticStarScalarProof

/-! # Regrouping geometric sums by the regular elliptic power class -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open JacquetLanglands

variable {K : Type} [Field K] {n r : ℕ} {c : ℤ}

open private EllipticStar.diagonalize EllipticStar.irreducible_diag from
  Langlands.Covering.KazhdanPatterson.KPEllipticStarScalarProof

/-- Over characteristic zero a root of a regular elliptic power is regular elliptic. -/
theorem kpTrace_elliptic_of_power [CharZero K] (x : GeneralLinear r K)
    (hx : IsRegularElliptic (x ^ n)) : IsRegularElliptic x := by
  have hr := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hx.2)
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hr
  obtain ⟨h, d, hd, _⟩ := EllipticStar.diagonalize x hx
  have hi := EllipticStar.irreducible_diag x hx h d hd ⟨0, hr⟩
  exact ⟨hi.separable, hi⟩

/-- Linear classes above one power class. -/
def kpTraceRoots (X : kpTracePowerClasses K n r) :=
  {D : ConjClasses (GeneralLinear r K) // ∃ y : GeneralLinear r K,
    ConjClasses.mk y = D ∧ ConjClasses.mk (y ^ n) = X.val}

/-- Forget the power class, keeping the class of its root. -/
def kpTraceRootIndex (z : Σ X : kpTracePowerClasses K n r, kpTraceRoots X) :
    ConjClasses (GeneralLinear r K) := z.2.val

theorem kpTraceRootIndex_injective : Function.Injective (kpTraceRootIndex (K := K) (n := n) (r := r)) := by
  rintro ⟨X, D⟩ ⟨Y, E⟩ he
  change D.val = E.val at he
  obtain ⟨x, hx, hx'⟩ := D.property
  obtain ⟨y, hy, hy'⟩ := E.property
  have hxy := ConjClasses.mk_eq_mk_iff_isConj.mp (hx.trans (he.trans hy.symm))
  have heq : X = Y := Subtype.ext (hx'.symm.trans
    ((ConjClasses.mk_eq_mk_iff_isConj.mpr (hxy.pow n)).trans hy'))
  subst Y
  exact congrArg (Sigma.mk X) (Subtype.ext he : D = E)

theorem kpTraceRootIndex_mem (x : GeneralLinear r K) (hx : IsRegularElliptic (x ^ n)) :
    ConjClasses.mk x ∈ Set.range (kpTraceRootIndex (K := K) (n := n) (r := r)) :=
  ⟨⟨⟨_, x, hx, rfl⟩, ⟨_, x, rfl, rfl⟩⟩, rfl⟩

theorem kpTraceRoots.exists_rep (X : kpTracePowerClasses K n r) (D : kpTraceRoots X) :
    ∃ x : GeneralLinear r K, ConjClasses.mk x = D.val ∧ ConjClasses.mk (x ^ n) = X.val ∧
      IsRegularElliptic (x ^ n) := by
  obtain ⟨x, hx, he⟩ := D.property
  obtain ⟨y, hy, hy'⟩ := X.property
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (he.trans hy'.symm))
  refine ⟨x, hx, he, ?_⟩
  have h := (JacquetLanglands.isRegularElliptic_conj_iff u⁻¹ (x ^ n))
  rw [inv_inv, hu] at h
  exact h.mp hy

/-- Compare the two class sums by matching the sum over scalar cosets with the
sum over root classes above each regular elliptic power. -/
theorem kpTrace_geometric_sum (f g : ConjClasses (GeneralLinear r K) → ℂ)
    (hf : Summable f) (hg : Summable g)
    (hs : Function.support f ⊆ Set.range (kpTraceRootIndex (K := K) (n := n) (r := r)))
    (ht : Function.support g ⊆ Set.range (kpTraceClassOfParameter (K := K) (n := n) (r := r) (c := c)))
    (hm : ∀ X : kpTracePowerClasses K n r,
      ∑' a : kpTraceScalarClasses K n r c, g (kpTraceClassOfParameter (a, X)) =
        ∑' D : kpTraceRoots X, f D.val) :
    ∑' i, g i = ∑' i, f i := by
  let e := (Equiv.prodComm (kpTracePowerClasses K n r) (kpTraceScalarClasses K n r c))
  let j := kpTraceClassOfParameter ∘ e
  have hj : Function.Injective j := kpTraceClassOfParameter_injective.comp e.injective
  have hj' : Function.support g ⊆ Set.range j := by
    intro z hz
    obtain ⟨p, rfl⟩ := ht hz
    exact ⟨e.symm p, by simp only [j, Function.comp_apply, Equiv.apply_symm_apply]⟩
  rw [← hj.tsum_eq hj', ← kpTraceRootIndex_injective.tsum_eq hs]
  have hf' : Summable (fun z => f (kpTraceRootIndex (n := n) z)) :=
    hf.comp_injective kpTraceRootIndex_injective
  exact (hg.comp_injective hj).tsum_prod.trans ((tsum_congr hm).trans hf'.tsum_sigma.symm)

theorem kpTraceRoots.tsum_const [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (X : kpTracePowerClasses K n r) (f : ConjClasses (GeneralLinear r K) → ℂ) (b : ℂ)
    (hb : ∀ D : kpTraceRoots X, f D.val = b) :
    ∑' D : kpTraceRoots X, f D.val = n * b := by
  have hcard : Nat.card (kpTraceRoots X) = n := X.card_roots hζ
  let : Finite (kpTraceRoots X) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact NeZero.ne n)
  let := Fintype.ofFinite (kpTraceRoots X)
  rw [tsum_congr hb, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcard, nsmul_eq_mul]

end Langlands.KazhdanPatterson
