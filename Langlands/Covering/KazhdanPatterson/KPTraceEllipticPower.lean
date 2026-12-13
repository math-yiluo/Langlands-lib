import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.JacquetLanglands.RegularCentralizerPolynomial

/-! # Fibers of the power map on regular elliptic conjugacy classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open JacquetLanglands BaseChange _root_.Polynomial
open GeneralLinear (scalar scalarEmbedding)
open scoped Classical

variable {F : Type*} [Field F] {r n : ℕ} [NeZero n]

private theorem rank_pos_of_elliptic {g : GeneralLinear r F} (hg : IsRegularElliptic g) : 0 < r := by
  have h := natDegree_pos_iff_degree_pos.mpr (_root_.Polynomial.degree_pos_of_irreducible hg.2)
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h

/-- The torsion killed by `n` in an elliptic centralizer is already scalar if the
base field contains a primitive `n`-th root. -/
theorem exists_scalar_of_elliptic_centralizer_pow_eq_one (hζ : (primitiveRoots n F).Nonempty)
    {g z : GeneralLinear r F} (hg : IsRegularElliptic g) (hc : Commute z g) (hz : z ^ n = 1) :
    ∃ a : rootsOfUnity n F, scalar a.val = z := by
  have : Nonempty (Fin r) := ⟨⟨0, rank_pos_of_elliptic hg⟩⟩
  let p := g.val.charpoly
  have : Fact (Irreducible p) := ⟨hg.2⟩
  let f : AdjoinRoot p →+* Matrix (Fin r) (Fin r) F :=
    Ideal.Quotient.lift (Ideal.span {p}) (aeval g.val).toRingHom (by
      intro q hq
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hq
      change aeval g.val (g.val.charpoly * b) = 0
      rw [map_mul, Matrix.aeval_self_charpoly, zero_mul])
  have he (q : F[X]) : f (AdjoinRoot.mk p q) = aeval g.val q := rfl
  obtain ⟨q, hq⟩ := exists_aeval_eq_of_commute_regularElliptic g hg z.val (congrArg Units.val hc.eq)
  have hqn : AdjoinRoot.mk p q ^ n = 1 := by
    apply f.injective
    rw [map_pow, he, hq, ← Units.val_pow_eq_pow_val, hz, Units.val_one, map_one]
  obtain ⟨ζ, hζ⟩ := hζ
  have hu := isPrimitiveRoot_of_mem_primitiveRoots hζ
  let i := (AdjoinRoot.mk p).comp (_root_.Polynomial.C : F →+* F[X])
  obtain ⟨j, _, hj⟩ := (hu.map_of_injective i.injective).eq_pow_of_pow_eq_one hqn
  rw [← map_pow] at hj
  let a := (hu.isUnit (NeZero.ne n)).unit ^ j
  have ha : a.val = ζ ^ j := by simp [a]
  have han : a ∈ rootsOfUnity n F := by
    rw [mem_rootsOfUnity']
    rw [ha, pow_right_comm, hu.pow_eq_one, one_pow]
  refine ⟨⟨a, han⟩, Units.ext ?_⟩
  change Matrix.scalar (Fin r) a.val = z.val
  rw [ha, ← hq, ← he, ← hj]
  exact (aeval_C (x := g.val) (ζ ^ j)).symm

omit [NeZero n] in
private theorem commute_of_same_regular_power {x y : GeneralLinear r F}
    (hx : IsRegularSemisimple (x ^ n)) (hy : y ^ n = x ^ n) : Commute y x := by
  have hm : y ∈ glCentralizer (x ^ n) := by
    rw [← hy, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Commute.refl y).pow_right n
  rw [glCentralizer_pow_of_regular hx, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff] at hm
  exact hm

variable (hζ : (primitiveRoots n F).Nonempty) (x : GeneralLinear r F)
  (hx : IsRegularElliptic (x ^ n))

include hζ hx in
theorem exists_scalar_mul_of_same_elliptic_power {y : GeneralLinear r F} (hy : y ^ n = x ^ n) :
    ∃ a : rootsOfUnity n F, scalar a.val * x = y := by
  have h := commute_of_same_regular_power hx.1 hy
  have hc : Commute (y / x) (x ^ n) := by
    rw [div_eq_mul_inv]
    exact (h.mul_left (Commute.refl x).inv_left).pow_right n
  have he : (y / x) ^ n = 1 := by rw [h.div_pow, hy, div_self']
  obtain ⟨a, ha⟩ := exists_scalar_of_elliptic_centralizer_pow_eq_one hζ hx hc he
  exact ⟨a, by rw [ha, div_mul_cancel]⟩

/-- Classes having an `n`-th power conjugate to `g`. -/
def powerClassFiber (n : ℕ) (g : GeneralLinear r F) :=
  {c : ConjClasses (GeneralLinear r F) //
    ∃ y : GeneralLinear r F, ConjClasses.mk y = c ∧ IsConj (y ^ n) g}

omit [NeZero n] in
private theorem pow_root_scalar_mul (a : rootsOfUnity n F) : (scalar a.val * x) ^ n = x ^ n := by
  have h : Commute (scalar a.val) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [h.mul_pow, ← map_pow, (mem_rootsOfUnity ..).mp a.property, map_one, one_mul]

/-- The classes of scalar translates by roots of unity belong to the same power fiber. -/
def rootScalarClass (a : rootsOfUnity n F) : powerClassFiber n (x ^ n) :=
  ⟨ConjClasses.mk (scalar a.val * x), _, rfl, by rw [pow_root_scalar_mul]⟩

omit [NeZero n] in
include hx in
theorem rootScalarClass_injective : Function.Injective (rootScalarClass (n := n) x) := by
  intro a b hab
  have he : ConjClasses.mk (scalar a.val * x) = ConjClasses.mk (scalar b.val * x) :=
    congrArg Subtype.val hab
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  have hup := congrArg (fun z => z ^ n) hu
  rw [conj_pow, pow_root_scalar_mul, pow_root_scalar_mul] at hup
  have hm : u ∈ glCentralizer (x ^ n) := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact mul_inv_eq_iff_eq_mul.mp hup
  rw [glCentralizer_pow_of_regular hx.1, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff] at hm
  have hc : Commute u (scalar a.val * x) :=
    (show Commute (scalar a.val) u from Matrix.GeneralLinearGroup.scalar_commute _ _).symm.mul_right hm
  rw [hc.eq, mul_inv_cancel_right] at hu
  exact Subtype.ext ((scalarEmbedding (rank_pos_of_elliptic hx)).injective (mul_right_cancel hu))

include hx hζ in
theorem rootScalarClass_surjective : Function.Surjective (rootScalarClass (n := n) x) := by
  rintro ⟨c, y, rfl, hy⟩
  obtain ⟨u, hu⟩ := isConj_iff.mp hy
  obtain ⟨a, ha⟩ := exists_scalar_mul_of_same_elliptic_power hζ x hx
    (y := u * y * u⁻¹) (by rw [conj_pow, hu])
  refine ⟨a, Subtype.ext ?_⟩
  change ConjClasses.mk (scalar a.val * x) = ConjClasses.mk y
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, ha.symm⟩)).symm

/-- Above a regular elliptic power, the conjugacy classes of roots are indexed by `μₙ`. -/
def ellipticPowerClassEquiv (hζ : (primitiveRoots n F).Nonempty) (x : GeneralLinear r F)
    (hx : IsRegularElliptic (x ^ n)) : rootsOfUnity n F ≃ powerClassFiber n (x ^ n) :=
  Equiv.ofBijective _ ⟨rootScalarClass_injective x hx, rootScalarClass_surjective hζ x hx⟩

include hx hζ in
theorem card_powerClassFiber : Nat.card (powerClassFiber n (x ^ n)) = n := by
  rw [← Nat.card_congr (ellipticPowerClassEquiv hζ x hx)]
  obtain ⟨ζ, hζ⟩ := hζ
  exact (isPrimitiveRoot_of_mem_primitiveRoots hζ).card_rootsOfUnity

end Langlands.KazhdanPatterson
