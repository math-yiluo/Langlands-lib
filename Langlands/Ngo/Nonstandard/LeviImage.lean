import Langlands.Ngo.Nonstandard.JetCodimension
import Langlands.AlgebraicGeometry.SchemeCodimension
import WeilConjectures.RingTheory.FiniteTypeDomainDimensionTrdeg

/-! # The codimension estimate from smaller affine section spaces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v w z
open AlgebraicGeometry CategoryTheory Order Module
open Langlands.AlgebraicGeometry
open scoped ENat

namespace Langlands.Ngo.Nonstandard
namespace LeviImage

variable {k σ : Type u} [Field k] [Fintype σ]

/-- An affine parametrization whose source dimension falls short of the
ambient dimension by at least `d`. Allow coefficients over algebraic
extensions and points satisfying all equations of the image. -/
def Parametrized (d : ℕ) (x : Spec (.of (MvPolynomial σ k))) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Algebra.IsAlgebraic k K)
    (τ : Type u) (_ : Fintype τ) (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ K),
    d + Fintype.card τ ≤ Fintype.card σ ∧ RingHom.ker f ≤ x.asIdeal

theorem Parametrized.of_image {d : ℕ} {K τ : Type u} [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [Fintype τ] (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ K)
    (gap : d + Fintype.card τ ≤ Fintype.card σ) (z : Spec (.of (MvPolynomial τ K))) :
    Parametrized d (Spec.map (CommRingCat.ofHom f.toRingHom) z) := by
  refine ⟨K, inferInstance, inferInstance, inferInstance, τ, inferInstance, f, gap, ?_⟩
  intro a ha
  change f a ∈ z.asIdeal
  rw [show f a = 0 from ha]
  exact Ideal.zero_mem _

/-- A bound on the transcendence degree of the parameter algebra controls
all points satisfying the relations among the coordinate polynomials. -/
theorem coheight_of_relations {R : Type u} [CommRing R] [Algebra k R] [IsDomain R]
    (f : MvPolynomial σ k →ₐ[k] R) {d t : ℕ} (ht : Algebra.trdeg k R ≤ t)
    (gap : d + t ≤ Fintype.card σ) {x : Spec (.of (MvPolynomial σ k))}
    (hx : RingHom.ker f ≤ x.asIdeal) : (d : ℕ∞) ≤ coheight x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  obtain ⟨r, hr, -⟩ := finiteType_domain_ringKrullDim_eq_trdeg (k := k) (S := MvPolynomial σ k ⧸ P)
  have htr := Algebra.trdeg_eq_of_ringKrullDim_eq k (MvPolynomial σ k ⧸ P) hr
  have hle : (r : Cardinal) ≤ t := htr.symm.trans_le
    ((trdeg_le_of_injective (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f)).trans ht)
  have hrt : r ≤ t := by exact_mod_cast hle
  have he := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k P
  rw [hr, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, ENat.card_eq_coe_fintype_card, ← WithBot.coe_natCast, ← WithBot.coe_add,
    WithBot.coe_eq_coe] at he
  rw [← idealHeight_eq_coheight]
  refine le_trans ?_ (Ideal.height_mono hx)
  apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top r)).mp
  rw [he]
  exact_mod_cast (Nat.add_le_add_left hrt d).trans gap

theorem Parametrized.bound {d : ℕ} {x : Spec (.of (MvPolynomial σ k))}
    (h : Parametrized d x) : (d : ℕ∞) ≤ coheight x := by
  obtain ⟨K, _, _, _, τ, _, f, gap, hx⟩ := h
  refine coheight_of_relations f ?_ gap hx
  rw [← trdeg_add_eq k K (A := MvPolynomial τ K), trdeg_eq_zero, zero_add,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype]

/-- A pointwise covering suffices, without closedness or a common
coefficient extension for the parametrizations. -/
theorem codim {d : ℕ} {S : Set (Spec (.of (MvPolynomial σ k)))}
    (cover : ∀ x ∈ S, Parametrized d x) : (d : ℕ∞) ≤ schemeCodim S :=
  le_iInf₂ fun x hx => (cover x hx).bound

variable {I : Type v} [Finite I] {M : Type w} {N : Type z} [AddCommGroup M] [AddCommGroup N]

/-- The complement of a proper subsystem stable under negation contains
both a missing root and its distinct opposite. -/
theorem root_gap (P : RootDatum I M N) (S : Set I) (proper : S ≠ Set.univ)
    (stable : ∀ i ∈ S, P.reflectionPerm i i ∈ S) : Nat.card S + 2 ≤ Nat.card I := by
  classical
  let := Fintype.ofFinite I
  let := P.indexNeg
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem _).mp proper
  have hn : -i ∉ S := fun h => hi (neg_neg i ▸ show - -i ∈ S from stable (-i) h)
  have h : 1 < Fintype.card {i // i ∉ S} := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    exact ⟨⟨⟨i, hi⟩, ⟨-i, hn⟩, fun he => P.ne_neg i (congrArg Subtype.val he)⟩⟩
  rw [Fintype.card_subtype_compl (fun i => i ∈ S)] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card {i // i ∈ S} + 2 ≤ Fintype.card I
  omega

/-- In the two Hitchin dimension formulas the equal-rank terms cancel.
Omitting at least one pair of opposite roots costs at least `deg D`. -/
theorem dimension_gap {d a m r g : ℕ} {roots subroots : ℕ}
    (hroot : subroots + 2 ≤ roots)
    (ha : 2 * (a : ℤ) = roots * (d : ℤ) + 2 * r * (1 - (g : ℤ) + d))
    (hm : 2 * (m : ℤ) = subroots * (d : ℤ) + 2 * r * (1 - (g : ℤ) + d)) :
    d + m ≤ a := by
  have h : ((subroots : ℤ) + 2) * d ≤ (roots : ℤ) * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hroot) (by positivity)
  rw [add_mul] at h
  omega

theorem Parametrized.of_subsystem {d r g : ℕ} (P : RootDatum I M N)
    (S : Set I) (proper : S ≠ Set.univ) (stable : ∀ i ∈ S, P.reflectionPerm i i ∈ S)
    {K τ : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [Fintype τ]
    (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ K)
    (ha : 2 * (Fintype.card σ : ℤ) = Nat.card I * (d : ℤ) + 2 * r * (1 - (g : ℤ) + d))
    (hm : 2 * (Fintype.card τ : ℤ) = Nat.card S * (d : ℤ) + 2 * r * (1 - (g : ℤ) + d))
    (z : Spec (.of (MvPolynomial τ K))) :
    Parametrized d (Spec.map (CommRingCat.ofHom f.toRingHom) z) :=
  .of_image f (dimension_gap (root_gap P S proper stable) ha hm) z

end LeviImage
end Langlands.Ngo.Nonstandard
