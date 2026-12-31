import Langlands.Ngo.Nonstandard.CameralJetFiber
import Langlands.AnthropicFLT.Theorems.Thm_Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Codimension and geometric points of a prescribed jet fibre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory Module MvPolynomial
open scoped ENat Classical

namespace Langlands.Ngo.Nonstandard
namespace LinearJetFiber
attribute [local instance] addV modV finV addW modW
variable {k : Type u} [Field k] (J : LinearJetFiber k)

/-- A linear form in the ambient variables translated by the chosen lift. -/
def translated (l : J.V →ₗ[k] k) : MvPolynomial J.σ k :=
  ∑ j, (X j - C (J.basis.repr J.origin j)) * C (l (J.basis j))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem aeval_translated (l : J.V →ₗ[k] k) :
    aeval J.coordinate (J.translated l) = ∑ i, X i * C (l (J.direction i)) := by
  simp only [translated, map_sum, map_mul, map_sub, aeval_X, aeval_C, coordinate,
    MvPolynomial.algebraMap_eq, add_sub_cancel_left, Finset.sum_mul, mul_assoc]
  simp only [← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (fun t => X i * t)
  have he : ∑ j, J.basis.repr (J.direction i : J.V) j * l (J.basis j) = l (J.direction i) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg l (J.basis.sum_repr (J.direction i : J.V))
  rw [← he]
  simp only [map_sum]

/-- Every free coordinate on the fibre is the restriction of an affine
linear polynomial on the ambient space. -/
theorem coordinate_surjective : Function.Surjective (aeval (R := k) J.coordinate) := by
  obtain ⟨g, hg⟩ := (LinearMap.ker J.ev).subtype.exists_leftInverse_of_injective
    (LinearMap.ker J.ev).ker_subtype
  let f := aeval (R := k) fun i => J.translated ((J.direction.coord i).comp g)
  have hi : (aeval J.coordinate).comp f = AlgHom.id k (MvPolynomial J.ι k) := by
    ext i
    have he (j : J.ι) : g (J.direction j : J.V) = J.direction j :=
      DFunLike.congr_fun hg (J.direction j)
    rw [AlgHom.comp_apply, show f (X i) = _ from aeval_X _ _, aeval_translated]
    simp [LinearMap.comp_apply, he, Basis.coord_apply, Finsupp.single_apply]
  exact fun p => ⟨f p, DFunLike.congr_fun hi p⟩

/-- The image of the zero prime of the polynomial ring of free parameters. -/
def generic : Spec (.of (MvPolynomial J.σ k)) :=
  ⟨RingHom.ker (aeval (R := k) J.coordinate).toRingHom, RingHom.ker_isPrime _⟩

theorem coheight_generic : Order.coheight J.generic = (finrank k J.W : ℕ∞) := by
  let F := (aeval (R := k) J.coordinate).toRingHom
  have : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
  have h := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k (RingHom.ker F)
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := F) J.coordinate_surjective),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, zero_add, ← WithBot.coe_add, WithBot.coe_eq_coe,
    ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card,
    ← finrank_eq_card_basis J.direction, ← finrank_eq_card_basis J.basis] at h
  have e := J.ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr J.onto, finrank_top] at e
  rw [← e, Nat.cast_add] at h
  rw [← idealHeight_eq_coheight]
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h.le |>.antisymm
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h.ge)

/-- Realize the generic point by a vector over an algebraically closed
extension, with its prescribed linear restriction equation. -/
theorem generic_vector :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (v : TensorProduct k K J.V),
      J.ev.baseChange K v = TensorProduct.tmul k (1 : K) J.value ∧
      J.vector v (IsLocalRing.closedPoint K) = J.generic := by
  let A := MvPolynomial J.ι k
  let K := AlgebraicClosure (FractionRing A)
  let g := (algebraMap (FractionRing A) K).comp (algebraMap A (FractionRing A))
  let : Algebra k K := (g.comp (algebraMap k A)).toAlgebra
  let f : A →ₐ[k] K := { g with commutes' := fun _ => rfl }
  have hf : Function.Injective f :=
    (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A (FractionRing A))
  refine ⟨K, inferInstance, inferInstance, inferInstance, J.parametrize (f ∘ X), J.prescribed _, ?_⟩
  rw [← map_apply, ← aeval_unique f]
  apply PrimeSpectrum.ext
  ext a
  change f (aeval J.coordinate a) ∈ (IsLocalRing.closedPoint K).asIdeal ↔
    aeval J.coordinate a = 0
  rw [Ideal.eq_bot_of_prime (IsLocalRing.closedPoint K).asIdeal, Ideal.mem_bot, ← map_zero f]
  exact hf.eq_iff

variable (O : (Spec (.of (MvPolynomial J.σ k))).Opens)

/-- A basic neighbourhood of the generic point contains the image of
an algebraic-closure-valued free parameter. -/
theorem exists_parameter (h : J.generic ∈ O) :
    ∃ x : J.ι → AlgebraicClosure k, Set.range (J.vector (J.parametrize x)).base ⊆ O := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h O.isOpen
  have hn : aeval (R := k) J.coordinate f ≠ 0 := hf
  let K := AlgebraicClosure k
  have ex : ∃ x : J.ι → K, aeval x (aeval J.coordinate f) ≠ 0 := by
    by_contra! he
    apply hn
    apply MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective
    apply MvPolynomial.funext
    intro x
    rw [MvPolynomial.eval_map, map_zero, map_zero]
    exact he x
  obtain ⟨x, hx⟩ := ex
  refine ⟨x, ?_⟩
  rw [← map_apply]
  rintro _ ⟨p, rfl⟩
  apply sub
  change aeval x (aeval J.coordinate f) ∉ p.asIdeal
  rw [show p.asIdeal = ⊥ from Ideal.eq_bot_of_prime p.asIdeal]
  exact hx

theorem meets_of_generic (h : J.generic ∈ O) : J.Meets O := by
  obtain ⟨x, hx⟩ := J.exists_parameter O h
  exact ⟨AlgebraicClosure k, inferInstance, inferInstance, inferInstance, J.parametrize x,
    J.prescribed x, hx⟩

end LinearJetFiber

namespace CameralJetCoordinates
attribute [local instance] finite add mod finV LinearJetFiber.addV LinearJetFiber.modV
  LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW
variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {C : Over X.left} {n N : ℕ}
    (J : CameralJetCoordinates X C n N) (h : Function.Surjective J.ev) (w₀ : J.Index → k)
    (O : (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))).Opens)

/-- Codimension of the generic point with all `n` jets prescribed. -/
theorem coheight_fiber : Order.coheight (J.fiber h w₀).generic =
    ((n * Fintype.card (J.ι × Fin N) : ℕ) : ℕ∞) := by
  rw [LinearJetFiber.coheight_generic]
  change (finrank k (Fin n × (J.ι × Fin N) → k) : ℕ∞) = _
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

/-- To obtain one geometric section it suffices to exclude an obstruction
at the generic point of the prescribed fibre. -/
theorem hasSection_of_generic (hg : (J.fiber h w₀).generic ∈ O) : J.HasSection h w₀ O := by
  obtain ⟨x, hx⟩ := (J.fiber h w₀).exists_parameter O hg
  let v := (J.fiber h w₀).parametrize x
  refine ⟨J.sections v, (J.prescribed_iff w₀ v).mp ((J.fiber h w₀).prescribed x), ?_⟩
  rw [Equiv.symm_apply_apply]
  exact hx

end CameralJetCoordinates
end Langlands.Ngo.Nonstandard
