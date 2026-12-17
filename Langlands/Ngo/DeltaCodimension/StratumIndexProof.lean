import Langlands.Ngo.DeltaCodimension.StratumJets
import Langlands.Ngo.DeltaCodimension.CartanActionProof
import Langlands.Ngo.DeltaCodimension.CartanCoordinatesProof
import Langlands.Algebra.RootValuation.TwistedBasisProof
import Langlands.Algebra.RootValuation.TwistedJacobianProof
import Langlands.Algebra.RootValuation.TwistedPolynomialProof

/-! # The index and root orders on a nonempty stratum -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet
open scoped ENat TensorProduct

/-- If a positive multiple of an extended order is finite, division recovers the order. -/
private theorem exact_order_quotient {d s : ℕ} {t : ℕ∞} (hd : 0 < d) (h : d • t = ↑s) :
    d * (s / d) = s ∧ t = ↑(s / d) := by
  rw [nsmul_eq_mul] at h
  cases t with
  | top =>
    rw [ENat.mul_top (Nat.cast_ne_zero.mpr hd.ne')] at h
    exact (ENat.natCast_ne_top _ h.symm).elim
  | coe a =>
    rw [← Nat.cast_mul, ENat.natCast_inj] at h
    subst s
    rw [Nat.mul_div_cancel_left a hd]
    exact ⟨rfl, rfl⟩

/-- Opposite roots give distinct summands with equal orders. -/
private theorem twice_order_le_sum {k ι X Y : Type*} [Field k] [Fintype ι]
    [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
    {W : Local.toralLie k X ≃ₗ[k] Local.toralLie k X} {ζ : k} {m : ι → ℕ}
    {y : ℕ → Local.toralLie k X} (hy : y ∈ cartanStratum (rootForm k P) W ζ m) (i : ι) :
    2 * m i ≤ ∑ r, m r := by
  classical
  let j := P.reflectionPerm i i
  have hij : i ≠ j := P.ne_neg i
  have hneg (r : ℕ) : rootForm k P j (y r) = -rootForm k P i (y r) := by
    rw [rootForm, rootForm, show P.root j = -P.root i from P.root_eq_neg_iff.mpr rfl,
      TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply]
  have heq : m j = m i := by
    apply le_antisymm
    · by_contra! h
      have hz := (hy.2 j).1 _ h
      rw [hneg, neg_eq_zero] at hz
      exact (hy.2 i).2 hz
    · by_contra! h
      apply (hy.2 j).2
      rw [hneg, (hy.2 i).1 _ h, neg_zero]
  calc
    2 * m i = ∑ r ∈ ({i, j} : Finset ι), m r := by rw [Finset.sum_pair hij, heq, two_mul]
    _ ≤ ∑ r, m r := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Compute the stratum index and bound each root order by lifting a point of the stratum. -/
theorem stratumIndex_spec : StratumIndexStatement := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb F w ζ m hζ hne
  let W := Local.lieAction k P w
  have hd : 0 < 2 * orderOf w := Nat.mul_pos (by decide) (orderOf_pos w)
  have horder (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis W ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k))
      (hg : E.IsTwist (cartanBasis k B) (F.polynomial B) g)
      (x) (hx : x ∈ E.sourceArcs (rootForm k P) m) :
      2 * orderOf w * stratumIndex k P w m = (∑ i, m i) + orderOf w * conductor W ∧
      jacobianOrder g x = ↑(stratumIndex k P w m) := by
    obtain ⟨M, hM, hmat⟩ := (cartanAction k ι X Y P _ B w).2.1
    exact exact_order_quotient hd (twistedJacobian k _ ι (rootForm k P) W ζ _ _ E
      (cartanBasis k B) M hM hmat (F.polynomial B) g hg
      (cartanCoordinates k ι X Y P b hb F B).2.2 m x hx)
  obtain ⟨_, y, hy, _⟩ := hne
  let B := finBasis ℤ X
  have hW : W ^ orderOf w = 1 := by
    simp only [W, ← map_pow, pow_orderOf_eq_one, map_one]
  have hr : finrank k (Local.toralLie k X) = finrank ℤ X := by
    rw [finrank_eq_card_basis (cartanBasis k B), Fintype.card_fin]
  obtain ⟨E⟩ := (twistedBasis k _ W ζ _ _ (orderOf_pos w) hζ hW hr).1
  obtain ⟨x, rfl⟩ : y ∈ Set.range E.expand := E.range_expand.symm ▸ hy.1
  obtain ⟨g, hg, _⟩ := (twistedPolynomial k _ W ζ _ _ E (cartanBasis k B) (F.polynomial B)
    ((cartanCoordinates k ι X Y P b hb F B).1 w)).1
  have he := (horder B E g hg x hy).1
  refine ⟨he, ?_, fun B' E' g' hg' x' hx' => (horder B' E' g' hg' x' hx').2⟩
  intro i
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 2)).mp
  rw [← Nat.mul_assoc, he]
  exact (twice_order_le_sum P hy i).trans (Nat.le_add_right _ _)

end Langlands.Ngo.DeltaCodimension
