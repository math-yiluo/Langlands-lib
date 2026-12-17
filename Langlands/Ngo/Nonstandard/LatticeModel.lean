import Langlands.Ngo.Nonstandard.PicardPowers
import Langlands.Ngo.Counting.LatticeComparisonProof
import Langlands.Ngo.Counting.FreeQuotientProof
import Langlands.Galois.CoefficientIdentification

/-! # Picard products from geometric actions with lattice quotients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting GroupScheme GaloisPoint AlgebraicGeometry.PointTopology

universe u v w
variable (k : Type u) [Field k] [Finite k] {P : Type v} [CommGroup P]
  {M : Type w} [MulAction P M] (σ : MulAut P) (τ : Equiv.Perm M)

/-- Identify an action with geometric points of a scheme action satisfying
Ngô's finiteness conditions with represented lattice quotients. -/
structure LatticeModel where
  G : CommGroupScheme (Spec (.of k))
  [group_lft : LocallyOfFiniteType G.X.hom]
  [fg : Group.FG (componentGroup k G)]
  X : Over (Spec (.of k))
  [space_lft : LocallyOfFiniteType X.hom]
  a : SchemeAction G.toGrp X
  stabilizers : HasQuasiCompactGeometricStabilizers k G a
  quotients : HasFiniteLatticeQuotients k G a
  group : P ≃* geometricPoints k G
  point : M ≃ RingPoint k X (AlgebraicClosure k)
  group_frob : ∀ p, group (σ p) = geometricFrobeniusOnPoints k G.toGrp (group p)
  point_frob : ∀ x, point (τ x) = pointFrobenius k X (point x)
  act : ∀ p x, point (p • x) = a.act (group p) (point x)

namespace LatticeModel
attribute [local instance] group_lft fg space_lft PicardPowers.groupC
variable {k σ τ} (A : LatticeModel k σ τ) {he : ∀ p x, τ (p • x) = σ p • τ x}

/-- Pull back the geometric component projection. -/
def projection := (componentProjection k A.G).comp A.group.toMonoidHom

lemma group_pow (n : ℕ) (p : P) : A.group ((σ ^ n) p) =
    (geometricFrobeniusOnPoints k A.G.toGrp ^ n) (A.group p) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, A.group_frob, ih]

lemma point_pow (n : ℕ) (x : M) : A.point ((τ ^ n) x) =
    ((pointFrobenius k A.X : Equiv.Perm _) ^ n) (A.point x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, A.point_frob, ih]

/-- Comparison of the fixed kernels needs only the preimage of the identity. -/
def fixedEquiv {C : Type*} [Group C] (q : P →* C)
    (hq : ∀ p, q p = 1 ↔ A.projection p = 1) (n : ℕ) :
    FixedKernel q (σ ^ n) ≃ FixedKernel (componentProjection k A.G)
      (geometricFrobeniusOnPoints k A.G.toGrp ^ n) :=
  A.group.toEquiv.subtypeEquiv fun p => by
    refine and_congr (hq p) ?_
    change (σ ^ n) p = p ↔ (geometricFrobeniusOnPoints k A.G.toGrp ^ n) (A.group p) = A.group p
    rw [← A.group_pow, A.group.injective.eq_iff]

theorem fixed (n : ℕ) (hn : 0 < n) : Finite (FixedKernel A.projection (σ ^ n)) := by
  have := (degreeNeutral k A.G n hn).2.1
  exact Finite.of_equiv _ (A.fixedEquiv A.projection (fun _ => Iff.rfl) n).symm

/-- Transport the objects and the arrows in each twisted groupoid. -/
def twistsEquiv (he : ∀ p x, τ (p • x) = σ p • τ x) (n : ℕ) :
    TwistedGroupoid (σ ^ n) (τ ^ n) (picardPow_smul σ τ he n) ≌ DegreeTwists k A.G A.a n := by
  letI := geometricAction k A.G A.a
  refine Classical.choose (freeQuotient.{_,_,_,_,0} P M _ _ (picardPow_smul σ τ he n)
    _ _ _ _ (degreeAction k A.G A.a n) A.group.toMonoidHom A.point
    A.group.surjective A.point.surjective (A.group_pow n) (A.point_pow n) A.act ?_)
  intro x y hxy
  obtain rfl := A.point.injective hxy
  exact ⟨1, ⟨map_one _, one_smul _ _⟩, fun p hp => A.group.injective (hp.1.trans A.group.map_one.symm)⟩

/-- The product on the scheme side, with trivial character. -/
def geometricMass (n : ℕ) (h : GroupoidCardinality.IsFinite (DegreeTwists k A.G A.a n)) : ℂ :=
  degreeMass k A.G A.a (1 : geometricPoints k A.G →* ℂˣ) (fun _ => rfl) n h

theorem mass_eq_geometricMass (D : PicardPowers σ τ he)
    (hq : ∀ p, D.q p = 1 ↔ A.projection p = 1) (n : ℕ) (hn : 0 < n)
    (hf : GroupoidCardinality.IsFinite (DegreeTwists k A.G A.a n)) :
    D.mass n hn = A.geometricMass n hf := by
  unfold PicardPowers.mass geometricMass degreeMass
  rw [Nat.card_congr (A.fixedEquiv D.q hq n)]
  congr 1
  exact GroupoidCardinality.weightedCard_pullback (A.twistsEquiv he n) hf
    (K := ℂ) ⟨fun _ => 1, fun _ => rfl⟩

variable {P' : Type*} [CommGroup P'] {M' : Type*} [MulAction P' M']
  {σ' : MulAut P'} {τ' : Equiv.Perm M'} {he' : ∀ p x, τ' (p • x) = σ' p • τ' x}
  (B : LatticeModel k σ' τ')

private theorem compare :
    ∃ (hf : ∀ n : ℕ, 0 < n → GroupoidCardinality.IsFinite (DegreeTwists k A.G A.a n))
      (hg : ∀ n : ℕ, 0 < n → GroupoidCardinality.IsFinite (DegreeTwists k B.G B.a n)),
      ∀ N : ℕ, (∀ n (hn : 0 < n), N ≤ n → A.geometricMass n (hf n hn) = B.geometricMass n (hg n hn)) →
        ∀ n (hn : 0 < n), A.geometricMass n (hf n hn) = B.geometricMass n (hg n hn) := by
  obtain ⟨ℓ, hℓ, hl⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  have : Fact ℓ.Prime := ⟨hl⟩
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : Fact (ringChar k ≠ ℓ) := ⟨(Nat.lt_of_succ_le hℓ).ne⟩
  have : Fact (ringChar (AlgebraicClosure k)).Prime :=
    ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
  have : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
    ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
  obtain ⟨hf, hg, h⟩ := latticeComparison.{u,0} ℓ k A.G B.G A.X B.X A.a B.a
    A.stabilizers A.quotients B.stabilizers B.quotients
  exact ⟨hf, hg, h ℂ (GaloisRepresentation.padicAlgClComplexEquiv ℓ)
    1 1 (fun _ => rfl) (fun _ => rfl) IsOfFinOrder.one IsOfFinOrder.one⟩

include A in
theorem finite (he : ∀ p x, τ (p • x) = σ p • τ x) (n : ℕ) (hn : 0 < n) :
    GroupoidCardinality.IsFinite (TwistedGroupoid (σ ^ n) (τ ^ n) (picardPow_smul σ τ he n)) := by
  obtain ⟨hf, _⟩ := A.compare A
  exact (hf n hn).of_equivalence (A.twistsEquiv he n)

/-- The geometric presentation supplies both finiteness assertions. -/
def powers (he : ∀ p x, τ (p • x) = σ p • τ x) : PicardPowers σ τ he where
  C := componentGroup k A.G
  q := A.projection
  fixed := A.fixed
  finite := A.finite he

/-- Eventual equality descends to every positive degree using the two scheme
presentations over the same field, without a separate trace hypothesis. -/
theorem mass_eq_of_tail (D : PicardPowers σ τ he) (E : PicardPowers σ' τ' he')
    (hq : ∀ p, D.q p = 1 ↔ A.projection p = 1) (hr : ∀ p, E.q p = 1 ↔ B.projection p = 1)
    (N : ℕ) (ht : ∀ n (hn : 0 < n), N ≤ n → D.mass n hn = E.mass n hn) (r : ℕ) (hr' : 0 < r) :
    D.mass r hr' = E.mass r hr' := by
  obtain ⟨hf, hg, h⟩ := A.compare B
  rw [A.mass_eq_geometricMass D hq r hr' (hf r hr'), B.mass_eq_geometricMass E hr r hr' (hg r hr')]
  apply h N _ r hr'
  intro n hn hN
  rw [← A.mass_eq_geometricMass D hq n hn, ← B.mass_eq_geometricMass E hr n hn]
  exact ht n hn hN

end LatticeModel
end Langlands.Ngo.Nonstandard
