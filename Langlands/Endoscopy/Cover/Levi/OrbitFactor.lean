import Langlands.Endoscopy.Cover.Levi.Partition
import Langlands.Endoscopy.Cover.Levi.Reduction
import Langlands.Endoscopy.Data.TorusTransport

/-! # Orbit sums in the Tits factor of a twisted Levi subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open TransferFactor

universe u v r s t

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K S R)

/-- The exponent of the Tits sign on the original character lattice. The two
permutations send `α` to `σ⁻¹ α` and `(στ)⁻¹ α` in the action in question. -/
def titsExponent (p : D.Gauge) (u v : Equiv.Perm R) : splitCharacters F K S :=
  ∑ i ∈ (Set.finite_univ : (Set.univ : Set R).Finite).toFinset with
    i ∈ p.pos ∧ u i ∉ p.pos ∧ v i ∈ p.pos, D.label i

/-- The exponent for the given Galois action. -/
def galoisExponent (p : D.Gauge) (σ τ : K ≃ₐ[F] K) : splitCharacters F K S :=
  D.titsExponent p (D.act σ⁻¹) (D.act (σ * τ)⁻¹)

end CoverDatum

/-- Kaletha, Lemma 6.2.1 and the factor identity in Lemma 6.4.3. The first
calculation uses the given action on the torus. The second allows the
permutations coming from the based Levi action. -/
def LeviOrbitFactorStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type r} {J : Type s} {R : Type v} {Z : Type t}
    [Finite I] [Finite J] [Finite R] [Finite Z]
    (A : CoverDatum F K S I) (B : CoverDatum F K S J) (D : CoverDatum F K S R)
    (Q : CoverDatum F K T Z) (e : (I ⊕ J) ≃ R) (f : S ⟶ T)
    (π : AdmissibleSet.Reduction B.toAdmissibleSet Q.toAdmissibleSet),
    A.IsPartition B D e → B.IsReduction Q f π →
    ∀ (a : A.Gauge) (p : D.Gauge),
    (∀ i, e (.inl i) ∈ p.pos ↔ i ∈ a.pos) →
    (∀ j k, π j = π k → (e (.inr j) ∈ p.pos ↔ e (.inr k) ∈ p.pos)) →
    (∃! c : Q.Gauge, A.IsGaugePartition B D e a (π.pullGauge c) p) ∧
    ∀ c : Q.Gauge, A.IsGaugePartition B D e a (π.pullGauge c) p →
    ∀ σ τ : K ≃ₐ[F] K,
      let weightQ := (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ Q.galoisExponent c σ τ
      let z := Data.torusDualMap F K f (Q.titsValue c (σ, τ))
      D.galoisExponent p σ τ = A.galoisExponent a σ τ + weightQ ∧
      D.titsValue p (σ, τ) = A.titsValue a (σ, τ) * z ∧
      ∀ u v : Equiv.Perm R,
        (∀ i, e (.inl i) ∈ p.pos → u (e (.inl i)) ∈ p.pos) →
        (∀ j, u (e (.inr j)) ∈ p.pos ↔ e (.inr (B.act σ⁻¹ j)) ∈ p.pos) →
        (∀ j, v (e (.inr j)) ∈ p.pos ↔ e (.inr (B.act (σ * τ)⁻¹ j)) ∈ p.pos) →
        D.titsExponent p u v = weightQ ∧
        tensorPoint (latticePairing _) (-1) (D.titsExponent p u v) = z

end Langlands.Endoscopy.Cover
