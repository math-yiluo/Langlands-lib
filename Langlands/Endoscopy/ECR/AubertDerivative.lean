import Langlands.Endoscopy.Packet.CuspidalDerivative
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Unsigned Aubert duality and the cuspidal derivative -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open scoped Classical
variable {U I : Type*}

/-- Extend the permutation of irreducibles without the signs of the alternating sum. -/
def aubertAction (a : Equiv.Perm U) : (U →₀ ℕ) ≃ₗ[ℕ] (U →₀ ℕ) := Finsupp.domLCongr a

@[simp] theorem aubertAction_single (a : Equiv.Perm U) (p : U) (n : ℕ) :
    aubertAction a (Finsupp.single p n) = Finsupp.single (a p) n :=
  Finsupp.domLCongr_single a p n

@[simp] theorem aubertAction_apply (a : Equiv.Perm U) (v : U →₀ ℕ) (p : U) :
    aubertAction a v (a p) = v p := by
  change v (a.symm (a p)) = v p
  rw [a.symm_apply_apply]

/-- Signed Jacquet comparison at a single irreducible. The two Levi groups
can be different. `b` describes the action on the GL factor, including
longest-representative transport, and `a` that on the remaining classes.
`coeff` and `coeff'` take integral Jordan–Hölder multiplicities. -/
structure SignedJacquet {R M N : Type*} [AddCommGroup R] [AddCommGroup M] [AddCommGroup N]
    (a : Equiv.Perm U) (b : Equiv.Perm I) (p : U) (π : U → R)
    (D : R →+ R) (L : M →+ M) (w : M →+ N) (r : R →+ N) (r' : R →+ M)
    (coeff : I → U → N →+ ℤ) (coeff' : I → U → M →+ ℤ) : Prop where
  compatible : r (D (π p)) = w (L (r' (π p)))
  group : D (π p) = π (a p) ∨ D (π p) = -π (a p)
  levi : ∀ i q x, coeff (b i) (a q) (w (L x)) = coeff' i q x ∨
    coeff (b i) (a q) (w (L x)) = -coeff' i q x

namespace SignedJacquet
variable {R M N : Type*} [AddCommGroup R] [AddCommGroup M] [AddCommGroup N]
    {a : Equiv.Perm U} {b : Equiv.Perm I} {p : U} {π : U → R}
    {D : R →+ R} {L : M →+ M} {w : M →+ N} {r : R →+ N} {r' : R →+ M}
    {coeff : I → U → N →+ ℤ} {coeff' : I → U → M →+ ℤ}

/-- The signs on the two sides need not be known in advance. -/
theorem multiplicity (H : SignedJacquet a b p π D L w r r' coeff coeff') (i : I) (q : U)
    {m n : ℕ} (hm : coeff' i q (r' (π p)) = m) (hn : coeff (b i) (a q) (r (π (a p))) = n) :
    m = n := by
  have h := H.levi i q (r' (π p))
  rw [← H.compatible, hm] at h
  rcases H.group with hg | hg
  · rw [hg, hn] at h
    omega
  · rw [hg, map_neg, map_neg, hn] at h
    omega

end SignedJacquet

/-- Intertwining on the positive cone, where `F` projects to a cuspidal
GL class and `G` projects to its conjugate contragredient. -/
def AubertDerivative (a : Equiv.Perm U) (F G : Module.End ℕ (U →₀ ℕ)) : Prop :=
  ∀ v, aubertAction a (F v) = G (aubertAction a v)

namespace AubertDerivative
variable {a : Equiv.Perm U} {F G : Module.End ℕ (U →₀ ℕ)}

/-- Use one signed comparison per input class, allowing the rank to vary. -/
theorem of_multiplicity (h : ∀ p q, F (Finsupp.single p 1) q = G (Finsupp.single (a p) 1) (a q)) :
    AubertDerivative a F G := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p n =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul]
    congr 1
    ext q
    obtain ⟨q,rfl⟩ := a.surjective q
    rw [aubertAction_apply,aubertAction_single,h]

/-- Project the signed Jacquet identity on the conjugate-dual cuspidal
line. Here the groups may also be direct sums over the ranks. -/
theorem of_signed {R M N : Type*} [AddCommGroup R] [AddCommGroup M] [AddCommGroup N]
    {b : Equiv.Perm I} {π : U → R} {D : R →+ R} {L : M →+ M} {w : M →+ N}
    {r : R →+ N} {r' : R →+ M} {coeff : I → U → N →+ ℤ} {coeff' : I → U → M →+ ℤ}
    (H : ∀ p, SignedJacquet a b p π D L w r r' coeff coeff')
    (ρ : I) (hf : ∀ p q, coeff' ρ q (r' (π p)) = F (Finsupp.single p 1) q)
    (hg : ∀ p q, coeff (b ρ) q (r (π p)) = G (Finsupp.single p 1) q) :
    AubertDerivative a F G :=
  of_multiplicity fun p q => (H p).multiplicity ρ q (hf p q) (hg (a p) (a q))

variable (H : AubertDerivative a F G)
include H

theorem power (k : ℕ) (v : U →₀ ℕ) : aubertAction a ((F ^ k) v) = (G ^ k) (aubertAction a v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,H,ih]

theorem power_zero_iff (k : ℕ) (p : U) :
    (F ^ k) (Finsupp.single p 1) = 0 ↔ (G ^ k) (Finsupp.single (a p) 1) = 0 := by
  rw [← (aubertAction a).map_eq_zero_iff, H.power, aubertAction_single]

theorem power_single_iff (k : ℕ) (p q : U) (m : ℕ) :
    (F ^ k) (Finsupp.single p 1) = Finsupp.single q m ↔
    (G ^ k) (Finsupp.single (a p) 1) = Finsupp.single (a q) m := by
  rw [← (aubertAction a).injective.eq_iff, H.power, aubertAction_single, aubertAction_single]

theorem symm : AubertDerivative a.symm G F := by
  intro v
  obtain ⟨v,rfl⟩ := (aubertAction a).surjective v
  rw [← H v]
  change (aubertAction a).symm (aubertAction a (F v)) = F ((aubertAction a).symm (aubertAction a v))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- Successive cuspidal classes can have different ranks and exponents. -/
theorem comp {F' G' : Module.End ℕ (U →₀ ℕ)} (K : AubertDerivative a F' G') :
    AubertDerivative a (F' * F) (G' * G) := by
  intro v
  rw [Module.End.mul_apply,Module.End.mul_apply,K,H]

omit H in
/-- Transport the vanishing condition in the derivative description of
almost supercuspidality. The indexing set can contain all nonunitary
cuspidal classes of the general linear groups. -/
theorem reduced_iff {ι κ : Type*} (e : ι ≃ κ) {X : ι → Module.End ℕ (U →₀ ℕ)}
    {Y : κ → Module.End ℕ (U →₀ ℕ)} (h : ∀ i, AubertDerivative a (X i) (Y (e i))) (p : U) :
    (∀ i, X i (Finsupp.single p 1) = 0) ↔
      ∀ j, Y j (Finsupp.single (a p) 1) = 0 := by
  have eqv (i : ι) := (h i).power_zero_iff 1 p
  simp only [pow_one] at eqv
  constructor
  · intro hx j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (eqv i).mp (hx i)
  · exact fun hy i => (eqv i).mpr (hy (e i))

end AubertDerivative
end Langlands.Endoscopy.ECR
