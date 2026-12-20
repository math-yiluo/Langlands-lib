import Langlands.Endoscopy.CoTempered.JacquetTransport
import Langlands.Endoscopy.ECR.TopPacketDerivative

/-! # Realizing full derivatives by powers of the Jacquet operator -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR
open scoped Classical
universe w v a i o r

/-- Tempered labels embedded in the disjoint union of irreducibles over all ranks,
with the undivided Jacquet multiplicity operators at doubled lengths `d=2x+1`. -/
structure JacquetSpectrum (W : Type w) where
  Rep : Type v
  param : Rep → Multiset (W × ℕ)
  gen : Rep → W → ℕ → ℂ
  U : Type a
  code : Rep ↪ U
  jac : W → ℕ → Module.End ℕ (U →₀ ℕ)

namespace JacquetSpectrum
variable {W : Type w} (X : JacquetSpectrum.{w,v,a} W)

/-- The undivided power on the ambient label. -/
def power (ρ : W) (d : ℕ) (σ : X.Rep) (k : ℕ) : X.U →₀ ℕ :=
  (X.jac ρ d ^ k) (Finsupp.single (X.code σ) 1)

/-- Extract a tempered singleton from the divided derivative if one exists.
For unrestricted powers `none` may also mean that the output is not a singleton. -/
def single (ρ : W) (d : ℕ) (σ : X.Rep) (k : ℕ) : Option X.Rep :=
  if h : ∃ τ, X.power ρ d σ k = Finsupp.single (X.code τ) k.factorial then
    some h.choose else none

theorem single_eq_some_iff (ρ : W) (d : ℕ) (σ : X.Rep) (k : ℕ) (τ : X.Rep) :
    X.single ρ d σ k = some τ ↔ X.power ρ d σ k = Finsupp.single (X.code τ) k.factorial := by
  unfold single
  split_ifs with h
  · rw [Option.some.injEq]
    refine ⟨fun he => ?_,fun he => X.code.injective ?_⟩
    · subst τ
      exact h.choose_spec
    · exact Finsupp.single_left_injective (Nat.factorial_ne_zero k) (h.choose_spec.symm.trans he)
  · exact iff_of_false (by simp) (fun he => h ⟨τ,he⟩)

theorem single_of_zero (ρ : W) (d : ℕ) (σ : X.Rep) (k : ℕ) (h : X.power ρ d σ k = 0) :
    X.single ρ d σ k = none := by
  unfold single
  split_ifs with he
  · obtain ⟨τ,hτ⟩ := he
    exact (Finsupp.single_ne_zero.mpr (Nat.factorial_ne_zero k) (hτ.symm.trans h)).elim
  · rfl

variable [DecidableEq W]

/-- Extract at the full block multiplicity. -/
def system : DerivativeSystem.{w,v} W where
  Rep := X.Rep
  param := X.param
  gen := X.gen
  deriv ρ d σ := X.single ρ d σ ((X.param σ).count (ρ,d))

/-- Extract at one less than the block multiplicity, as needed for odd multiplicity. -/
def prev (ρ : W) (d : ℕ) (σ : X.Rep) : Option X.Rep :=
  X.single ρ d σ ((X.param σ).count (ρ,d) - 1)

/-- A realized top derivative for a marked tempered label. Source and target
good families enumerate occurrences, even when multiple blocks coincide. -/
structure Top (σ : X.Rep) (ρ : W) (d : ℕ) where
  ι : Type i
  κ : Type i
  [sourceFinite : Fintype ι]
  [targetFinite : Fintype κ]
  P : GoodFamily ι
  Q : GoodFamily κ
  A : JordanShortening P Q (ρ,d)
  I : Type r
  J : Type r
  L : PairedPacket.{r,i,o} I P.Full
  M : PairedPacket.{r,i,o} J Q.Full
  s : I ↪ X.U
  t : J ↪ X.U
  occ : L.Occ
  target : M.Occ → X.Rep
  sourceCode : s (L.label occ) = X.code σ
  targetCode : ∀ j, t (M.label j) = X.code (target j)
  sourceParam : X.param σ = Finset.univ.val.map A.label
  targetParam : ∀ j, X.param (target j) = Finset.univ.val.map fun z =>
    shortenLabel (ρ,d) (A.label (A.f z))
  sourceGen : ∀ z, X.gen σ (A.label z).1 (A.label z).2 = L.pairing occ (P.gen z)
  targetGen : ∀ j z, let l := shortenLabel (ρ,d) (A.label (A.f z))
    X.gen (target j) l.1 l.2 = M.pairing j (Q.gen z)
  rank : DerivativeRank (X.jac ρ d) ((X.param σ).count (ρ,d)) s t
  packet : TopPacketDerivative A L M (X.jac ρ d) ((X.param σ).count (ρ,d)) s t

attribute [instance] Top.sourceFinite Top.targetFinite

namespace Top
variable {X} {σ : X.Rep} {ρ : W} {d : ℕ} (D : X.Top.{w,v,a,i,o,r} σ ρ d)

/-- The zero alternative, read in ambient coordinates. -/
theorem power_zero_iff :
    X.power ρ d σ ((X.param σ).count (ρ,d)) = 0 ↔ D.A.Exceptional (D.L.pairing D.occ) := by
  simpa only [D.sourceCode, power] using D.packet.power_zero_iff D.rank D.occ

/-- Matching component characters give the specified singleton. -/
theorem single_iff (j : D.M.Occ) :
    X.system.deriv ρ d σ = some (D.target j) ↔
      ∀ x, D.L.pairing D.occ x = D.M.pairing j (D.A.respects.quotient x) := by
  change X.single ρ d σ ((X.param σ).count (ρ,d)) = some (D.target j) ↔ _
  rw [single_eq_some_iff, power, ← D.sourceCode, ← D.targetCode]
  constructor
  · intro h
    have hn : DerivativeRank.coeff (X.jac ρ d) ((X.param σ).count (ρ,d)) D.s D.t
        (D.L.label D.occ) (D.M.label j) ≠ 0 := by
      rw [DerivativeRank.coeff_apply, h, Finsupp.single_eq_same]
      have hf : (((X.param σ).count (ρ,d)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact mul_ne_zero (inv_ne_zero hf) hf
    exact fun x => ((D.packet.weighted.occurs_iff D.packet.source D.packet.simple D.occ j).mp hn x).symm
  · exact D.packet.power_single D.rank D.occ j

include D in
theorem of_nonzero (h : X.power ρ d σ ((X.param σ).count (ρ,d)) ≠ 0) :
    ∃ j, X.system.deriv ρ d σ = some (D.target j) := by
  have hn := mt (D.packet.zero_iff D.occ).mp (mt D.power_zero_iff.mpr h)
  obtain ⟨j,hj,_⟩ := D.packet.existsUnique_member D.occ hn
  exact ⟨j,(D.single_iff j).mpr ((D.packet.eq_single_iff D.occ j).mp hj)⟩

include D in
theorem none_iff : X.system.deriv ρ d σ = none ↔
    X.power ρ d σ ((X.param σ).count (ρ,d)) = 0 := by
  refine ⟨fun he => ?_, X.single_of_zero ρ d σ _⟩
  by_contra hn
  obtain ⟨j,hj⟩ := D.of_nonzero hn
  rw [he] at hj
  contradiction

end Top
end JacquetSpectrum
/-- Bridge from the good-parity packet calculation of C.4.3 to the derivative
criterion. At lengths below two no top shortening is used to obtain a sign. -/
def JacquetCriterionStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W),
    (∀ σ c e, e < 2 → (c,e) ∈ X.param σ → X.gen σ c e ^ 2 = 1) →
    (∀ σ ρ d, 2 ≤ d → (ρ,d) ∈ X.param σ → Nonempty (X.Top.{w,v,a,i,o,r} σ ρ d)) →
    X.system.Criterion

end Langlands.Endoscopy.CoTempered
