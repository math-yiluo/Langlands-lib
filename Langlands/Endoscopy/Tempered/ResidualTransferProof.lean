import Langlands.Endoscopy.Tempered.ResidualTransferStatement
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # The residual ECR2 identity split over connected constituents

ECR2 at the strictly smaller residual degree, applied to a combination of matched tests,
equals the weighted sum of the twisted characters of the connected classes.
The weight of a class is its number of tagged occurrences divided by the component index. -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t

attribute [local instance] ResidualRestriction.add ResidualRestriction.mod

/-- The lower-degree ECR2, with the tensor relations of the allowed sizes, gives the
residual identity: the sum over the fixed connected classes `d` of `c d * p d` times the
twisted character with operator `T d` is the value `z` of the residual match. Here `c d`
counts the tags `some d` over all occurrences and divides by the component index. -/
theorem residualTransfer : ResidualTransferStatement.{u,v,w,i,g,r,o,a,j,t} := by
  intro W _ _ K B D G M allowed hECR hTensor x hxG htemp hA s ε _ _ _ ν _ hν J _ _ V _ _
    ρ ha p θ T R f z hz c
  -- The residual index has strictly smaller standard degree.
  have hsmall : x.G.Smaller G := hxG ▸ ((standardDescent (Quadratic W)).2 G M).1
  have hECRx : D.ECR2 x := hECR x hxG hsmall htemp
  obtain ⟨n, cf, φ, m, h, hk, hcoset, hval⟩ := hz
  -- Every term of the match evaluates to the packet distribution.
  have hdist : ∀ k, ∑ l, (D.E x s).value (h k l) =
      B.S.distribution (B.P x) (B.packet x) s (φ k) := by
    intro k
    obtain ⟨hm, hsupp, hmatch⟩ := hk k
    by_cases h1 : m k = 1
    · -- A single tensor: ordinary ECR2.
      have key : ∀ (q : ℕ) (hq : Fin q → (D.E x s).Tests), q = 1 →
          ECR.Parabolic.MatchesSum (D.E x s) (φ k) hq →
          ∑ l, (D.E x s).value (hq l) = B.S.distribution (B.P x) (B.packet x) s (φ k) := by
        rintro q hq rfl hmq
        rw [Fin.sum_univ_one]
        apply hECRx s (φ k) hsupp (hq 0)
        unfold ECR.Parabolic.MatchesSum at hmq
        rw [Fin.sum_univ_one] at hmq
        exact hmq
      exact key (m k) (h k) h1 hmatch
    · -- Any other size is allowed, and the tensor relation of that size applies.
      have hrel := hTensor x hxG hsmall htemp s (m k) h1 (hm.resolve_left h1)
      unfold ECR.Parabolic.TensorRelation at hrel
      simp only [h1, ↓reduceIte] at hrel
      exact hrel (φ k) hsupp (h k) hmatch
  -- The character of each occurrence at the translated test, resolved into diagonal blocks.
  have hb : ∀ b, (B.group x).theta ((B.packet x).label b)
      (cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f) =
      ∑ k, twistedDistribution ν (R.σ b k) (R.admissible b k)
        ((R.proj b k).toLinearMap ∘ₗ packetRep B x b ε ∘ₗ (R.inc b k).toLinearMap) f := by
    intro b
    have h1 := cosetRestriction (residualGroup B x) (B.group x).identity.isOpen
      (B.group x).haar ν hν (packetRep B x b) ((B.packet x).label b).property (R.adm b) ε 1 f
    rw [twistedDistribution_eq_sum_diagonal ν (residualRep B x b) (R.adm b) (R.σ b)
      (R.admissible b) (R.inc b) (R.proj b) (R.resolve b)] at h1
    rw [twistedDistribution_one,
      show (1 : Module.End ℂ _) ∘ₗ packetRep B x b ε = packetRep B x b ε from
        LinearMap.id_comp _, LinearMap.sum_apply] at h1
    exact h1
  -- Each diagonal block contributes `p d` times the twisted character of `ρ d`
  -- at its tag `some d`, and nothing at the tag `none`.
  have hbk : ∀ b k, B.sign x b s * twistedDistribution ν (R.σ b k) (R.admissible b k)
        ((R.proj b k).toLinearMap ∘ₗ packetRep B x b ε ∘ₗ (R.inc b k).toLinearMap) f =
      ∑ d, if R.tag b k = some d then
        (p d : ℂ) * twistedDistribution ν (ρ d) (ha d) (T d).toLinearMap f else 0 := by
    intro b k
    cases htag : R.tag b k with
    | none =>
      have h0 := twistedDistribution_smul ν (R.σ b k) (R.admissible b k) (0 : ℂ) 0
      simp only [zero_smul] at h0
      simp [R.exchanged b k htag, h0]
    | some d =>
      obtain ⟨e, δ, hsign, hconj⟩ := R.fixed b k d htag
      rw [← twistedDistribution_eq_of_equivalent ν (R.admissible b k) (ha d) e, hconj,
        twistedDistribution_smul]
      simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hsign]
  -- Linearity of the characters: the packet distribution at the translated test.
  have hlin : ∑ k, cf k * B.S.distribution (B.P x) (B.packet x) s (φ k) =
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ∑ b, B.sign x b s *
        (B.group x).theta ((B.packet x).label b)
          (cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f) := by
    rw [hcoset]
    simp only [ECR.Spectrum.distribution, hA, add_zero, map_sum, map_smul, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PacketTable.sign]
    ring
  -- Assemble and collect the terms of each class `d`.
  rw [← hval]
  simp_rw [hdist]
  rw [hlin]
  simp_rw [hb, Finset.mul_sum, hbk]
  simp only [c, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

end Langlands.Endoscopy.Tempered
