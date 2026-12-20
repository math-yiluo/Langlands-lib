import Langlands.Endoscopy.Tempered.ResidualNormalizationStatement
import Langlands.Endoscopy.Tempered.ResidualTransferProof
import Langlands.Endoscopy.Tempered.OuterPairingProof

/-! # Normalization on the fixed connected residual classes

The residual group has the catalog index at positive standard degree, the weighted
residual identity is `residualTransfer`, each weight counts at least one tagged
occurrence, and the scaled extension `p d • T d` fixes every Whittaker functional:
by strong genericity for the trivial residual action and by `outerPairing` for the
outer involution. -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t

attribute [local instance] ResidualRestriction.add ResidualRestriction.mod

/-- `Langlands.Endoscopy.Tempered.ResidualNormalizationStatement` holds in all its universes:
at positive standard degree the identity subgroup has the catalog index, the weighted residual
identity holds, every weight `residualWeight B x R d` is nonzero, and `p d • T d` fixes every
Whittaker functional on `ρ d`. -/
theorem residualNormalization : ResidualNormalizationStatement.{u,v,w,i,g,r,o,a,j,t} := by
  intro W _ _ K B D G M allowed hECR hTensor x hxG hdeg htemp hA s ε _ _ _ ν _ hν J _ _ V _ _
    ρ ha p θ T R U χ hreal hcase
  -- The residual index is strictly smaller, so ECR2 holds there.
  have hsmall : x.G.Smaller G := hxG ▸ ((standardDescent (Quadratic W)).2 G M).1
  have hECRx : D.ECR2 x := hECR x hxG hsmall htemp
  refine ⟨?_, ?_, fun d => ⟨?_, ?_⟩⟩
  · -- At positive standard degree the identity subgroup has the catalog index.
    exact B.components _ (by rw [B.group_eq x]; exact hdeg)
  · -- The weighted residual identity.
    intro f z hz
    exact residualTransfer B D G M allowed hECR hTensor x hxG htemp hA s ε ν hν ρ ha p T R
      f z hz
  · -- The catalog index is nonzero and the tag `d` occurs at least once.
    obtain ⟨b, k, htag, -⟩ := hreal d
    unfold residualWeight
    refine mul_ne_zero (inv_ne_zero ?_) ?_
    · rw [Nat.cast_ne_zero]
      cases B.C.kind (B.P x).group <;> simp [ECR.Kind.index]
    · have hcast : (∑ b, ∑ k : R.I b, if R.tag b k = some d then (1 : ℂ) else 0) =
          ((∑ b, ∑ k : R.I b, if R.tag b k = some d then 1 else 0 : ℕ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Nat.cast_ne_zero]
      intro h0
      have h1 := Finset.sum_eq_zero_iff.mp h0 b (Finset.mem_univ _)
      have h2 := Finset.sum_eq_zero_iff.mp h1 k (Finset.mem_univ _)
      simp [htag] at h2
  · intro ℓ
    obtain ⟨b, k, htag, hleft⟩ := hreal d
    rcases hcase with ⟨rfl, s₀, label, -, hstrong, hlabel⟩ |
      ⟨hkind, hpaired, hs, hε, hε2, N, ψ, h, hh, hχ, hdet, hgen⟩
    · -- Trivial residual action: the summand block is the identity.
      obtain ⟨e, δ, hsign, hconj⟩ := R.fixed b k d htag
      have hid : (R.proj b k).toLinearMap ∘ₗ packetRep B x b 1 ∘ₗ (R.inc b k).toLinearMap =
          LinearMap.id := by
        ext y
        simp [hleft]
      rw [hid, LinearEquiv.conj_id] at hconj
      by_cases hℓ : ℓ.val = 0
      · rw [hℓ]
        exact LinearMap.zero_comp _
      -- A nonzero functional makes `d` the generic class, whose label is trivial.
      have hnt : Nontrivial (functionals U χ (ρ d)) :=
        ⟨⟨ℓ, 0, fun h0 => hℓ (congrArg Subtype.val h0)⟩⟩
      obtain ⟨a₀, -, huniq, hone⟩ := hstrong
      have hda : d = a₀ := huniq d hnt
      have hsb : B.sign x b s = 1 := by
        rw [← hlabel b k d htag, hda]
        exact hone s₀
      rw [← hsign, hsb, one_mul, ← hconj, LinearMap.comp_id]
    · -- Outer involution: pull the functional back along the summand.
      obtain ⟨e, δ, hsign, hconj⟩ := R.fixed b k d htag
      let ℓ' : functionals N ψ (packetRep B x b) :=
        ⟨ℓ.val ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ (R.proj b k).toLinearMap, by
          intro n v
          have hv : packetRep B x b (n : (B.group x).X) v =
              residualRep B x b (h n : residualGroup B x) v := by
            rw [← hh n]
            rfl
          change ℓ.val (e.toLinearEquiv (R.proj b k (packetRep B x b (n : (B.group x).X) v))) =
            (ψ n : ℂ) * ℓ.val (e.toLinearEquiv (R.proj b k v))
          rw [hv, (R.proj b k).isIntertwining, Representation.Equiv.toLinearEquiv_apply,
            Representation.Equiv.toLinearEquiv_apply, e.toIntertwiningMap.isIntertwining,
            ℓ.property (h n), hχ]⟩
      have hout := outerPairing B x D s ε N ψ hkind htemp hpaired hA hs hε hε2 hECRx hdet hgen
        b ℓ'
      ext w
      -- The transported block at `w` is `δ • T d w`.
      have h2 : e.toLinearEquiv (R.proj b k (packetRep B x b ε
          (R.inc b k (e.toLinearEquiv.symm w)))) = (δ : ℂ) • (T d).toLinearMap w := by
        have := LinearMap.congr_fun hconj w
        rw [LinearEquiv.conj_apply_apply] at this
        exact this
      -- Evaluate the full normalization on the included summand.
      have h1 : B.sign x b s * ℓ.val (e.toLinearEquiv (R.proj b k (packetRep B x b ε
          (R.inc b k (e.toLinearEquiv.symm w))))) = ℓ.val w := by
        have := LinearMap.congr_fun hout (R.inc b k (e.toLinearEquiv.symm w))
        rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul] at this
        change B.sign x b s * ℓ.val (e.toLinearEquiv (R.proj b k (packetRep B x b ε
          (R.inc b k (e.toLinearEquiv.symm w))))) =
            ℓ.val (e.toLinearEquiv (R.proj b k (R.inc b k (e.toLinearEquiv.symm w)))) at this
        rw [hleft, LinearEquiv.apply_symm_apply] at this
        exact this
      rw [h2, map_smul, smul_eq_mul, ← mul_assoc, hsign] at h1
      rw [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
      exact h1

end Langlands.Endoscopy.Tempered
