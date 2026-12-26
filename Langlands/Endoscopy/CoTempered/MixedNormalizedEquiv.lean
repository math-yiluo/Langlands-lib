import Langlands.Endoscopy.CoTempered.MixedNormalized

/-! # The twisted automorphism of the middle term from the induction side -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u g₀ u₀ v₀ w₀

namespace MixedOperators.Normalized

variable {G : Type g₀} [Group G] {U : Type u₀} [AddCommGroup U] [Module ℂ U]
  {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type w₀} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

/-- If the ratio `b / a` of the factors extends holomorphically across `0` with nonzero
value `c`, and `a` does not vanish near `0`, then the value at `0` of the middle family is a
`θ`-twisted linear automorphism of the middle term. It induces `A` on the quotient and acts
on the submodule as `c • S`. -/
theorem exists_equiv {E : MixedTransition.Extension δ I π} {θ : G ≃* G} {a b : ℂ → ℂ}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W} (n : Normalized E θ a b S A) {c : ℂ} (hc : c ≠ 0)
    (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0) (lim : ExtendsAtZero (fun z => b z / a z) c) :
    ∃ β : V ≃ₗ[ℂ] V, (∀ x, β x = n.middle 0 x) ∧ (∀ g x, β (I g x) = I (θ g) (β x)) ∧
      (∀ x, E.q (β x) = A (E.q x)) ∧ ∀ x, β (E.j x) = c • E.j (S x) := by
  -- The value at `0` acts on the submodule as `c • S`: both sides are limits of the same
  -- weakly holomorphic function on a punctured neighbourhood of `0`.
  have hsub : ∀ x, n.middle 0 (E.j x) = c • E.j (S x) := by
    intro x
    obtain ⟨g, hg, hg0, hfg⟩ := lim
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ => ?_
    rw [map_sub, sub_eq_zero]
    have h₁ : AnalyticAt ℂ (fun z => ℓ (n.middle z (E.j x))) 0 := n.reg (E.j x) ℓ
    have h₂ : AnalyticAt ℂ (fun z => g z * (ℓ.comp E.j.toLinearMap) (n.diagonal z x)) 0 :=
      hg.mul (n.regSub x (ℓ.comp E.j.toLinearMap))
    have heq : (fun z => ℓ (n.middle z (E.j x))) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun z => g z * (ℓ.comp E.j.toLinearMap) (n.diagonal z x) := by
      filter_upwards [n.natural x, hfg, ha] with z hz hz1 hz2
      have hb : b z = g z * a z := by
        rw [← hz1]
        field_simp
      have h := congrArg ℓ hz
      rw [map_smul, map_smul, hb, smul_eq_mul, smul_eq_mul, mul_comm (g z) (a z), mul_assoc]
        at h
      simpa using mul_left_cancel₀ hz2 h
    have hlim := tendsto_nhds_unique
      (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
    rw [hlim]
    simp [n.onDiag, hg0]
  -- Kernel of the quotient map is the image of the submodule.
  have hker : ∀ y, E.q y = 0 → ∃ x, E.j x = y := by
    intro y hy
    have hy' : y ∈ LinearMap.ker E.q.toLinearMap := hy
    rw [← E.exactness] at hy'
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, hx⟩
  have hqj : ∀ x, E.q (E.j x) = 0 := by
    intro x
    have hx : E.j.toLinearMap x ∈ LinearMap.ker E.q.toLinearMap := by
      rw [← E.exactness]
      exact ⟨x, rfl⟩
    exact hx
  have hinj : Function.Injective (n.middle 0) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hq : E.q y = 0 := by
      apply A.injective
      rw [← n.onQuot, hy, map_zero, map_zero]
    obtain ⟨x, rfl⟩ := hker y hq
    rw [hsub, smul_eq_zero] at hy
    rcases hy with h | h
    · exact absurd h hc
    · have hS : S x = 0 := E.inj (h.trans (map_zero E.j).symm)
      rw [show x = 0 from S.injective (hS.trans S.map_zero.symm), map_zero]
  have hsurj : Function.Surjective (n.middle 0) := by
    intro y
    obtain ⟨y', hy'⟩ := E.surj (A.symm (E.q y))
    have hd : E.q (y - n.middle 0 y') = 0 := by
      rw [map_sub, n.onQuot, hy', LinearEquiv.apply_symm_apply, sub_self]
    obtain ⟨x, hx⟩ := hker _ hd
    refine ⟨y' + E.j (S.symm (c⁻¹ • x)), ?_⟩
    rw [map_add, hsub, LinearEquiv.apply_symm_apply, map_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul, hx, add_sub_cancel]
  refine ⟨LinearEquiv.ofBijective (n.middle 0) ⟨hinj, hsurj⟩, fun x => rfl, ?_, ?_, ?_⟩
  · intro g x
    exact n.normalized g x
  · intro x
    exact n.onQuot x
  · intro x
    exact hsub x

end MixedOperators.Normalized

namespace MixedSign

/-- For a family with a single block, the product defining the normalizer is empty, so the
normalizer is identically `1`. -/
theorem normalizer_fin_one {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {d : Fin 1 → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
    (A : ARep nonarchimedean (weilSubgroup F E) (d k)) (z : ℂ) :
    normalizer lift ψ μ X k A z = 1 := by
  have h : Finset.univ.erase k = ∅ := by
    rw [Finset.erase_eq_empty_iff]
    right
    exact Finset.univ_unique.trans (by rw [Subsingleton.elim default k])
  rw [normalizer, h, Finset.prod_empty, inv_one]

end MixedSign

end Langlands.Endoscopy.CoTempered
