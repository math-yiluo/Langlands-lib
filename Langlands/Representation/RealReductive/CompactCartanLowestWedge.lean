import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.Archimedean.ExteriorPowerDerivation
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # The lowest weight line in an exterior power of the adjoint representation -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- The action of the complex Lie algebra obtained by extending the adjoint action
to derivations on an exterior power. -/
def exteriorAdjointLieHom (q : ℕ) :
    R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (⋀[ℂ]^q R.complexLieAlgebra) :=
  (exteriorPowerLieHom q).comp (LieAlgebra.ad ℂ R.complexLieAlgebra)

/-- The wedge of the negative root spaces is a nonzero lowest weight vector of
weight minus twice the half sum of positive roots. -/
theorem exists_lowestWeightVector_exteriorAdjoint (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    let q := (R.positiveRootsFinset h𝔱 hΔ).card
    ∃ f : ⋀[ℂ]^q R.complexLieAlgebra, f ≠ 0 ∧
      (∀ X : 𝔱, R.exteriorAdjointLieHom q ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f =
        (-((2 • rho Δ) X)) • f) ∧
      ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), R.exteriorAdjointLieHom q Y f = 0 := by
  classical
  let S := R.positiveRootsFinset h𝔱 hΔ
  let e : Fin S.card ≃ S := S.equivFin.symm
  let root (i : Fin S.card) : 𝔱 →ₗ[ℝ] ℂ := e i
  have hmem (i : Fin S.card) : root i ∈ Δ :=
    (R.mem_positiveRootsFinset h𝔱 hΔ).mp (e i).2
  have hroot (i : Fin S.card) : R.IsRoot 𝔱 (-root i) :=
    (compactCartanRootNegation R 𝔱 h𝔱 _ (IsPositiveSystem.isRoot R 𝔱 hΔ (hmem i))).2
  choose x hx hx0 using fun i =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hroot i).2
  have hindep : LinearIndependent ℂ x :=
    ((R.iSupIndep_cartanRootSpace h𝔱.1).comp
      (neg_injective.comp (Subtype.val_injective.comp e.injective))).linearIndependent _ hx hx0
  let f := exteriorPower.ιMulti ℂ S.card x
  refine ⟨f, ?_, ?_, ?_⟩
  · let s := Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin S.card)).toOrderEmbedding
    have hs := (exteriorPower.ιMulti_family_linearIndependent_field S.card hindep).ne_zero s
    simpa [f, s, exteriorPower.ιMulti_family] using hs
  · intro X
    have hsum : ∑ i, root i X = (2 • rho Δ) X := by
      calc
        _ = ∑ β : S, (β : 𝔱 →ₗ[ℝ] ℂ) X := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = (∑ β ∈ S, β) X := by
          rw [LinearMap.sum_apply]
          exact Finset.sum_coe_sort S (fun β => β X)
        _ = _ := congrArg (fun β : 𝔱 →ₗ[ℝ] ℂ => β X)
          (R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ)
    let Hc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
    have hweight (i : Fin S.card) :
        LieAlgebra.ad ℂ R.complexLieAlgebra Hc (x i) = (-(root i X)) • x i := by
      simpa only [LinearMap.neg_apply, Hc, LieAlgebra.ad_apply] using
        (R.mem_cartanRootSpace 𝔱).mp (hx i) X
    change exteriorPowerDerivation S.card (LieAlgebra.ad ℂ R.complexLieAlgebra Hc) f =
      (-((2 • rho Δ) X)) • f
    rw [exteriorPowerDerivation_apply_ιMulti]
    simp only [hweight, AlternatingMap.map_update_smul, Function.update_eq_self,
      ← Finset.sum_smul, Finset.sum_neg_distrib, hsum, f]
  · intro α hα Y hY
    have hαroot := IsPositiveSystem.isRoot R 𝔱 hΔ hα
    have hΔ' := hΔ
    obtain ⟨X₀, _, hΔeq⟩ := hΔ'
    change exteriorPowerDerivation S.card (LieAlgebra.ad ℂ R.complexLieAlgebra Y) f = 0
    rw [exteriorPowerDerivation_apply_ιMulti]
    refine Finset.sum_eq_zero fun i _ => ?_
    change exteriorPower.ιMulti ℂ S.card (Function.update x i ⁅Y, x i⁆) = 0
    by_cases hz : ⁅Y, x i⁆ = 0
    · rw [hz, AlternatingMap.map_update_zero]
    have hbr : ⁅Y, x i⁆ ∈ R.cartanRootSpace 𝔱 (-(α + root i)) := by
      rw [neg_add]
      exact R.lie_mem_cartanRootSpace_add hY (hx i)
    have hpos : 0 < ((α + root i) X₀).im := by
      rw [LinearMap.add_apply, Complex.add_im]
      exact add_pos (hΔeq ▸ hα).2 (hΔeq ▸ hmem i).2
    have hn : α + root i ≠ 0 := fun h => by simp [h] at hpos
    have hsumroot : R.IsRoot 𝔱 (-(α + root i)) :=
      ⟨neg_ne_zero.mpr hn, fun h => hz ((Submodule.mem_bot ℂ).mp (h ▸ hbr))⟩
    have hsumpos : α + root i ∈ Δ := hΔeq ▸ ⟨by
      simpa only [neg_neg] using (compactCartanRootNegation R 𝔱 h𝔱 _ hsumroot).2, hpos⟩
    let k : S := ⟨α + root i, (R.mem_positiveRootsFinset h𝔱 hΔ).mpr hsumpos⟩
    let j := e.symm k
    have hj : root j = α + root i := congrArg Subtype.val (e.apply_symm_apply k)
    have hij : i ≠ j := by
      intro heq
      rw [← heq] at hj
      exact hαroot.1 (add_right_cancel (hj.symm.trans (zero_add _).symm))
    have hjdim := R.finrank_cartanRootSpace_eq_one h𝔱.isThetaStableCartan (hroot j)
    let xj : R.cartanRootSpace 𝔱 (-root j) := ⟨x j, hx j⟩
    have hxj : xj ≠ 0 := fun h => hx0 j (congrArg Subtype.val h)
    have hbrj : ⁅Y, x i⁆ ∈ R.cartanRootSpace 𝔱 (-root j) := by rwa [hj]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hjdim hxj ⟨_, hbrj⟩
    have hc' : c • x j = ⁅Y, x i⁆ := congrArg Subtype.val hc
    rw [← hc', AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hij, smul_zero]

end Langlands.RealReductive.RealReductiveGroup
