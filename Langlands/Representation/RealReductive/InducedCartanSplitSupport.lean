import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.SplitTracePositivity

/-! # Split dimensions and the support of an induced Cartan character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

/-- A regular Cartan element that is conjugate into the full Levi has split dimension at least
the dimension of the inducing split component. -/
theorem finrank_splitPart_le_of_conj_mem_leviSubgroup
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
    {g : R.zeroGroup} (hg : g ∈ R.cartanSubgroup 𝔥) (hreg : R.IsRegular (g : G))
    {x : G} (hx : x * (g : G) * x⁻¹ ∈ P.leviSubgroup) :
    Module.finrank ℝ P.splitPart ≤ Module.finrank ℝ ↥(𝔥.toSubmodule ⊓ R.pSpace) := by
  have hfixed : 𝔥 = R.fixedSubalgebra (g : G) :=
    R.eq_fixedSubalgebra_of_isRegular_of_le hreg h𝔥.1
      (fun X hX => R.mem_fixedSubalgebra.mpr (R.mem_cartanSubgroup.mp hg X hX))
  let F : P.splitPart →ₗ[ℝ] R.lieAlgebra :=
    (R.adjoint x⁻¹).toLinearMap.comp P.splitLieMap
  have hback (H : P.splitPart) : R.adjoint x (F H) = P.splitLieMap H :=
    R.adjoint_adjoint_inv x (P.splitLieMap H)
  have hF (H : P.splitPart) : F H ∈ 𝔥 := by
    have h := P.mem_leviSubgroup.mp hx H H.2
    have h' : R.adjoint (x * (g : G) * x⁻¹) (P.splitLieMap H) = P.splitLieMap H :=
      Subtype.ext (by rw [R.coe_adjoint_apply, ← R.ad_apply]; exact h)
    rw [← hback H, R.adjoint_conjugate_apply] at h'
    rw [hfixed]
    exact R.mem_fixedSubalgebra.mpr ((R.adjoint x).injective h')
  let D : P.splitPart →ₗ[ℝ] R.lieAlgebra := F - R.lieCartan.comp F
  have hD (H : P.splitPart) : D H ∈ 𝔥.toSubmodule ⊓ R.pSpace := by
    have he : R.lieCartan (R.lieCartan (F H)) = F H := by
      apply Subtype.ext
      simp only [R.coe_lieCartan, map_neg, R.dagger.apply_apply, neg_neg]
    refine ⟨𝔥.sub_mem (hF H) (R.lieCartan_mem_of_isThetaStableCartan h𝔥 (hF H)), ?_⟩
    apply R.mem_pSpace_iff_lieCartan.mpr
    change R.lieCartan (F H - R.lieCartan (F H)) = -(F H - R.lieCartan (F H))
    rw [map_sub, he, neg_sub]
  let L := D.codRestrict _ hD
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro H hH
  by_contra hne
  have hH₀ : (H : A) ≠ 0 := fun h => hne ((Submodule.mem_bot ℝ).mpr (Subtype.ext h))
  have hpos := P.traceForm_self_pos_of_mem H.2 hH₀
  have hzero : F H - R.lieCartan (F H) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hH)
  have hk : F H ∈ R.realKAlgebra :=
    R.mem_realKAlgebra_iff_lieCartan.mpr (sub_eq_zero.mp hzero).symm
  have hF₀ : F H ≠ 0 := by
    intro h
    have h' : P.splitLieMap H = 0 := by rw [← hback H, h, map_zero]
    exact hH₀ (congrArg Subtype.val h')
  have hneg := R.neg_traceForm_self_pos hk hF₀
  change 0 < -traceForm (R.adjoint x⁻¹ (P.splitLieMap H) : A)
    (R.adjoint x⁻¹ (P.splitLieMap H) : A) at hneg
  rw [R.traceForm_adjoint] at hneg
  change 0 < -traceForm (H : A) (H : A) at hneg
  exact (not_lt_of_ge hpos.le) (neg_pos.mp hneg)

/-- A function vanishes at regular Cartan points whose split dimension is smaller
than the dimension of the parabolic split component. -/
def HasCartanSplitDimensionSupport (Θ : R.zeroGroup → ℂ) : Prop :=
  ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsThetaStableCartan 𝔥 →
    Module.finrank ℝ ↥(𝔥.toSubmodule ⊓ R.pSpace) < Module.finrank ℝ P.splitPart →
    ∀ g ∈ R.cartanSubgroup 𝔥, R.IsRegular (g : G) → Θ g = 0

/-- The induced class function has support only on Cartans of sufficient split dimension. -/
theorem inducedCharacter_hasCartanSplitDimensionSupport
    (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual) :
    P.HasCartanSplitDimensionSupport (P.inducedCharacter Θδ ν) := by
  intro 𝔥 h𝔥 hdim g hg hreg
  exact P.inducedCharacter_eq_zero Θδ ν fun x hx =>
    (not_lt_of_ge (P.finrank_splitPart_le_of_conj_mem_leviSubgroup h𝔥 hg hreg hx)) hdim

/-- A nonzero inducing split dimension excludes every regular point of a compact Cartan. -/
theorem inducedCharacter_eq_zero_on_regular_compactCartan
    (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    (hP : P.splitPart ≠ ⊥) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
    {g : R.zeroGroup} (hg : (g : G) ∈ R.compactCartanSubgroup 𝔱) (hreg : R.IsRegular (g : G)) :
    P.inducedCharacter Θδ ν g = 0 := by
  have hbot : 𝔱.toSubmodule ⊓ R.pSpace = ⊥ :=
    eq_bot_iff.mpr fun X hX => Submodule.disjoint_def.mp
      R.isCompl_realKAlgebra_pSpace.disjoint X (h𝔱.2 hX.1) hX.2
  refine P.inducedCharacter_hasCartanSplitDimensionSupport Θδ ν 𝔱 h𝔱.isThetaStableCartan
    ?_ g (R.mem_cartanSubgroup.mpr (R.mem_compactCartanSubgroup.mp hg).2) hreg
  rw [hbot, finrank_bot]
  exact Nat.pos_of_ne_zero fun h => hP (Submodule.finrank_eq_zero.mp h)

end Langlands.RealReductive.ParabolicPair
