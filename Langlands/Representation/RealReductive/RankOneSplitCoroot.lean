import Langlands.Representation.RealReductive.CartanRealRootDescent
import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.RankOneParabolicCompact
import Langlands.Representation.RealReductive.JacquetTranslationChamber
import Langlands.Representation.RealReductive.ParabolicInductionParameters
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Algebra.HarishChandra.RegularCorootOrbit

/-! # Split directions on coroot lines in split rank at most one -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra Langlands.LinearLieGroup JacquetTranslation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

local notation "L" => R.complexLieAlgebra

namespace RealReductiveGroup.RealCartanRootTriple
open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private tmul_one_positive_mem_rootSpace tmul_one_negative_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed

theorem normalized_complexCartanOne {t : LieSubalgebra ℝ R.lieAlgebra}
    {α : t →ₗ[ℝ] ℂ} (T : R.RealCartanRootTriple t α) (hα : R.IsRealCartanRoot t α) :
    IsNormalizedCoroot (R.complexCartanForm α) (R.complexCartanOne T.coroot) := by
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] T.positive, (1 : ℂ) ⊗ₜ[ℝ] R.daggerLie T.positive, ?_, ?_, ?_, ?_⟩
  · rw [LieModule.mem_weightSpace]
    exact lie_eq_complexCartanForm R (tmul_one_positive_mem_rootSpace T hα)
  · rw [LieModule.mem_weightSpace]
    intro x
    have he := lie_eq_complexCartanForm R (tmul_one_negative_mem_rootSpace T hα) x
    simpa [complexCartanForm] using he
  · rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, T.bracket, R.coe_complexCartanOne]
  · rw [R.complexCartanForm_one]
    exact Complex.ext (by simp [T.coroot_value]) (by simp [hα.2])

end RealReductiveGroup.RealCartanRootTriple

namespace ParabolicPair

/-- A split Cartan through the parabolic regular element in which every nonzero
split direction lies on a real coroot line. -/
structure HasSplitCorootLines (P : ParabolicPair R) (H : LieSubalgebra ℂ L) : Prop where
  cartan : IsSplitCartan H
  regular : P.regularComplex ∈ H
  line : ∀ a : P.splitPart, a ≠ 0 → ∃ (α : H →ₗ[ℂ] ℂ) (h : H) (r : ℝ),
    IsNormalizedCoroot α h ∧ splitElement P a = (r : ℂ) • (h : L)

theorem exists_hasSplitCorootLines (P : ParabolicPair R) (hr : R.HasSplitRankAtMostOne)
    {b : LieSubalgebra ℝ R.lieAlgebra} (hb : R.IsCompactCartan b) :
    ∃ H, P.HasSplitCorootLines H := by
  have ha (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart)
      (Y : R.lieAlgebra) (hY : Y ∈ P.splitLiePart) : ⁅X, Y⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (P.commute (X : A) hX (Y : A) hY))
  have hd (X : R.lieAlgebra) (hX : X ∈ P.splitLiePart) : R.daggerLie X ∈ P.splitLiePart :=
    (show R.daggerLie X = X from Subtype.ext (P.dagger_eq (X : A) hX)).symm ▸ hX
  obtain ⟨t, ht, hpt⟩ := RealReductiveGroup.exists_thetaStableCartan_of_abelian_of_dagger_stable ha hd
  refine ⟨R.complexCartanSubalgebra t, R.isSplitCartan_complexified splitCartanOfReductive t ht.1,
    ?_, ?_⟩
  · let x : t := ⟨P.regularLie, hpt P.regular_mem⟩
    change (1 : ℂ) ⊗ₜ[ℝ] (x : R.lieAlgebra) ∈ R.complexCartanSubalgebra t
    rw [← R.coe_complexCartanOne x]
    exact (R.complexCartanOne x).property
  intro a ha0
  let X : R.lieAlgebra := ⟨a, P.splitPart_le a.2⟩
  have hx : X ∈ t := hpt a.2
  have hxp : X ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq a a.2)
  have hn : ¬ R.IsCompactCartan t := by
    intro hc
    have hz := Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint X (hc.2 hx) hxp
    exact ha0 (Subtype.ext (congrArg (fun z : R.lieAlgebra => (z : A)) hz))
  obtain ⟨α, hα⟩ := R.exists_realCartanRoot_of_not_compact hb ht hn
  obtain ⟨T⟩ := R.nonempty_realCartanRootTriple ht hα
  let U := t.toSubmodule ⊓ R.pSpace
  have hdim : Module.finrank ℝ U - Module.finrank ℝ R.lieSplitComponent ≤ 1 := hr t ht.1 ht
  rw [R.lieSplitComponent_eq_bot_of_isCompactCartan hb, finrank_bot, Nat.sub_zero] at hdim
  have hne : (T.coroot : R.lieAlgebra) ≠ 0 := by
    intro h
    have hz : T.coroot = 0 := Subtype.ext h
    simpa [hz] using T.coroot_value
  have hspan : Submodule.span ℝ {(T.coroot : R.lieAlgebra)} = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      exact Set.singleton_subset_iff.mpr ⟨T.coroot.property,
        R.mem_pSpace.mpr (congrArg Subtype.val T.daggerLie_coroot)⟩
    · rwa [finrank_span_singleton hne]
  obtain ⟨r, hrX⟩ := Submodule.mem_span_singleton.mp (show X ∈ Submodule.span ℝ
    {(T.coroot : R.lieAlgebra)} from hspan.symm ▸ (show X ∈ U from ⟨hx, hxp⟩))
  refine ⟨_, _, r, T.normalized_complexCartanOne hα, ?_⟩
  change (1 : ℂ) ⊗ₜ[ℝ] X = _
  rw [← hrX, R.coe_complexCartanOne, ← TensorProduct.smul_tmul, Complex.real_smul, mul_one,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem HasSplitCorootLines.image {P : ParabolicPair R} {H K : LieSubalgebra ℂ L}
    (hc : P.HasSplitCorootLines H) {a : P.splitPart} (ha : a ≠ 0)
    (e : L ≃ₗ⁅ℂ⁆ L) (hm : H.map e.toLieHom = K) (Z : K) (he : (Z : L) = e (splitElement P a)) :
    ∃ (α : K →ₗ[ℂ] ℂ) (h : K) (r : ℝ), IsNormalizedCoroot α h ∧ Z = (r : ℂ) • h := by
  obtain ⟨α, h, r, hn, hh⟩ := hc.line a ha
  let j := (e.ofSubalgebras H K hm).toLinearEquiv
  refine ⟨_, _, r, hn.map e j (fun _ => rfl), Subtype.ext ?_⟩
  rw [he, hh, map_smul]
  rfl

end ParabolicPair
end Langlands.RealReductive
