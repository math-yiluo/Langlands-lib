import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Lie.DynamicPointCount
import Langlands.GroupScheme.Lie.SelfCentralizing
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Rational.CocharacterWeightSums
import Langlands.GroupScheme.Reductive.SplitBorelCell
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Langlands.LinearAlgebra.SubmoduleFinrank

/-! # Root height as a grading of the Lie algebra of a split pinned group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The torus Lie algebra in degree zero is the entire zero adjoint weight. -/
theorem principalGrade_zero_eq_weightSpace :
    principalGrade p 0 = weightSpace p.inclusion 0 := by
  let := p.isSplitTorus.isAffineHom
  rw [principalGrade, ite_eq_left rfl, ← maximalTorusCentralizer k G p.isConnectedReductive
    p.torus p.inclusion p.isMaximalTorus]
  ext x
  exact Lie.mem_torusCentralizer_iff_mem_weightSpace_zero p.inclusion x.toMul

/-- The central toral directions contribute to the dimension in degree zero. -/
theorem finrank_principalGrade_zero :
    Module.finrank k (principalGrade p 0) = Module.finrank ℤ (characterLattice p.torus) := by
  let := p.isSplitTorus.isAffineHom
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  rw [principalGrade_zero_eq_weightSpace, p.isSplitTorus.finrank_characterLattice_eq_lieDimension]
  exact Lie.finrank_zeroWeight_of_selfCentralizing p.inclusion
    (maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)

/-- Each root of the pinned datum has multiplicity one in the Lie algebra. -/
theorem finrank_pinnedRootWeightSpace (a : p.rootIndex) :
    Module.finrank k (weightSpace p.inclusion (p.rootDatum.root a)) = 1 := by
  have ha : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  obtain ⟨e⟩ := splitRootLieLine k G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
    p.isMaximalTorus (p.rootDatum.root a) ha
  exact e.finrank_eq.symm.trans (Module.finrank_self k)

/-- Each root space lies in its height degree. -/
theorem rootWeightSpace_le_principalGrade (a : p.rootIndex) :
    weightSpace p.inclusion (p.rootDatum.root a) ≤ principalGrade p (p.base.height a) := by
  rw [principalGrade, ite_eq_right (p.base.height_ne_zero a)]
  exact le_iSup₂ (f := fun i (_ : p.base.height i = p.base.height a) =>
    weightSpace p.inclusion (p.rootDatum.root i)) a rfl

/-- The torus weight decomposition is exhausted by degree zero and the root spaces. -/
theorem iSup_principalGrade : iSup (principalGrade p) = ⊤ := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  apply top_unique
  rw [← (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
    p.inclusion).submodule_iSup_eq_top]
  refine iSup_le fun χ => ?_
  by_cases hχ : χ = 0
  · rw [hχ, ← principalGrade_zero_eq_weightSpace]
    exact le_iSup _ 0
  by_cases hbot : weightSpace p.inclusion χ = ⊥
  · rw [hbot]
    exact bot_le
  obtain ⟨a, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hχ, hbot⟩)
  exact (rootWeightSpace_le_principalGrade p a).trans (le_iSup _ _)

set_option maxHeartbeats 800000 in
/-- The height degree `n` is the character space of weight `d * n` for the
positive cocharacter, where `d` is the common positive scale of the simple roots. -/
theorem principalGrade_eq_weightSpace_positiveGm (n : ℤ) :
    principalGrade p n = weightSpace p.positiveGm (Gm.powerHom _ (p.positiveScale * n)) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [SplitPinning.positiveGm, weightSpace_cocharacter_eq_iSup p.isSplitTorus]
  apply le_antisymm
  · by_cases hn : n = 0
    · rw [hn, principalGrade_zero_eq_weightSpace]
      exact le_iSup_of_le 0 (le_iSup_of_le (by simp) le_rfl)
    rw [principalGrade, ite_eq_right hn]
    refine iSup₂_le fun a ha => ?_
    have hpair : latticePairing p.torus (p.rootDatum.root a) p.positiveCocharacter =
        p.positiveScale * n := by rw [p.latticePairing_root_positiveCocharacter, ha]
    exact le_iSup₂ (f := fun χ (_ : latticePairing p.torus χ p.positiveCocharacter =
      p.positiveScale * n) => weightSpace p.inclusion χ) _ hpair
  · refine iSup_le fun χ => iSup_le fun hpair => ?_
    by_cases hχ : χ = 0
    · subst χ
      have hn : n = 0 := by
        apply mul_left_cancel₀ p.positiveScale_pos.ne'
        rw [← hpair, map_zero, LinearMap.zero_apply, mul_zero]
      rw [hn, principalGrade_zero_eq_weightSpace]
    by_cases hbot : weightSpace p.inclusion χ = ⊥
    · rw [hbot]
      exact bot_le
    obtain ⟨a, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hχ, hbot⟩)
    rw [p.latticePairing_root_positiveCocharacter] at hpair
    rw [← mul_left_cancel₀ p.positiveScale_pos.ne' hpair]
    exact rootWeightSpace_le_principalGrade p a

/-- Integer height degrees remain independent in every characteristic. -/
theorem iSupIndep_principalGrade : iSupIndep (principalGrade p) := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let f : ℤ → characterLattice (Gm (Spec (CommRingCat.of k))) :=
    fun n => Gm.powerHom _ (p.positiveScale * n)
  have hf : Function.Injective f := fun _ _ h =>
    mul_left_cancel₀ p.positiveScale_pos.ne' (Gm.powerHom_injective k h)
  rw [show principalGrade p = weightSpace p.positiveGm ∘ f from
    funext (principalGrade_eq_weightSpace_positiveGm p)]
  exact (isInternal_weightSpace_of_isSplitTorus k G _ isSplitTorus_gm
    p.positiveGm).submodule_iSupIndep.comp hf

/-- Brackets add height degrees by addition of power characters. -/
theorem lie_mem_principalGrade {i j : ℤ} {x y : Additive (lieKernel G k)}
    (hx : x ∈ principalGrade p i) (hy : y ∈ principalGrade p j) :
    ⁅x, y⁆ ∈ principalGrade p (i + j) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [principalGrade_eq_weightSpace_positiveGm] at hx hy ⊢
  rw [mul_add, map_add]
  exact Lie.lie_mem_weightSpace_add p.positiveGm hx hy

/-- The pinned sum is homogeneous of degree one. -/
theorem principalPlus_mem_principalGrade : principalPlus p ∈ principalGrade p 1 := by
  refine Submodule.sum_mem _ fun a _ => ?_
  have h := rootWeightSpace_le_principalGrade p a.val (p.pinning.rootVector_mem a)
  rwa [RootPairing.Base.height_one_of_mem_support a.property] at h

private theorem finrank_iSup_lines {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Finite I] (W : I → Submodule K V) (hind : iSupIndep W)
    (hline : ∀ i, Module.finrank K (W i) = 1) :
    Module.finrank K ↥(iSup W) = Nat.card I := by
  let : Fintype I := Fintype.ofFinite I
  have hu : (⨆ j ∈ (Finset.univ : Finset I), W j) = iSup W :=
    iSup_congr fun j => iSup_pos (Finset.mem_univ j)
  rw [← hu, Langlands.Plancherel.finrank_biSup_eq_sum hind]
  simp [hline, Nat.card_eq_fintype_card]

set_option maxHeartbeats 800000 in
/-- In nonzero degree the root lines of that height contribute independently. -/
theorem finrank_principalGrade (n : ℤ) (hn : n ≠ 0) :
    Module.finrank k (principalGrade p n) = Nat.card {i : p.rootIndex // p.base.height i = n} := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  let I := {i : p.rootIndex // p.base.height i = n}
  let f : I → characterLattice p.torus := fun i => p.rootDatum.root i.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (p.rootDatum.root.injective h)
  let W : I → Submodule k (Additive (lieKernel G k)) := fun i => weightSpace p.inclusion (f i)
  have hind : iSupIndep W := (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
    p.inclusion).submodule_iSupIndep.comp hf
  rw [principalGrade, ite_eq_right hn, iSup_subtype']
  exact finrank_iSup_lines W hind fun i => finrank_pinnedRootWeightSpace p i.val

/-- The root height grading of the actual Lie algebra of a split pinned group. -/
theorem principalHeight : PrincipalHeightStatement.{u} := by
  intro k _ G _ p
  exact ⟨iSup_principalGrade p, iSupIndep_principalGrade p,
    fun _ _ _ _ => lie_mem_principalGrade p, principalPlus_mem_principalGrade p,
    finrank_principalGrade p, finrank_principalGrade_zero p⟩

end Langlands.Ngo
