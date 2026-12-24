import Langlands.GroupScheme.Reductive.RegularCentralizerNormalizer
import Langlands.Ngo.Endoscopy.CentralizerProof
import Langlands.GroupScheme.Nilpotent.EmptyRoots
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting

/-! # Proof: points commuting with a regular point of a maximal torus normalize the torus -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace RegularCentralizerNormalizer

/-- Composition with a homomorphism of group schemes preserves commuting points. -/
theorem commute_comp {S : Scheme.{u}} {H K : GroupScheme S} (f : H ⟶ K) {U : Over S}
    {a b : U ⟶ H.X} (h : Commute a b) : Commute (a ≫ f.hom.hom) (b ≫ f.hom.hom) := by
  change (a ≫ f.hom.hom) * (b ≫ f.hom.hom) = (b ≫ f.hom.hom) * (a ≫ f.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, h.eq]

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Let `i : T ⟶ G` be a split maximal torus of a connected reductive group and `s` a point of
`T` at which no root of `T` is trivial. Then for every base point `n` commuting with `i(s)`, the
conjugate `i ≫ int(n)` factors through `i`. -/
theorem exists_factor_of_commute [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (hT : IsSplitTorus T.toGrp)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T.X)
    (hs : ∀ α ∈ roots i, s ≫ (CommGroupScheme.groupHom α).hom.hom ≠ 1)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)
    (hn : n * (s ≫ i.hom.hom) = (s ≫ i.hom.hom) * n) :
    ∃ f : T.toGrp ⟶ T.toGrp, f ≫ i = i ≫ (G.innerIso n).hom := by
  have := hG.smooth
  obtain ⟨C, j, hr, hj⟩ := pointCentralizer_isClosedRepresentable G (s ≫ i.hom.hom)
  obtain ⟨hsm, ha, hred, t', ht'⟩ :=
    Langlands.Ngo.DualCentralizer.structure_of_centralizer i s j hG hi hT hr hj
  have := hsm
  have := ha
  have := hred.isAffineHom
  have := hred.smooth
  have := hred.connectedSpace
  have hp : IsClosedSubgroup (identityComponentι C ≫ j) :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C).comp hj
  have : IsClosedImmersion (identityComponentι C ≫ j).hom.hom.left := hp
  have : Mono (identityComponentι C ≫ j).hom.hom := Over.mono_of_mono_left _
  -- The identity component of the centralizer has no roots relative to `T`.
  have hroots : roots t' = ∅ := by
    rw [Langlands.Ngo.DualCentralizer.root_support i s (identityComponentι C ≫ j) t' ht'
      (hr.lie_eq_range_identityComponent k)]
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hs χ
  have hcent : IsCentral t' := isCentral_of_roots_eq_empty hT t' hroots
  -- The conjugate of `T` by `n` lies in the centralizer of `i(s)`.
  have hle : SubgroupFunctor.range (i ≫ (G.innerIso n).hom) ≤
      G.pointCentralizer (s ≫ i.hom.hom) := by
    intro U y hy
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    rw [mem_pointCentralizer]
    have hc : G.constantPoint n U = toUnit U ≫ n := by
      unfold GroupScheme.constantPoint
      rw [toUnit_unique (Over.homMk (U := U) (V := Over.mk (𝟙 _)) U.hom (by simp)) (toUnit U)]
    have hy : u ≫ (i ≫ (G.innerIso n).hom).hom.hom =
        (toUnit U ≫ n) * (u ≫ i.hom.hom) * (toUnit U ≫ n)⁻¹ := by
      rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, hc]
    have hcz : Commute (toUnit U ≫ n) (toUnit U ≫ s ≫ i.hom.hom) := by
      change (toUnit U ≫ n) * (toUnit U ≫ s ≫ i.hom.hom) =
        (toUnit U ≫ s ≫ i.hom.hom) * (toUnit U ≫ n)
      rw [← MonObj.comp_mul, ← MonObj.comp_mul, hn]
    have haz : Commute (u ≫ i.hom.hom) (toUnit U ≫ s ≫ i.hom.hom) := by
      rw [← Category.assoc (toUnit U)]
      exact commute_comp i (Commute.all _ _)
    rw [hy]
    exact ((hcz.mul_left haz).mul_left hcz.inv_left).eq
  -- Since `T` is a split torus, the conjugate factors through the identity component.
  obtain ⟨f', hf', -⟩ :=
    IdentityComponent.existsUnique_factor_of_isSplitTorus C hT
      (hr.factorHom (i ≫ (G.innerIso n).hom) hle)
  have hφ : f' ≫ identityComponentι C ≫ j = i ≫ (G.innerIso n).hom := by
    rw [← Category.assoc, hf', hr.factorHom_comp]
  -- It therefore commutes with `T`, hence lies in `T`.
  have hsub : SubgroupFunctor.range (i ≫ (G.innerIso n).hom) ≤ SubgroupFunctor.range i := by
    rw [← maximalTorusCentralizer k G hG T i hi]
    intro U y hy V a v
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    have h1 : a ≫ u ≫ (i ≫ (G.innerIso n).hom).hom.hom =
        ((a ≫ u) ≫ f'.hom.hom) ≫ (identityComponentι C ≫ j).hom.hom := by
      rw [← hφ]
      simp only [Grp.comp_hom_hom, Category.assoc]
    have h2 : v ≫ i.hom.hom = (v ≫ t'.hom.hom) ≫ (identityComponentι C ≫ j).hom.hom := by
      rw [Category.assoc, ← Grp.comp_hom_hom, ht']
    rw [h1, h2]
    exact commute_comp _ (commute_of_mem_center (hcent V v) _).symm
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have hir : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  exact ⟨hir.factorHom _ hsub, hir.factorHom_comp _ hsub⟩

end RegularCentralizerNormalizer

open RegularCentralizerNormalizer in
/-- **Points commuting with a regular point of a maximal torus normalize it.** -/
theorem regularCentralizerNormalizer : RegularCentralizerNormalizerStatement.{u} := by
  intro k _ _ G hG T i hi
  have := hG.isAffineHom
  intro t ht g hg
  have hT : IsSplitTorus T.toGrp := toriAreSplit_of_isSepClosed k T.toGrp hi.1
  have hs : ∀ α ∈ roots i, t ≫ (CommGroupScheme.groupHom α).hom.hom ≠ 1 := fun α hα h =>
    ht α hα ((Langlands.Ngo.DualCentralizer.value_eq_one t α).mpr h)
  have hg' : g⁻¹ * (t ≫ i.hom.hom) = (t ≫ i.hom.hom) * g⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨f₁, hf₁⟩ := exists_factor_of_commute hG i hi hT t hs g hg
  obtain ⟨f₂, hf₂⟩ := exists_factor_of_commute hG i hi hT t hs g⁻¹ hg'
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have hcancel : ∀ a b : T.toGrp ⟶ T.toGrp, a ≫ i = b ≫ i → a = b := by
    intro a b h
    have h' := congrArg (fun f => f.hom.hom.left) h
    simp only [Grp.comp_hom_hom, Over.comp_left] at h'
    apply Grp.hom_ext
    exact Over.OverMorphism.ext ((cancel_mono _).1 h')
  have h₁₂ : f₁ ≫ f₂ = 𝟙 _ := hcancel _ _ (by
    rw [Category.assoc, hf₂, ← Category.assoc, hf₁, Category.assoc, innerIso_inv_hom,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  have h₂₁ : f₂ ≫ f₁ = 𝟙 _ := hcancel _ _ (by
    rw [Category.assoc, hf₁, ← Category.assoc, hf₂, Category.assoc, innerIso_inv_hom,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp])
  let σ : T ≅ T :=
    { hom := Additive.ofMul f₁
      inv := Additive.ofMul f₂
      hom_inv_id := congrArg Additive.ofMul h₁₂
      inv_hom_id := congrArg Additive.ofMul h₂₁ }
  exact ⟨σ, hf₁.symm⟩

end Langlands.GroupScheme
