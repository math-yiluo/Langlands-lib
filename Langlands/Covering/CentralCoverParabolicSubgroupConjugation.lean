import Langlands.Covering.CentralCoverIntertwiningConjugateSource
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.EisensteinConstantTerm.Points

/-! # Rational conjugation of the covering parabolic subgroup -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint affinePointsTarget_innerIso_hom)

variable {F : Type u} [Field F] [NumberField F]
  {G H H₁ P P₁ M M₁ U U₁ : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {p₁ : P₁ ⟶ G} {l : M ⟶ P} {l₁ : M₁ ⟶ P₁}
  {E : Type v} [Group E] {σ : rationalSubgroup F G →* E}

private theorem map_innerIso_comp (j : H ⟶ G)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    (map F H G (j ≫ (G.innerIso s).hom)).toMonoidHom =
      (MulAut.conj (innerAdelicPoint F G s)).toMonoidHom.comp (map F H G j).toMonoidHom := by
  apply MonoidHom.ext
  intro a
  change map F H G (j ≫ (G.innerIso s).hom) a =
    innerAdelicPoint F G s * map F H G j a * (innerAdelicPoint F G s)⁻¹
  rw [map_comp_apply_of_hom]
  exact affinePointsTarget_innerIso_hom F G s _

/-- Conjugation of a Levi inclusion and isomorphic re-presentation of its
source transport the adelic image of the inclusion. -/
theorem adelicImage_conjugate_of_iso (j : H ⟶ G) (j₁ : H₁ ⟶ G) (k : H₁ ≅ H)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hk : k.hom ≫ j ≫ (G.innerIso s).hom = j₁) :
    (map F H₁ G j₁).toMonoidHom.range =
      (map F H G j).toMonoidHom.range.map (MulAut.conj (innerAdelicPoint F G s)).toMonoidHom := by
  have hr := congrArg (AdelicSubgroupPoints.adelicPoints F G)
    (SubgroupFunctor.range_precomp_iso k (j ≫ (G.innerIso s).hom))
  rw [hk] at hr
  change (map F H₁ G j₁).toMonoidHom.range =
    (map F H G (j ≫ (G.innerIso s).hom)).toMonoidHom.range at hr
  rw [hr, map_innerIso_comp, MonoidHom.map_range]

private theorem rationalImage_precomp_iso (j : H ⟶ G) (k : H₁ ≅ H) :
    rationalImage F (k.hom ≫ j) = rationalImage F j := by
  refine le_antisymm (rationalImage_comp_le k.hom j) ?_
  simpa only [Iso.inv_hom_id_assoc] using rationalImage_comp_le (F := F) k.inv (k.hom ≫ j)

private theorem rationalImage_conjugate_of_iso (j : H ⟶ G) (j₁ : H₁ ⟶ G) (k : H₁ ≅ H)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hk : k.hom ≫ j ≫ (G.innerIso s).hom = j₁) :
    rationalImage F j₁ =
      (rationalImage F j).map (MulAut.conj (innerAdelicPoint F G s)).toMonoidHom := by
  rw [← hk, rationalImage_precomp_iso]
  change ((map F H G (j ≫ (G.innerIso s).hom)).toMonoidHom.comp (rational F H)).range =
    (((map F H G j).toMonoidHom.comp (rational F H)).range).map
      (MulAut.conj (innerAdelicPoint F G s)).toMonoidHom
  rw [map_innerIso_comp, MonoidHom.comp_assoc, MonoidHom.map_range]

/-- The lift of the rational Levi image is transported by a rational
conjugating point in the covering. -/
theorem coverRationalLeviImage_conjugate (k : M₁ ≅ M)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hk : k.hom ≫ (l ≫ p) ≫ (G.innerIso s).hom = l₁ ≫ p₁) :
    ((parabolicLeviRationalImage F p₁ l₁).subgroupOf (rationalSubgroup F G)).map σ =
      (((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map σ).map
        (MulAut.conj (σ (rationalInnerPoint F G s))).toMonoidHom := by
  let a := rationalInnerPoint F G s
  have hR : parabolicLeviRationalImage F p₁ l₁ =
      (parabolicLeviRationalImage F p l).map (MulAut.conj (innerAdelicPoint F G s)).toMonoidHom :=
    rationalImage_conjugate_of_iso (l ≫ p) (l₁ ≫ p₁) k s hk
  have hsub : (parabolicLeviRationalImage F p₁ l₁).subgroupOf (rationalSubgroup F G) =
      ((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map
        (MulAut.conj a).toMonoidHom := by
    ext z
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf,
      hR, Subgroup.mem_map_equiv]
    rfl
  rw [hsub, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext z
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, a]

variable [TopologicalSpace E] {π : E →* AdelicGroupPoints F G}
  {iU : U ⟶ P} {iU₁ : U₁ ⟶ P₁}

private theorem coverUnipotentImage_conjugate [IsAffine U.X.left]
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hU : SubgroupFunctor.range (iU ≫ p ≫ (G.innerIso s).hom) =
      SubgroupFunctor.range (iU₁ ≫ p₁))
    (hUni : IsUnipotent U) (hft : LocallyOfFiniteType U.X.hom)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    {jU : parabolicUnipotentImage F p iU →* E} {jU₁ : parabolicUnipotentImage F p₁ iU₁ →* E}
    (hjU : IsUnipotentLift π σ _ jU) (hjU₁ : IsUnipotentLift π σ _ jU₁) :
    jU₁.range = jU.range.map (MulAut.conj (σ (rationalInnerPoint F G s))).toMonoidHom := by
  let b := σ (rationalInnerPoint F G s)
  let N := parabolicUnipotentImage F p iU
  let N₁ := parabolicUnipotentImage F p₁ iU₁
  let α := MulAut.conj (π b)
  have hb : π b = innerAdelicPoint F G s := hσ _
  have hmem (g : AdelicGroupPoints F G) : α g ∈ N₁ ↔ g ∈ N := by
    simpa only [N, N₁, α, hb, MulAut.conj_apply] using
      mem_parabolicUnipotentImage_conjugate iU iU₁ s hU g
  let toNew (z : N) : N₁ := ⟨α z.val, (hmem z.val).2 z.property⟩
  have hsurj : Function.Surjective toNew := by
    intro z
    have hz : α.symm z.val ∈ N := (hmem _).1 (by simpa only [MulEquiv.apply_symm_apply] using z.property)
    exact ⟨⟨α.symm z.val, hz⟩, Subtype.ext (α.apply_symm_apply _)⟩
  have hj (z : N) : b * jU z * b⁻¹ = jU₁ (toNew z) :=
    coverUnipotentConjugation F G U (iU ≫ p) hUni hft E π hπ N₁ jU jU₁
      hjU.lift hjU₁.lift b (fun x => (hmem x.val).2 x.property) z
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj x
    exact ⟨jU y, ⟨y, rfl⟩, hj y⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨toNew x, (hj x).symm⟩

/-- Conjugating the represented radical and the Levi inclusion by a rational
point transports the covering subgroup generated by the two prescribed lifts. -/
def CoverParabolicSubgroupConjugationStatement : Prop :=
  ∀ [IsAffine U.X.left] (jU : parabolicUnipotentImage F p iU →* E)
    (jU₁ : parabolicUnipotentImage F p₁ iU₁ →* E)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (k : M₁ ≅ M),
    SubgroupFunctor.range (iU ≫ p ≫ (G.innerIso s).hom) =
      SubgroupFunctor.range (iU₁ ≫ p₁) →
    k.hom ≫ (l ≫ p) ≫ (G.innerIso s).hom = l₁ ≫ p₁ →
    IsUnipotent U → LocallyOfFiniteType U.X.hom →
    IsFiniteCentralCovering π → IsRationalLift π σ →
    IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jU₁ →
    parabolicCoverSubgroup σ iU₁ l₁ jU₁ =
      (parabolicCoverSubgroup σ iU l jU).map (MulAut.conj (σ (rationalInnerPoint F G s))).toMonoidHom

theorem coverParabolicSubgroupConjugation :
    CoverParabolicSubgroupConjugationStatement (p := p) (p₁ := p₁) (l := l) (l₁ := l₁)
      (iU := iU) (iU₁ := iU₁) (π := π) (σ := σ) := by
  intro _ jU jU₁ s k hU hk hUni hft hπ hσ hjU hjU₁
  unfold parabolicCoverSubgroup
  rw [Subgroup.map_sup, coverUnipotentImage_conjugate s hU hUni hft hπ hσ hjU hjU₁,
    coverRationalLeviImage_conjugate k s hk]

end Langlands.Covering.CentralCover
