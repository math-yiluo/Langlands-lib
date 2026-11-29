import Langlands.Global.AdelicIntertwiningHaarOffset
import Langlands.Global.PositiveRealTorusIntrinsic
import Langlands.GroupScheme.Torus.Maximal
import Langlands.Global.AdelicIwasawaHeight

/-! # Normalizer conjugation of positive torus points and centralizers of Levi images -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions NumberField

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A rational point `n` normalizing `i : T → G` through the automorphism `σ` of the commutative
group scheme `T` satisfies `n i(τ) n⁻¹ = i(σ(τ))` for adelic points `τ` of `T`. -/
theorem conj_map_of_isNormalizingPoint {i : T.toGrp ⟶ G}
    {n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint i n σ) (τ : AdelicGroupPoints F T.toGrp) :
    innerAdelicPoint F G n * map F T.toGrp G i τ * (innerAdelicPoint F G n)⁻¹ =
      map F T.toGrp G i (map F T.toGrp T.toGrp (CommGroupScheme.groupHom σ.hom) τ) := by
  have h := G.comp_innerIso_hom n ((algSpec (CommRingCat.of F)).obj
    (Opposite.op (CommAlgCat.of F (AdeleRing (𝓞 F) F))))
    (τ ≫ i.hom.hom)
  change τ ≫ i.hom.hom ≫ (G.innerIso n).hom.hom.hom = _ at h
  simp only [map_apply, GroupScheme.affinePointsTarget_apply]
  have hn' := congrArg (fun f : T.toGrp ⟶ G => f.hom.hom) hn
  simp only [Grp.comp_hom_hom] at hn'
  rw [← h, Category.assoc, hn', ← Category.assoc]

/-- Conjugation by a normalizing point maps `PositiveRealTorus.imageSubgroup F T G i` into
itself. -/
theorem conj_mem_imageSubgroup_of_isNormalizingPoint {i : T.toGrp ⟶ G}
    {n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint i n σ) {x : AdelicGroupPoints F G}
    (hx : x ∈ PositiveRealTorus.imageSubgroup F T G i) :
    innerAdelicPoint F G n * x * (innerAdelicPoint F G n)⁻¹ ∈
      PositiveRealTorus.imageSubgroup F T G i := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  have h := conj_map_of_isNormalizingPoint hn τ
  simp only [map_apply, GroupScheme.affinePointsTarget_apply] at h
  change innerAdelicPoint F G n * (τ ≫ i.hom.hom) * (innerAdelicPoint F G n)⁻¹ ∈ _
  rw [h]
  refine ⟨τ ≫ (CommGroupScheme.groupHom σ.hom).hom.hom, ?_, rfl⟩
  exact PositiveRealTorus.map_intrinsicSubgroup_le F T T σ.hom ⟨τ, hτ, rfl⟩

/-- If `t` commutes with the image of `M'(𝔸)` under `l' ≫ q` for a Weyl conjugation `(w, c)`, then
`w⁻¹ t w` lies in the centralizer of the image of `M(𝔸)` under `l ≫ p`. -/
theorem conj_mem_centralizer_of_isWeylConjugation
    {P M Q M' : GroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ G} {l : M ⟶ P} {q : Q ⟶ G}
    {l' : M' ⟶ Q} {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
    (hw : IsWeylConjugation p l q l' w c) {t : AdelicGroupPoints F G}
    (ht : ∀ m' : AdelicGroupPoints F M',
      t * map F M' G (l' ≫ q) m' = map F M' G (l' ≫ q) m' * t) :
    (innerAdelicPoint F G w)⁻¹ * t * innerAdelicPoint F G w ∈
      Subgroup.centralizer (Set.range (map F M G (l ≫ p))) := by
  have := hw.isIso
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨m, rfl⟩
  set W := innerAdelicPoint F G w
  set m' := map F M M' (inv c) m
  have hm : map F M' M c m' = m := by
    simp only [m', map_apply, GroupScheme.affinePointsTarget_apply, Category.assoc,
      ← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hcomp := hw.adelic_comp_eq m'
  rw [hm] at hcomp
  rw [map_comp_apply_of_hom, hcomp]
  have htm := ht m'
  rw [map_comp_apply_of_hom] at htm
  calc W⁻¹ * map F Q G q (map F M' Q l' m') * W * (W⁻¹ * t * W)
      = W⁻¹ * (map F Q G q (map F M' Q l' m') * t) * W := by group
    _ = W⁻¹ * (t * map F Q G q (map F M' Q l' m')) * W := by rw [htm]
    _ = W⁻¹ * t * W * (W⁻¹ * map F Q G q (map F M' Q l' m') * W) := by group

end Langlands.Global.AdelicGroupPoints
