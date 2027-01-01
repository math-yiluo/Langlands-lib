import Langlands.Geometry.Building.TameDescent.SplitWeilTorusDepth
import Langlands.Geometry.Building.TameDescent.SplitWeilTorusCharacters
import Langlands.Geometry.Building.TameDescent.SplitWeilTorusValuation
import Langlands.Geometry.Building.TameDescent.SplitWeilTorusProjection
import Langlands.Geometry.Building.TameDescent.SplitWeilTorusStandard

/-! # Scaled depth via the conjugate factors of a Weil restriction -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

namespace SplitWeilDepth

section Comparison

variable (k L Ω Ω' : Type u) [Field k] [Field L] [Field Ω] [Field Ω']
  [Algebra k L] [Algebra k Ω] [Algebra L Ω'] [FiniteDimensional k L]
  [Algebra.IsSeparable k L] [IsSepClosed Ω]
  (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
  [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hSplit : IsSplitTorus T.toGrp)
  (U : CommGroupScheme (Spec (CommRingCat.of k))) (j : U.toGrp ≅ weilRestriction k L T.toGrp)
  (v : AddValuation Ω (WithTop ℝ)) (w : AddValuation Ω' (WithTop ℝ))
  {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s)
  (hval : ∀ (τ : L →ₐ[k] Ω) (a : L), ((r : ℝ) : WithTop ℝ) ≤ v (τ a) ↔
    ((s : ℝ) : WithTop ℝ) ≤ w (algebraMap L Ω' a))

include hSplit hr hs hval in
/-- Over a separably closed field the embedding product detects character depth.
If the upper torus is split and the depths match under every embedding, each
factor gives exactly the same condition on the upper rational point. -/
theorem mem_extended_weil_iff (x : rationalPoints U.toGrp) :
    x ∈ extendedCharacterCongruence k Ω v U.toGrp r ↔
      weilRationalPointsEquiv k L T.toGrp (rationalPoints.map j.hom x) ∈
        extendedCharacterCongruence L Ω' w T.toGrp s := by
  classical
  let : Fintype (L →ₐ[k] Ω) := Fintype.ofFinite _
  have hsplit (a : L) : ((minpoly k a).map (algebraMap k Ω)).Splits :=
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable k a)
  let Q := AffineWeil.embeddingFactor k L Ω T.toGrp
  let H := baseChanged k Ω U.toGrp
  let : IsCommMonObj H.X := ((CommGroupScheme.baseChange (baseMap k Ω)).obj U).comm
  let : ∀ τ, IsCommMonObj (Q τ).X := fun τ =>
    ((CommGroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj T).comm
  let f : H ≅ GroupScheme.pi Q := (GroupScheme.baseChange (baseMap k Ω)).mapIso j ≪≫
    AffineWeil.embeddingProductIso k L Ω hsplit T.toGrp
  let y := rationalPoints.map j.hom x
  let z := weilRationalPointsEquiv k L T.toGrp y
  have heq (τ : L →ₐ[k] Ω) :
      rationalPoints.map (f.hom ≫ Pi.π Q τ) (rationalExtend k Ω U.toGrp x) ∈
        characterCongruence v (Q τ) r ↔ z ∈ extendedCharacterCongruence L Ω' w T.toGrp s := by
    let : Algebra L Ω := τ.toRingHom.toAlgebra
    have hp : rationalPoints.map (f.hom ≫ Pi.π Q τ) (rationalExtend k Ω U.toGrp x) =
        rationalExtend L Ω T.toGrp z := by
      change rationalPoints.map (((GroupScheme.baseChange (baseMap k Ω)).map j.hom ≫
        (AffineWeil.embeddingProductIso k L Ω hsplit T.toGrp).hom) ≫ Pi.π Q τ) _ = _
      rw [Category.assoc, rationalPoints.map_comp_apply, ← rationalExtend_map]
      exact embedding_projection_extend k L Ω hsplit T.toGrp τ y
    rw [hp, mem_extendedCharacterCongruence]
    exact (mem_extended_of_split_iff L Ω T hSplit v hr z).trans
      ((forall_congr' fun χ => hval τ ((rationalCharacterEval χ z : L) - 1)).trans
        (mem_extended_of_split_iff L Ω' T hSplit w hs z).symm)
  refine (mem_characterCongruence_product_iff v Q f r (rationalExtend k Ω U.toGrp x)).trans ?_
  exact ⟨fun h => (heq IsSepClosed.lift).mp (h _), fun h τ => (heq τ).mpr h⟩

include hSplit hr hs hval in
/-- The two successive point maps transport the full subgroup. -/
theorem map_extended_weil :
    ((extendedCharacterCongruence k Ω v U.toGrp r).map (rationalPoints.map j.hom)).map
      (weilRationalPointsEquiv k L T.toGrp).toMonoidHom =
      extendedCharacterCongruence L Ω' w T.toGrp s := by
  have hm := mem_extended_weil_iff k L Ω Ω' T hSplit U j v w hr hs hval
  ext z : 1
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hm x).mp hx
  · intro hz
    let E := weilRationalPointsEquiv k L T.toGrp
    let x := rationalPoints.map j.inv (E.symm z)
    have hx : rationalPoints.map j.hom x = E.symm z := by
      unfold x
      rw [← rationalPoints.map_comp_apply, j.inv_hom_id]
      simp [rationalPoints.map_apply]
    refine ⟨E.symm z, ⟨x, (hm x).mpr ?_, hx⟩, E.apply_symm_apply z⟩
    rw [hx, E.apply_symm_apply]
    exact hz

end Comparison

end SplitWeilDepth

/-- The minimal congruent depth of the Weil restriction of a split upper torus
is transported to `e * r` in the upper normalization. -/
theorem splitWeilTorusDepth : SplitWeilTorusDepthStatement.{u} := by
  intro F _ _ _ _ l _ _ _ _ _ _ _ _ e _ _ K L _ _ _ _ _ _ _ hdeg hord T _ _ _ hT hSplit U _ hU j r hr
  have he : 0 < e := hdeg ▸ Module.finrank_pos (R := K) (M := L)
  have hs : 0 < (e : ℝ≥0) * r := mul_pos (by exact_mod_cast he) hr
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  rw [minimalCongruentPoints_eq_geometric_of_weil_split F L T hSplit U hU j hr,
    minimalCongruentPoints_eq_geometric_of_split l T hT hSplit hs]
  refine SplitWeilDepth.map_extended_weil K L (SeparableClosure F) (SeparableClosure l)
    T hSplit U j (algebraicExtensionAddValuation F (SeparableClosure F))
    (algebraicExtensionAddValuation l (SeparableClosure l)) hr hs ?_
  intro τ a
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    MaximalUnramified.geometricDepth_embedding_iff F l he hord τ a r

end Langlands.Geometry.Building
