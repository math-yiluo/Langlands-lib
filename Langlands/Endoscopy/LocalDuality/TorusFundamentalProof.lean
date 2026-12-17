import Langlands.Endoscopy.LocalDuality.FundamentalClasses
import Langlands.Geometry.Building.Kottwitz.TorusFundamentalComparisonProof

/-! # Cocharacters of a torus and its algebraic fundamental group -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation
open scoped _root_.CategoryTheory.MonObj

universe u v w

section Coinvariants

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]
  {N : Type w} [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}

private theorem torsionMap_leftInverse (f : IntertwiningMap ρ τ) (g : IntertwiningMap τ ρ)
    (h : Function.LeftInverse g f) : Function.LeftInverse (torsionMap g) (torsionMap f) := by
  intro x
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  change Coinvariants.map τ ρ g (Coinvariants.map ρ τ f x.toAdd.val) = x.toAdd.val
  obtain ⟨m, hm⟩ := Coinvariants.mk_surjective ρ x.toAdd.val
  rw [← hm, Coinvariants.map_mk, Coinvariants.map_mk, h m]

/-- A bijective intertwiner induces a bijection on torsion coinvariants. -/
theorem torsionMap_bijective (f : IntertwiningMap ρ τ) (hf : Function.Bijective f) :
    Function.Bijective (torsionMap f) := by
  let e := f.ofBijective hf
  let g := e.symm.toIntertwiningMap
  exact ⟨(torsionMap_leftInverse f g e.symm_apply_apply).injective,
    (torsionMap_leftInverse g f e.apply_symm_apply).surjective⟩

end Coinvariants

/-- The whole-torus comparison is bijective and computes the map for any
factorization through a maximal torus on cocharacter representatives. -/
theorem torusFundamental : TorusFundamentalStatement.{u} := by
  intro F K _ _ _ _ T hT
  let hR := hT.isConnectedReductive_of_fieldSplitting
  let t := wholeTorusChoice F T hT
  let c := chosenChoice F T.toGrp hR
  have hp : Function.Bijective (t.projection K) := by
    refine ⟨LinearMap.ker_eq_bot.mp ?_, (t.corootImage K).mkQ_surjective⟩
    exact (Submodule.ker_mkQ _).trans
      (Geometry.Building.Kottwitz.torusChoice_corootImage_eq_bot F K T hT t)
  have hc := ((algebraicFundamentalGroupComparison F K T.toGrp hR).1 t c).2.2.1
  have hb : Function.Bijective (torusToFundamental F K T hT) := hc.comp hp
  refine ⟨hb, torsionMap_bijective _ hb, ?_⟩
  intro G hG a f ν
  let b := chosenChoice F G hG
  let p := CommGroupScheme.groupHom f ≫ a.inclusion
  let e := (CommGroupScheme.baseChange (algebraBaseMap F K)).map f
  have he : t.IsTorusFactorization K a p e := by
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    change B.map (𝟙 T.toGrp) ≫ B.map (CommGroupScheme.groupHom f ≫ a.inclusion) =
      B.map (CommGroupScheme.groupHom f) ≫ B.map a.inclusion
    rw [B.map_id, Category.id_comp, B.map_comp]
  have hm := algebraicFundamentalGroupMap F K T.toGrp G hR hG t b p
  have hn := hm.2.2.2 c b
  rw [(algebraicFundamentalGroupComparison F K G hG).2.1 b, LinearMap.id_comp] at hn
  exact (DFunLike.congr_fun hn.symm (t.projection K ν)).trans (hm.2.1.2 a e he ν)

end Langlands.Endoscopy.LocalDuality
