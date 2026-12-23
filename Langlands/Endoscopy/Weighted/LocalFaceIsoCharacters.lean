import Langlands.Endoscopy.Weighted.LocalFaceIsoRadicals

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie LeviDescentActual
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    {C' : LocalLevi π ρ' S'} {e' : V ≃ₗ[ℝ] RealCocharacters D'}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (U' : LocalLieFamily C' e') (b' : RegularParameter π ρ' S')

namespace FaceIso.PreservesLevi

variable {U h ν hs b U' b'} {T : U.FaceIso h ν hs b U' b'} (hl : T.PreservesLevi)

/-- Compatibility of restrictions of rational characters with the two torus
coordinate systems, tested on the smaller fixed flat. -/
def Characters : Prop :=
  ∀ (v : fixedFlat e' ρ' S') (χ : rationalCharacters C.M),
    e v.val (ratMap D.X (LeviHeight.restrict C.P C.L χ)) =
      e' v.val (ratMap D'.X (LeviHeight.restrict C'.P C'.L (characterRestrict hl.iso.hom χ)))

theorem commutes (m : rationalPoints C'.M) :
    T.inclusion (rationalPoints.map C'.i m) = rationalPoints.map C.i (rationalPoints.map hl.iso.hom m) := by
  rw [← T.map_embedding]
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hl.iso_comp]

theorem base (hf : fixedFlat e' ρ' S' ≤ fixedFlat e ρ S) (hc : hl.Characters) :
    T.Base (rationalPoints.map hl.iso.hom) := by
  refine ⟨hl.commutes, fun m => ?_⟩
  let y := -valuationHeight C'.M m
  let v := LeviHeight.lift C'.P C'.L ρ' e' U'.height y
  let a : fixedFlat e ρ S := ⟨v.val, hf v.property⟩
  suffices LeviHeight.lift C.P C.L ρ e U.height
      (-valuationHeight C.M (rationalPoints.map hl.iso.hom m)) = a from
    congrArg Subtype.val this
  apply U.height.injective
  apply AddMonoidHom.ext
  intro χ
  change e _ (ratMap D.X (LeviHeight.restrict C.P C.L χ)) =
    e v.val (ratMap D.X (LeviHeight.restrict C.P C.L χ))
  rw [LeviHeight.lift_apply, hc v χ]
  unfold v
  rw [LeviHeight.lift_apply]
  simp only [y, valuationHeight, neg_neg, AddMonoidHom.comp_apply,
    rationalCharacterValuation_characterRestrict]

theorem heights (hf : fixedFlat e' ρ' S' ≤ fixedFlat e ρ S) (hc : hl.Characters) : T.Heights :=
  (hl.base hf hc).heights hl.radicals

end FaceIso.PreservesLevi
end Langlands.Endoscopy.Weighted.LocalLieFamily
