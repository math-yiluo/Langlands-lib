import Langlands.Endoscopy.Weighted.LeadingHeight
import Langlands.GroupScheme.Rational.SplitTorusLeviProjection

/-! # Invariance of the height difference under the centralizer parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Plancherel
open scoped ValuativeRel CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LocalParabolic

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : IntegralModel ↥𝒪[F] F G} {i : M ⟶ G} (D : LocalParabolic B i)

/-- Left translation by a rational point of the parabolic adds the valuation height of its
Levi component. -/
theorem height_parabolic_mul (b : rationalPoints D.P) (g : rationalPoints G) :
    D.height (rationalPoints.map D.p b * g) =
      valuationHeight M (rationalPoints.map D.retract b) + D.height g := by
  obtain ⟨_, ⟨a, rfl⟩, k, hk, hg⟩ := Set.eq_univ_iff_forall.mp D.covering g
  have ha : (rationalPoints.map D.p a)⁻¹ * g ∈ B.integralPoints := by
    rw [← hg, inv_mul_cancel_left]
    exact hk
  rw [D.height_eq g a ha, D.height_eq _ (b * a) (by
    rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact ha), map_mul]
  unfold valuationHeight
  rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add]

end LocalParabolic

namespace ParabolicPair

variable {G G' L L' : GroupScheme (Spec (CommRingCat.of F))}
  {B : IntegralModel ↥𝒪[F] F G} {B' : IntegralModel ↥𝒪[F] F G'} {ψ : G' ⟶ G}
  {j : L ⟶ G} {j' : L' ⟶ G'} (E : ParabolicPair B B' ψ j j')

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The two Levi projections of the parabolic of `G'`, through `Q` and through `Q'`, have
the same pullback of every rational character of `L`. -/
theorem retract_comp_character (χ : rationalCharacters L) :
    (E.parabolic ≫ E.Q.retract) ≫ χ.toMul = (E.Q'.retract ≫ E.levi) ≫ χ.toMul := by
  obtain ⟨U, r, _, hr, hmul, _, _⟩ := E.Q'.levi.exists_unipotentRadical_retraction
  apply hom_eq_to_splitTorus_of_levi E.Q'.l r hr.1.isUnipotent hmul isSplitTorus_gm
  simp only [← Category.assoc]
  rw [E.map_levi, Category.assoc E.levi E.Q.l, E.Q.retract_spec, E.Q'.retract_spec,
    Category.comp_id, Category.id_comp]

/-- The Levi component through `Q` of a rational point of the parabolic of `G'` has the
valuation height of its Levi component through `Q'`, restricted to the characters of `L`. -/
theorem valuationHeight_retract (b : rationalPoints E.Q'.P) :
    valuationHeight L (rationalPoints.map E.Q.retract (rationalPoints.map E.parabolic b)) =
      (valuationHeight L' (rationalPoints.map E.Q'.retract b)).comp
        (characterRestrict E.levi) := by
  rw [← valuationHeight_map]
  have h₁ : rationalPoints.map E.Q.retract (rationalPoints.map E.parabolic b) =
      rationalPoints.map (E.parabolic ≫ E.Q.retract) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have h₂ : rationalPoints.map E.levi (rationalPoints.map E.Q'.retract b) =
      rationalPoints.map (E.Q'.retract ≫ E.levi) b := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [h₁, h₂]
  unfold valuationHeight
  congr 2
  apply AddMonoidHom.ext
  intro χ
  rw [← rationalCharacterValuation_characterRestrict,
    ← rationalCharacterValuation_characterRestrict]
  congr 1
  exact congrArg Additive.ofMul (E.retract_comp_character χ)

end ParabolicPair

/-- Waldspurger's height difference is invariant under left translation by `Q'(F)`. -/
theorem heightDifferenceInvariant : HeightDifferenceInvariantStatement.{u} := by
  intro F _ _ _ _ G G' L L' _ _ B B' ψ j j' E _ b g' h
  unfold ParabolicPair.heightDifference
  have hp : rationalPoints.map ψ (rationalPoints.map E.Q'.p b) =
      rationalPoints.map E.Q.p (rationalPoints.map E.parabolic b) := by
    have : rationalPoints.map (E.Q'.p ≫ ψ) b = rationalPoints.map (E.parabolic ≫ E.Q.p) b := by
      rw [E.map_parabolic]
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using this
  rw [map_mul, hp, mul_assoc, E.Q.height_parabolic_mul, E.Q'.height_parabolic_mul,
    AddMonoidHom.add_comp, E.valuationHeight_retract]
  abel

end Langlands.Endoscopy.Weighted
