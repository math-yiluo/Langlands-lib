import Langlands.Endoscopy.Rigid.Global.LocalPairing
import Langlands.Endoscopy.Rigid.Global.Band

/-! # Localization of the global rigid band

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, (3.11). The morphism on local geometric points is dual to
restriction of characters to the decomposition subgroup of the chosen lift.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) (v : Place F)

/-- The map on finite quotients defining localization of bands. -/
def levelLocalization : LevelU (i.atPlace ι v) →* LevelPoints ι i (AlgebraicClosure (Completion v)) where
  toFun x := ofEval (fun φ => evalU (localize ι i v φ) x)
    (by rw [map_zero, evalU_zero]) (fun φ ψ => by rw [map_add, evalU_add])
  map_one' := LevelPoints.ext fun φ => map_one (evalU (localize ι i v φ))
  map_mul' x y := LevelPoints.ext fun φ => map_mul (evalU (localize ι i v φ)) x y

variable {ι i v} {j : Index F}

theorem levelLocalization_eval (x : LevelU (i.atPlace ι v)) (φ : M ι i) :
    (levelLocalization ι i v x).eval φ = evalU (localize ι i v φ) x := rfl

theorem levelLocalization_transition (h : i ≤ j) (x : LevelU (j.atPlace ι v)) :
    transition ι _ h (levelLocalization ι j v x) =
      levelLocalization ι i v (transitionU (Index.atPlace_le ι h v) x) := by
  ext φ : 1
  rw [transition_eval, levelLocalization_eval, levelLocalization_eval, localize_inflate,
    evalU_transition]

theorem levelLocalization_outside (hv : v ∉ i.places) (x : LevelU (i.atPlace ι v)) :
    levelLocalization ι i v x = 1 := by
  ext φ : 1
  rw [levelLocalization_eval, localize_outside v hv, evalU_zero, one_eval]

theorem levelLocalization_smul_eval (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (x : LevelU (i.atPlace ι v)) (φ : M ι i) :
    (levelLocalization ι i v (σ • x)).eval φ =
      Units.map (σ : AlgebraicClosure (Completion v) →* AlgebraicClosure (Completion v))
        ((levelLocalization ι i v x).eval ((decomp ι v σ)⁻¹ • φ)) := by
  rw [levelLocalization_eval, levelLocalization_eval]
  apply evalU_smul
  intro τ
  rw [← map_inv, localize_smul, inv_inv]

variable (ι v) in
/-- Kaletha's `loc_v^P` on local geometric points. -/
def bandLocalization : U (Completion v) (AlgebraicClosure (Completion v)) →ₜ*
    P ι (AlgebraicClosure (Completion v)) where
  toFun x := ⟨fun i => levelLocalization ι i v (levelProj _ x), fun i j h => by
    change transition ι _ h (levelLocalization ι j v (x.val _)) = levelLocalization ι i v (x.val _)
    rw [levelLocalization_transition, x.property]⟩
  map_one' := Subtype.ext (funext fun i => by
    change levelLocalization ι i v (levelProj _ 1) = 1
    rw [map_one, map_one])
  map_mul' x y := Subtype.ext (funext fun i => by
    change levelLocalization ι i v (levelProj _ (x * y)) =
      levelLocalization ι i v (levelProj _ x) * levelLocalization ι i v (levelProj _ y)
    rw [map_mul, map_mul])
  continuous_toFun := (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := levelLocalization ι i v)).comp
      ((continuous_apply (i.atPlace ι v)).comp continuous_subtype_val)).subtype_mk _

theorem proj_bandLocalization (x : U (Completion v) (AlgebraicClosure (Completion v))) :
    proj ι i _ (bandLocalization ι v x) = levelLocalization ι i v (levelProj _ x) := rfl

theorem proj_bandLocalization_outside (hv : v ∉ i.places)
    (x : U (Completion v) (AlgebraicClosure (Completion v))) :
    proj ι i _ (bandLocalization ι v x) = 1 :=
  levelLocalization_outside hv (levelProj _ x)

theorem bandLocalization_smul_eval (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (x : U (Completion v) (AlgebraicClosure (Completion v))) (φ : M ι i) :
    (proj ι i _ (bandLocalization ι v (σ • x))).eval φ =
      Units.map (σ : AlgebraicClosure (Completion v) →* AlgebraicClosure (Completion v))
        ((proj ι i _ (bandLocalization ι v x)).eval ((decomp ι v σ)⁻¹ • φ)) :=
  levelLocalization_smul_eval σ (levelProj _ x) φ

end Langlands.Endoscopy.Rigid.Global
