import Langlands.Endoscopy.Weighted.CentralTorusShifts
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback
import Langlands.GroupScheme.Torus.HomKernelDiagonalizable
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Evaluating a split central shift and its image on geometric points -/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted
universe u v
variable {K : Type v} [Field K] {F : Type u} [Field F]
  {I J : Type} [Fintype I] [Fintype J]

/-- Integral coordinates on a geometric split torus. -/
structure ShiftCoordinates (K : Type v) [Field K] (I : Type) where
  T : CommGroupScheme (Spec (CommRingCat.of K))
  split : IsSplitTorus T.toGrp
  coord : characterLattice T ≃+ (I → ℤ)

namespace ShiftCoordinates
variable (C : ShiftCoordinates K I) (emb : F →+* K)

local notation "U" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

private def values (a : Torus F I) :
    Multiplicative (characterLattice C.T) →* (Γ(Spec (CommRingCat.of K), ⊤))ˣ where
  toFun χ := Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom
    (Units.map emb.toMonoidHom (LogGerm.eval (C.coord χ.toAdd) a))
  map_one' := by simp [LogGerm.eval]
  map_mul' χ ψ := by simp [LogGerm.eval, zpow_add, Finset.prod_mul_distrib]

/-- The point of the torus whose character evaluations are the given monomials. -/
def point : Torus F I →* rationalPoints C.T.toGrp where
  toFun a := (characterLattice.pointCharactersEquiv C.T C.split U).symm (C.values emb a)
  map_one' := by
    rw [show C.values emb 1 = 1 by ext χ; simp [values, LogGerm.eval], map_one]
  map_mul' a b := by
    rw [show C.values emb (a * b) = C.values emb a * C.values emb b by
          ext χ
          simp [values, LogGerm.eval, mul_zpow, Finset.prod_mul_distrib], map_mul]

private theorem point_values (a : Torus F I) :
    characterLattice.pointCharacters C.T U (C.point emb a) = C.values emb a :=
  (characterLattice.pointCharactersEquiv C.T C.split U).apply_symm_apply (C.values emb a)

theorem point_apply (a : Torus F I) (χ : characterLattice C.T) :
    characterLattice.pointCharacters C.T U (C.point emb a) (.ofAdd χ) =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom
        (Units.map emb.toMonoidHom (LogGerm.eval (C.coord χ) a)) := by
  rw [C.point_values]
  rfl

set_option maxHeartbeats 800000 in
theorem characterValue (a : Torus F I) (χ : characterLattice C.T) :
    (Lie.characterValue (A := K) χ (GroupScheme.constantPoint C.T.toGrp (C.point emb a) _) : K) =
      emb (LogGerm.eval (C.coord χ) a : F) := by
  have h := Gm.affinePointsEquiv_naturality (S := Spec (CommRingCat.of K))
    (CommRingCat.ofHom (algebraMap K K)) (𝟙 _)
    (C.point emb a ≫ (CommGroupScheme.groupHom χ).hom.hom)
  unfold Lie.characterValue
  erw [constantPoint_comp (CommGroupScheme.groupHom χ) (C.point emb a)]
  refine (congrArg Units.val h).trans ?_
  change (algebraMap K K) ((Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom
    (characterLattice.pointCharacters C.T U (C.point emb a) (.ofAdd χ))) : K) = _
  rw [C.point_apply]
  simp

/-- An equality on character lattices gives equality of the translated
geometric points for the same matrix as the logarithmic pullback. -/
theorem map_point (B : ShiftCoordinates K J) (f : C.T.toGrp ⟶ B.T.toGrp)
    (D : J → I → ℤ)
    (h : ∀ χ, C.coord (characterLattice.comapHom f χ) = pullChar D (B.coord χ))
    (a : Torus F I) :
    rationalPoints.map f (C.point emb a) = B.point emb (torusMap D a) := by
  apply (characterLattice.pointCharacters_bijective B.T B.split U).injective
  apply MonoidHom.ext
  intro χ
  change characterLattice.pointCharacters B.T U (C.point emb a ≫ f.hom.hom) (.ofAdd χ.toAdd) =
    characterLattice.pointCharacters B.T U _ (.ofAdd χ.toAdd)
  rw [characterLattice.pointCharacters_comp_hom, C.point_apply, B.point_apply, h, eval_torusMap]

end ShiftCoordinates
end Langlands.Endoscopy.Weighted
