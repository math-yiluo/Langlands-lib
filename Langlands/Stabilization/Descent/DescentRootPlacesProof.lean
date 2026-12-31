import Langlands.Stabilization.Descent.DescentRootPlaces

/-! # Passing the orbit pullback identity to stable parameters -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme StableParameters GeometricCoefficients Input.Parameters
open StableCorrespondence Endoscopy.TwistedTransferFactor
attribute [local instance] StableCorrespondence.affine

universe u

namespace DescentRootPlaces

variable {K : Type} [Field K] {T U : CommGroupScheme (Spec (CommRingCat.of K))}

private theorem pullback (ξ : T ⟶ U) (χ : characterLattice U) (s : rationalPoints T.toGrp) :
    evaluate χ (rationalPoints.map (CommGroupScheme.groupHom ξ) s) = evaluate (ξ ≫ χ) s := by
  unfold evaluate
  simp only [rationalPoints.map_apply, Category.assoc]
  rfl

private theorem twice (χ : characterLattice T) (s : rationalPoints T.toGrp) :
    evaluate (χ + χ) s = evaluate χ s ^ 2 := by
  have h : rationalPoints.map (CommGroupScheme.groupHom (χ + χ)) s =
      rationalPoints.map (CommGroupScheme.groupHom χ) s *
        rationalPoints.map (CommGroupScheme.groupHom χ) s := by
    change s ≫ (χ.toMul * χ.toMul).hom.hom = _
    exact MonObj.comp_mul _ _ _
  unfold evaluate
  rw [h, map_mul, map_mul, sq]

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Input F V} {P : A.Parameters} {Q : B.Parameters}
  {R : P.Outside} {U' : Q.Outside} {v : FinitePlace F}
  {f : Change (U'.target v) (R.target v)}

private theorem localRoot (C : Chart R U' v f) (x : P.Param) (y : Q.Param)
    (h : (R.restriction v).onStab x = f.onStab ((U'.restriction v).onStab y))
    (z : LocalBar v) (b : Prop) (hz : U'.RootValue v y z b) :
    ¬ b ∧ ∃ w c, R.RootValue v x w c ∧ (z = w ∨ c ∧ z = w ^ 2) := by
  obtain ⟨p, t, e, j, hp, he, hval, hb⟩ := hz
  obtain ⟨s, hs⟩ := C.D.chart.onto (C.target t)
  obtain ⟨a, ha⟩ := C.lift t e s hs
  obtain ⟨i, hi⟩ := C.pull j
  refine ⟨mt hb.mp (C.ordinary j), (rootNorm C.D.chart s i).val,
    R.typeTwo v (C.ambient i) ∨ (R.target v).typeThree (C.ambient i), ?_, ?_⟩
  · refine ⟨f.onPair p, C.source s, a, C.ambient i, ?_, ?_, ?_, Iff.rfl⟩
    · rw [h, ← hp]
      rfl
    · rw [ha, he]
      rfl
    · rw [C.ambient_eq]
  · rw [C.child_eq, ← hs, pullback] at hval
    rcases hi with hχ | ⟨htype, hχ⟩
    · rw [hχ] at hval
      exact .inl hval.symm
    · rw [hχ, twice, Units.val_pow_eq_pow_val] at hval
      exact .inr ⟨htype, hval.symm⟩

end DescentRootPlaces

theorem descentRootPlaces : DescentRootPlacesStatement.{u} := by
  intro F _ _ V S P R L h
  have hr : P.RootComparison R := by
    intro i j y v hv
    obtain ⟨C⟩ := h i j v hv
    exact DescentRootPlaces.localRoot C _ _ (L.localize i j v hv y)
  exact ⟨hr, fun hp => hp F V S P R hr⟩

end Langlands.Stabilization.Descent
