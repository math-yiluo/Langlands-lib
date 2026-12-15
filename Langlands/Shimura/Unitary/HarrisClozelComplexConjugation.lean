import Langlands.Shimura.Unitary.HarrisClozelComplexRealization
import Langlands.Representation.RealReductive.ComplexRegularUnitaryUniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open Langlands.Archimedean Langlands.RealReductive.ComplexGroupGK
open Langlands.Shimura.ClozelRealPlace
open scoped Classical Matrix

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- Entrywise complex conjugation on the one-coordinate matrix group. -/
def complexConjugation (n : ℕ) : ComplexGroup n ≃* ComplexGroup n :=
  (complexMatrixChart n).toMulEquiv.trans
    ((Units.mapEquiv (Complex.conjAe.mapMatrix (m := Fin n)).toRingEquiv.toMulEquiv).trans
      (complexMatrixChart n).symm.toMulEquiv)

theorem matrixOf_complexConjugation (g : ComplexGroup n) :
    matrixOf (complexConjugation n g) = (matrixOf g).map (starRingEnd ℂ) := rfl

theorem complexConjugation_twice (g : ComplexGroup n) :
    complexConjugation n (complexConjugation n g) = g := by
  apply (complexMatrixChart n).injective
  apply Units.ext
  change matrixOf (complexConjugation n (complexConjugation n g)) = matrixOf g
  rw [matrixOf_complexConjugation, matrixOf_complexConjugation]
  ext i j
  exact star_star _

theorem continuous_complexConjugation (n : ℕ) : Continuous (complexConjugation n) := by
  have h : Continuous (Complex.conjAe.mapMatrix (m := Fin n)) :=
    (Complex.conjAe.mapMatrix (m := Fin n)).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  apply (complexMatrixChart n).symm.continuous.comp
    (f := fun g : ComplexGroup n => Units.mapEquiv
      (Complex.conjAe.mapMatrix (m := Fin n)).toRingEquiv.toMulEquiv (complexMatrixChart n g))
  rw [Units.continuous_iff]
  exact ⟨h.comp (Units.continuous_val.comp (complexMatrixChart n).continuous),
    h.comp (Units.continuous_coe_inv.comp (complexMatrixChart n).continuous)⟩

private theorem conjugation_compact {g : ComplexGroup n} (hg : g ∈ (compactInvolution n).unitary) :
    complexConjugation n g ∈ (compactInvolution n).unitary := by
  rw [mem_compact_iff] at hg ⊢
  rw [matrixOf_complexConjugation]
  have h := congrArg (Complex.conjAe.mapMatrix (m := Fin n)) hg
  rw [map_mul, map_one] at h
  have he : star ((matrixOf g).map (starRingEnd ℂ)) =
      Complex.conjAe.mapMatrix (star (matrixOf g)) := by
    ext i j
    rfl
  rw [he]
  exact h

/-- Conjugation leaves the compact-finite subspace unchanged. -/
theorem complexFinite_conjugation (P : ComplexGroupRepresentation n) :
    (complexFinite n (P.action.comp (complexConjugation n).toMonoidHom)).toSubmodule =
      (complexFinite n P.action).toSubmodule := by
  set ρθ := (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
    (P.action.comp (complexConjugation n).toMonoidHom)).comp (compactInvolution n).unitary.subtype
    with hρθ
  set ρ := (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.action).comp
    (compactInvolution n).unitary.subtype with hρ
  have h : ∀ v, FiniteVectors.orbitSpan ρθ v = FiniteVectors.orbitSpan ρ v := by
    intro v
    unfold FiniteVectors.orbitSpan
    congr 1
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(complexConjugation n) k, conjugation_compact k.2⟩, ?_⟩
      rw [hρ, hρθ]
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(complexConjugation n) k, conjugation_compact k.2⟩, ?_⟩
      rw [hρ, hρθ]
      change P.action ((complexConjugation n) ((complexConjugation n) k)) v = P.action k v
      rw [complexConjugation_twice]
  have key : ∀ v, FiniteVectors.IsFiniteVector ρθ v ↔ FiniteVectors.IsFiniteVector ρ v := by
    intro v
    unfold FiniteVectors.IsFiniteVector
    rw [h v]
  ext v
  exact key v

/-- Exchange the two complex factors. -/
def complexFlip (n : ℕ) : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool where
  toFun X := HarrisUnitaryLieAlgebra.mk (fun b => X.matrices (!b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    rw [HarrisUnitaryLieAlgebra.matrices_lie]
    exact congrFun (HarrisUnitaryLieAlgebra.matrices_lie X Y) (!b)

theorem complexFlip_complexification (X : MatrixAlgebra n) :
    complexFlip n (complexification X) =
      complexification (fun _ => (X ()).map (starRingEnd ℂ)) := by
  apply HarrisUnitaryLieAlgebra.ext
  funext b
  cases b
  · rfl
  · ext i j
    exact (star_star _).symm

theorem complexFlip_blockHom (b : Bool) :
    (complexFlip n).comp (blockHom b) = blockHom (!b) := by
  apply LieHom.ext
  intro X
  rw [LieHom.comp_apply, blockHom_apply, blockHom_apply]
  apply HarrisUnitaryLieAlgebra.ext
  funext c
  change (Pi.single b X : Bool → Matrix (Fin n) (Fin n) ℂ) (!c) =
    (Pi.single (!b) X : Bool → Matrix (Fin n) (Fin n) ℂ) c
  cases b <;> cases c <;> simp

/-- Pull back a representation along entrywise conjugation. -/
def conjugatedComplexRep (P : ComplexGroupRepresentation n) : ComplexGroupRepresentation n where
  Space := P.Space
  action := P.action.comp (complexConjugation n).toMonoidHom
  continuous_action := P.continuous_action.comp ((continuous_complexConjugation n).prodMap continuous_id)
  unitary g x y := P.unitary _ x y
  irreducible := ⟨P.irreducible.1, fun W hW hi => P.irreducible.2 W hW fun g w hw => by
    obtain ⟨a, rfl⟩ := (complexConjugation n).surjective g
    exact hi a w hw⟩
  lie := ((LinearEquiv.ofEq _ _ (complexFinite_conjugation P)).symm.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp
    (P.lie.comp (complexFlip n))
  differentiates c X hc x := by
    have hd : IsComplexTangent (fun t => complexConjugation n (c t))
        (fun _ => (X ()).map (starRingEnd ℂ)) :=
      ⟨by simp only [hc.1, map_one], fun i j => (hc.2 i j).star⟩
    have h := P.differentiates _ _ hd ⟨(x : P.Space), (complexFinite_conjugation P).le x.2⟩
    rw [← complexFlip_complexification] at h
    exact h

end Langlands.Shimura.HarrisClozel
