import Langlands.Global.EvenOrthogonalGenericParameter
import Langlands.Representation.Smooth.Definitions
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalLeviParameter

/-!
# Compatibility at a finite place for even special orthogonal groups

Arthur's Theorem 1.5.2 (p. 46) uses the local packets in (1.5.3) (p. 45).
In the application in §2.3, pp. 84–85, the smaller group has a generic global
parameter. Its standard image at the distinguished place must give the standard
image of the local parameter. The representation of the special orthogonal group
occurs upon restriction from the full orthogonal packet.
-/

noncomputable section

universe u uP uA v w i g r o a y

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Correspondence Langlands.Weil.Local
open Langlands.Endoscopy.EvenOrthogonal.MatrixModel (evenIndex IsDiscriminantCharacter)

namespace Langlands.Global.EvenOrthogonalGroupScheme

/-- Identify the identity subgroups of the packet groups with the local special
orthogonal matrix groups for the fixed discriminant. -/
abbrev PacketPointIdentifications {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (du : F.Carrierˣ) (eta : Option (Quadratic (localWeilGroup F)))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) :=
  ∀ (m : ℕ) (ψ : (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).Param),
    ((L.table (evenIndex m eta).extension).group ((evenIndex m eta).key ψ)).identity.toSubgroup
      ≃ₜ* EvenOrthogonal.MatrixModel.points m du

/-- The packet system with its chosen identifications satisfies the localization
condition of Arthur §2.3 below `N`. For a discrete globalization with generic standard
image away from `u`, the given local representation occurs on restriction of a
tempered packet whose standard parameter is the direct sum of the GL parameters at `u`.
The case `m = 0` requires a nonsplit binary torus. -/
def IsLocalGlobalCompatible {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (du : F.Carrierˣ) (eta : Option (Quadratic (localWeilGroup F)))
    (cGL : FullMap.{u,uP,uA} F) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (eL : PacketPointIdentifications F du eta L) (N : ℕ) : Prop :=
  IsDiscriminantCharacter F du eta →
  ∀ m : ℕ, (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).degree < N →
  ∀ (V : Type y) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (EvenOrthogonal.MatrixModel.points m du) V)
    [MeasurableSpace (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du))]
    [BorelSpace (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du))]
    (ν : Measure (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du)))
    [ν.IsHaarMeasure],
    (m = 0 → ¬ IsSquare du.val) → π.IsIrreducible → IsSquareIntegrableModCenter π ν →
  ∀ (K : Type u) [Field K] [NumberField K] (u : FinitePlace K)
    (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
    (heu' : Continuous eu.symm) (d : Kˣ) (a : F.Carrierˣ)
    (hd : eu ↑(du * a ^ 2) = algebraMap K (placeCompletion K (.inr u)) d)
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v))),
    (∀ v : FinitePlace K, v ≠ u → IsPlaceSpecialMaximalCompact m d v (Kf v)) →
    {v : FinitePlace K | Kf v ≠ integralSubgroup K m d v}.Finite →
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K m d)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (evenSO K m d))).IsMulRightInvariant]
    (P : Submodule ℂ (QuotientL2 K (evenSO K m d) T i
      (positiveRationalQuotientHaarMeasure K (evenSO K m d) T i)))
    (Tu : V →ₗ[ℂ] P),
    IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu →
  ∀ (D : ∀ n : ℕ, GeneralLinearCuspidalData K n) (r : ℕ) (Nj : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (Nj j)).space),
    IsGenericGlobalParameter.{u,y,uP,uA} K m d T i hi I e hc u Kf P D r Nj Pc →
  ∀ (W : Fin r → Type y) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (σ : ∀ j, Representation ℂ (GeneralLinear (Nj j) F.Carrier) (W j))
    (Tj : ∀ j, W j →ₗ[ℂ] Pc j),
    (∀ j, (σ j).IsIrreducible ∧ Langlands.IsAdmissible (σ j) ∧ Tj j ≠ 0 ∧
      ∀ (g : GeneralLinear (Nj j) F.Carrier) (x : W j),
        (Tj j (σ j g x) : (D (Nj j)).space) =
          (D (Nj j)).action (GeneralLinearCuspidalData.placeInclusion K (Nj j) u
            (Matrix.GeneralLinearGroup.map eu.toRingHom g)) (Tj j x)) →
  ∃ ψ : (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).Param,
    RepresentsIdentityOccurrence
      (L.table (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).extension)
      ((evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).key ψ) (eL m ψ) π ∧
    ∃ φ : LRep .nonarchimedean
        (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).Weil
        (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (evenIndex m eta) ψ φ ∧
      ∃ φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
          (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).degree,
        (∀ (w : (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).Weil)
            (x : SL₂), φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)) ∧
        ∃ ρ : ∀ j, LRep .nonarchimedean (ClassicalReflection.Tower.base F) (Nj j),
          (∀ j (hj : 0 < Nj j), IsGLParameterOf F cGL ⟨Nj j, hj⟩
            (baseWeilEquiv F).toMulEquiv.toMonoidHom (ρ j) (σ j)) ∧
          ∃ (eσ : (Σ j, Fin (Nj j)) ≃
              Fin (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).degree)
            (A : ComplexGL
              (evenIndex m eta : Classification.Index (Quadratic (localWeilGroup F))).degree),
            ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL _) : Matrix _ _ ℂ) =
              Matrix.reindex eσ eσ
                (Matrix.blockDiagonal' fun j => ((ρ j).val t : Matrix _ _ ℂ))

end Langlands.Global.EvenOrthogonalGroupScheme
