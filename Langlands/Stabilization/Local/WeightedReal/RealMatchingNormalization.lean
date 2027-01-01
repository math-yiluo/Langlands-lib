import Langlands.Stabilization.Local.WeightedReal.RealAuxiliaryImage
import Langlands.Stabilization.Local.WeightedReal.RealNormalization
import Langlands.Endoscopy.GeometricTransfer.ArchMatching

/-! # Normalization of the geometric matching image over the reals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean ArchIntegrals
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Stable forms on the auxiliary stable quotient whose pullbacks belong
to the natural image of the given compact-side space. -/
def realStableImage (h : Transfer.Archimedean.OrbitalStatement.{0}) (Y : SmoothTarget ℝ)
    (T : ∀ p : Regular Y.J.α, StableRepresentatives Y.J.α p)
    (M : Submodule ℂ ((realArchOrbital Y.J.V (auxiliarySource Y.S) h).Q →L[ℂ] ℂ)) :
    Submodule ℂ (SI Y.S Y.J.V (stable_converges Y.S Y.J.V h) T →L[ℂ] ℂ) :=
  let l := stable_converges Y.S Y.J.V h
  let i : (SI Y.S Y.J.V l T →L[ℂ] ℂ) →ₗ[ℂ] ((upstairs Y.S Y.J.V l).Q →L[ℂ] ℂ) :=
    { toFun := fun ε => ε.comp (stabilize Y.S Y.J.V l T)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (stableSpace Y.S Y.J.V l T).geometric (realAuxiliaryOrbits Y) ⊓
    (realAuxiliaryImage h Y M).comap i

/-- Dual pairing along all solutions of the specified row equations. -/
def rowDualImage (A B : ArchOrbital.{0,0,0}) (m : Matching A.tests B.tests)
    (M : Submodule ℂ (B.Q →L[ℂ] ℂ)) : Submodule ℂ (A.Q →L[ℂ] ℂ) where
  carrier := {ξ | ∃ ε ∈ M, ∀ (f : A.tests.Test) (y : B.Q),
    (∀ j : m.regular, B.tests.eval j.val y = m.row j f) → ξ (A.proj f) = ε y}
  zero_mem' := ⟨0, M.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro ξ ξ' ⟨ε, he, hp⟩ ⟨ε', he', hp'⟩
    exact ⟨ε + ε', M.add_mem he he', fun f y hy => congrArg₂ (· + ·) (hp f y hy) (hp' f y hy)⟩
  smul_mem' := by
    rintro c ξ ⟨ε, he, hp⟩
    exact ⟨c • ε, M.smul_mem c he, fun f y hy => congrArg (c • ·) (hp f y hy)⟩

set_option maxHeartbeats 3500000 in
/-- The inverse twist determinant converts an individual raw witness to
a normalized one. In the image of a subspace this scale is absorbed. -/
def RealMatchingNormalizationStatement : Prop :=
  Transfer.Archimedean.MatchingStatement.{0} →
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (X : SmoothGroup ℝ)
    (D : SourceData X.α) (C : Neutral D),
    let k := source_converges D X.V h
    let A := realArchOrbital X.V D h
    let B := invariant D C X.V k
    ∃ (e : A.Q ≃L[ℂ] B.Q) (d : (B.Q →L[ℂ] ℂ) ≃ₗ[ℂ] (A.Q →L[ℂ] ℂ)),
      (∀ f, e (A.proj f) = B.proj f) ∧ (∀ ξ y, d ξ y = ξ (e y)) ∧
      (∀ ξ, d ξ ∈ realGeom X.V D h ↔ ξ ∈ B.geometric (realOrbit X.α)) ∧
      ∀ (Y : SmoothTarget ℝ) (N : NormData X.α Y.θ) (b : N.Pairs Y.E → ℂˣ),
      FactorLaw N D Y.S b → CompatibleMeasures N D Y.S →
      ∀ (R : ∀ δ : N.rows Y.E, N.Representatives Y.E δ.val)
        (T : ∀ p : Regular Y.J.α, StableRepresentatives Y.J.α p),
      let l := stable_converges Y.S Y.J.V h
      let S := stableSpace Y.S Y.J.V l T
      let m := ArchIntegrals.matching N D C Y.S X.V Y.J.V k l R T b
      (∀ (ξ : B.Q →L[ℂ] ℂ) (ε : S.Q →L[ℂ] ℂ),
        (∀ (f : X.tests) (g : S.tests.Test), Matches N D Y.S b f (toAux Y.S Y.J.V g) →
          d ξ (A.proj f) = ε (S.proj g)) ↔
        ∀ (f : X.tests) (y : S.Q), (∀ j : m.regular, S.tests.eval j.val y = m.row j f) →
          ξ (B.proj f) = (twistDet N)⁻¹ * ε y) ∧
      (Y.S.Coherent →
        ∀ (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure]
          (J : GroupScheme (Spec (CommRingCat.of ℝ))) (j : J ⟶ Y.J.G), IsDerivedSubgroup j →
        ∀ M, RealFibreConditions h Y.J (auxiliarySource Y.S) j M →
          (B.geometric (realOrbit X.α) ⊓ rowDualImage B S m (realStableImage h Y T M)).map
            d.toLinearMap = realMatchingImage h X Y N D b M)

#check realStableImage
#check rowDualImage
#check RealMatchingNormalizationStatement

end Langlands.Stabilization.Local.WeightedReal
