import Langlands.Stabilization.Singular.Untwist
import Langlands.Stabilization.Elliptic.AdelicTorusLocalization

/-! # Specialization of adelic centralizer cochains -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Singular

open GroupScheme Global Elliptic Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A coefficient field, an evaluation of adeles, and a compatible choice of geometric place. -/
structure AdelicSpecialization (F : Type) [Field F] [NumberField F] where
  L : Type
  [field : Field L]
  [algebra : Algebra F L]
  p : Adeles F →ₐ[F] L
  j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L

attribute [instance] AdelicSpecialization.field AdelicSpecialization.algebra

namespace AdelicSpecialization

variable {F : Type} [Field F] [NumberField F]
  {A G : GroupScheme (Spec (CommRingCat.of F))} (v : AdelicSpecialization F)

/-- Specialization at a finite place. -/
def finite (w : HeightOneSpectrum (𝓞 F)) : AdelicSpecialization F where
  L := w.adicCompletion F
  p := adeleFiniteEvaluation F w
  j := (PlaceEmbeddings.standard F).finite w

/-- Specialization at a real place. -/
def real (w : {w : NumberField.InfinitePlace F // w.IsReal}) : AdelicSpecialization F where
  L := w.val.Completion
  p := adeleInfiniteEvaluation F w.val
  j := (PlaceEmbeddings.standard F).infinite w.val

abbrev GroupAt := Gal(AlgebraicClosure v.L/v.L)

abbrev decomp := decompositionMonoidHom v.L v.j

abbrev Points (A : GroupScheme (Spec (CommRingCat.of F))) := Lie.AffinePoints A (AlgebraicClosure v.L)

abbrev Cochain (A : GroupScheme (Spec (CommRingCat.of F))) := v.GroupAt → v.Points A

/-- Local Galois action on geometric points. -/
def action (A : GroupScheme (Spec (CommRingCat.of F))) (σ : v.GroupAt) : v.Points A →* v.Points A :=
  Lie.affineMap A (σ.restrictScalars F).toAlgHom

/-- Coefficient specialization on geometric adelic points. -/
def point (A : GroupScheme (Spec (CommRingCat.of F))) : OverAdeles F A →* v.Points A :=
  Lie.affineMap A (Elliptic.localProjection F v.L v.p v.j)

/-- Restrict along the decomposition map and evaluate at the place. -/
def localize (b : Gal(AlgebraicClosure F/F) → OverAdeles F A) : v.Cochain A :=
  fun σ => v.point A (b (v.decomp σ))

abbrev mapPoint (a : A ⟶ G) := A.affinePointsTarget a (CommAlgCat.of F (AlgebraicClosure v.L))

def push (a : A ⟶ G) (b : v.Cochain A) : v.Cochain G := fun σ => v.mapPoint a (b σ)

def Centralizes (a : A ⟶ G) (γA : AdelicGroupPoints F G) (x : v.Points A) : Prop :=
  let y := v.point G (TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G γA)
  v.mapPoint a x * y * (v.mapPoint a x)⁻¹ = y

def IsCocycle (b : v.Cochain A) : Prop :=
  IsLocallyConstant b ∧ ∀ σ τ, b (σ * τ) = b σ * v.action A σ (b τ)

def IsCentralizing (a : A ⟶ G) (γA : AdelicGroupPoints F G) (b : v.Cochain A) : Prop :=
  v.IsCocycle b ∧ ∀ σ, v.Centralizes a γA (b σ)

/-- Equivalence of local representatives by an element of the local geometric centralizer. -/
def Equivalent (a : A ⟶ G) (γA : AdelicGroupPoints F G) (b b' : v.Cochain A) : Prop :=
  ∃ x, v.Centralizes a γA x ∧ ∀ σ, b σ = x⁻¹ * b' σ * v.action A σ x

/-- Triviality in the centralizer. -/
def CentralBoundary (a : A ⟶ G) (γA : AdelicGroupPoints F G) (b : v.Cochain A) : Prop :=
  ∃ x, v.Centralizes a γA x ∧ ∀ σ, b σ = x⁻¹ * v.action A σ x

/-- Triviality in the ambient group. -/
def Boundary (b : v.Cochain A) : Prop := ∃ x, ∀ σ, b σ = x⁻¹ * v.action A σ x

end AdelicSpecialization

/-- Localization of cocycles, pushforwards, and centralizer coboundaries. -/
def CocycleLocalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {A G : GroupScheme (Spec (CommRingCat.of F))}
    (v : AdelicSpecialization F) (a : A ⟶ G) (γA : AdelicGroupPoints F G),
    (∀ b, IsCentralizingCocycle a γA b → v.IsCentralizing a γA (v.localize b)) ∧
    (∀ b, v.localize (adelicPush a b) = v.push a (v.localize b)) ∧
    (∀ b, v.CentralBoundary a γA b → v.Boundary b ∧ v.CentralBoundary (𝟙 G) γA (v.push a b)) ∧
    ∀ b : Gal(AlgebraicClosure F/F) → OverAdeles F G,
      (∃ t : OverAdeles F G,
        let y := TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G γA
        t * y * t⁻¹ = y ∧ ∀ σ, b σ = t⁻¹ * TensorGaloisPoint.conjugate F (AlgebraicClosure F)
          (Adeles F) G σ t) → v.CentralBoundary (𝟙 G) γA (v.localize b)

end Langlands.Stabilization.Singular
