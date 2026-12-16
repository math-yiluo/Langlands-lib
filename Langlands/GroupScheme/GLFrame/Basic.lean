import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Frames of finite projective modules on affine bases -/

noncomputable section
universe u
open CategoryTheory
open scoped TensorProduct MatrixGroups

namespace Langlands.GroupScheme.GLFrame

/-- Finite projective modules with prescribed rank at every prime. -/
structure Projective (R : CommRingCat.{u}) (r : ℕ) where
  M : ModuleCat.{u} R
  [finite : Module.Finite R M]
  [projective : Module.Projective R M]
  rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r

attribute [instance] Projective.finite Projective.projective

variable {R S T : CommRingCat.{u}} {r : ℕ}

instance : Groupoid (Projective R r) where
  Hom P Q := P.M ≅ Q.M
  id P := Iso.refl P.M
  comp e e' := e ≪≫ e'
  inv e := e.symm
  id_comp e := by simp
  comp_id e := by simp
  assoc e e' e'' := by ext; simp
  inv_comp e := by simp
  comp_inv e := by simp

/-- The module isomorphism underlying an arrow. -/
abbrev iso {P Q : Projective R r} (e : P ⟶ Q) : P.M ≅ Q.M := e

/-- The standard free module of rank `r`. -/
def standard (R : CommRingCat.{u}) (r : ℕ) : Projective R r where
  M := ModuleCat.of R (Fin r → R)
  rank p := by
    let := p.nontrivial
    change Module.rankAtStalk (R := R) (Fin r → R) p = r
    simp [Module.rankAtStalk_eq_finrank_of_free]

/-- Base extension, with scalar structure specified by the given homomorphism. -/
def extend (f : R ⟶ S) (r : ℕ) : Projective R r ⥤ Projective S r where
  obj P := {
    M := (ModuleCat.extendScalars f.hom).obj P.M
    finite := by
      let := f.hom.toAlgebra
      exact inferInstanceAs (Module.Finite S (S ⊗[R] P.M))
    projective := by
      let := f.hom.toAlgebra
      exact inferInstanceAs (Module.Projective S (S ⊗[R] P.M))
    rank p := by
      let := f.hom.toAlgebra
      change Module.rankAtStalk (R := S) (S ⊗[R] P.M) p = r
      rw [Module.rankAtStalk_baseChange, P.rank] }
  map e := (ModuleCat.extendScalars f.hom).mapIso (iso e)
  map_id P := (ModuleCat.extendScalars f.hom).mapIso_refl _
  map_comp e e' := (ModuleCat.extendScalars f.hom).mapIso_trans _ _

/-- A frame over `Spec S`, in the direction from the free module. -/
abbrev Frame (P : Projective R r) (f : R ⟶ S) :=
  (Fin r → S) ≃ₗ[S] ((extend f r).obj P).M

/-- The frame of the free module given by the coordinate vectors. -/
def standardFrame (f : R ⟶ S) (r : ℕ) : Frame (standard R r) f :=
  letI := f.hom.toAlgebra
  (TensorProduct.piScalarRight R S S (Fin r)).symm

/-- Left action on frames by inverse precomposition. -/
def act {P : Projective R r} {f : R ⟶ S} (g : GL (Fin r) S) (x : Frame P f) :
    Frame P f :=
  (Matrix.GeneralLinearGroup.toLin g⁻¹).toLinearEquiv.trans x

/-- Transport a frame by an isomorphism of the underlying modules. -/
def mapFrame {P Q : Projective R r} (e : P ⟶ Q) {f : R ⟶ S} (x : Frame P f) :
    Frame Q f :=
  x.trans (iso ((extend f r).map e)).toLinearEquiv

/-- Comparison between direct and iterated extension of the same module. -/
def comp (P : Projective R r) (f : R ⟶ S) (g : S ⟶ T) :
    (extend (f ≫ g) r).obj P ⟶ (extend g r).obj ((extend f r).obj P) :=
  (ModuleCat.extendScalarsComp f.hom g.hom).app P.M

/-- Cancel scalar extension along the identity. -/
def unit (P : Projective R r) : (extend (𝟙 R) r).obj P ⟶ P :=
  (ModuleCat.extendScalarsId R).app P.M

/-- View a frame over `T` as a frame of the extension to `S` over `T`. -/
def rebase (P : Projective R r) (f : R ⟶ S) (g : S ⟶ T) :
    Frame P (f ≫ g) ≃ Frame ((extend f r).obj P) g where
  toFun x := x.trans (iso (comp P f g)).toLinearEquiv
  invFun x := x.trans (iso (comp P f g)).toLinearEquiv.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

/-- Extend a frame to a further affine test. -/
def restrict {P : Projective R r} {f : R ⟶ S} (g : S ⟶ T) (x : Frame P f) :
    Frame P (f ≫ g) :=
  (rebase P f g).symm (mapFrame (P := standard S r) (Q := (extend f r).obj P)
    x.toModuleIso (f := g) (standardFrame g r))

end Langlands.GroupScheme.GLFrame
