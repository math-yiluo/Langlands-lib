import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.Global.NumberFieldAdeleTensorComparison
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.Endoscopy.LocalDuality.AbelianH1
import Langlands.Endoscopy.LocalDuality.Components

/-! # Global Tate–Nakayama duality on the adelic quotient of a torus -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic

open Global GroupScheme Endoscopy Endoscopy.LocalDuality
open ClassFieldTheory.Global ClassFieldTheory.Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Global fundamental classes normalized by the arithmetic local invariants. -/
def arithmeticClasses : FundamentalClass.ClassFamily.{0} :=
  (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{0} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{0} p).choose_spec.2.1,
      (localRelativeClassFormation.{0} p).choose_spec.1⟩).choose

variable (F : Type) [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Points over the geometric adeles, with the algebraic closure in the first factor. -/
abbrev OverAdeles (G : GroupScheme (Spec (CommRingCat.of F))) :=
  Lie.AffinePoints G (AlgebraicClosure F ⊗[F] Adeles F)

/-- Diagonal extension of geometric points. -/
def geometricDiagonal (G : GroupScheme (Spec (CommRingCat.of F))) :
    Lie.AffinePoints G (AlgebraicClosure F) →* OverAdeles F G :=
  Lie.affineMap G Algebra.TensorProduct.includeLeft

/-- Coefficients `T(Ā)/T(F̄)` in (2.1.1). -/
abbrev TorusAdeleQuotient := OverAdeles F T.toGrp ⧸ (geometricDiagonal F T.toGrp).range

/-- Conjugate the algebraic-closure factor and descend modulo diagonal points. -/
def conjugateQuotient (σ : Gal(AlgebraicClosure F/F)) :
    TorusAdeleQuotient F T →* TorusAdeleQuotient F T :=
  QuotientGroup.map _ _ (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ)
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨Lie.affineMap T.toGrp σ.toAlgHom x, ?_⟩
      unfold geometricDiagonal TensorGaloisPoint.conjugate
      rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
      congr 1)

instance quotientGaloisAction :
    MulDistribMulAction Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T) where
  smul σ x := conjugateQuotient F T σ x
  one_smul x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (geometricDiagonal F T.toGrp).range x
    exact congrArg (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range)
      (TensorGaloisPoint.conjugate_one F (AlgebraicClosure F) (Adeles F) T.toGrp y)
  mul_smul σ τ x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (geometricDiagonal F T.toGrp).range x
    exact congrArg (QuotientGroup.mk' (geometricDiagonal F T.toGrp).range)
      (TensorGaloisPoint.conjugate_mul F (AlgebraicClosure F) (Adeles F) T.toGrp σ τ y)
  smul_one σ := map_one (conjugateQuotient F T σ)
  smul_mul σ x y := map_mul (conjugateQuotient F T σ) x y

/-- Continuous first cohomology with discrete geometric coefficients. -/
abbrev TorusAdeleH1 :=
  StableOrbit.LocallyConstantH1 Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T)

/-- The geometric cocharacter representation of a torus. -/
abbrev geometricAction := cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) T

section Splitting

variable (E : Type) [Field E] [NumberField E] [Algebra F E]
    [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- Evaluate an `E`-cocharacter at an idele of `E` and pass to the geometric quotient. -/
def adelicEvaluation (x : cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (b : Ideles E) : TorusAdeleQuotient F T :=
  let u := Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b
  let p := WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F) u
  QuotientGroup.mk' (geometricDiagonal F T.toGrp).range
    (Lie.affineMap T.toGrp (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F))) p)

/-- The degree minus one Tate cocycle in the positive fundamental-class convention. -/
def adelicTateCochain [Fintype Gal(E/F)]
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (b : Gal(E/F) × Gal(E/F) → Ideles E) (g : Gal(E/F)) : TorusAdeleQuotient F T :=
  ∏ t : Gal(E/F), adelicEvaluation F T E
    (cocharacterLattice.galoisRepresentation F E T (g * t) x) (b (g, t))

end Splitting

/-- Pairing computed over a finite Galois splitting field. The idele classes of `b`
represent the global fundamental class, and the inflated cochain represents `y`. -/
def HasAdelicTorusValue (y : TorusAdeleH1 F T) (κ : fixedDual (geometricAction F T))
    (v : ℂˣ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (_ : Algebra E (AlgebraicClosure F)) (_ : IsScalarTower F E (AlgebraicClosure F))
    (_ : IsGalois F E) (_ : Fintype Gal(E/F)),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp ∧
    ∃ (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
      (a : RelativeIdeleCocycle F E) (b : Gal(E/F) × Gal(E/F) → Ideles E),
      (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E T g x) = 0 ∧
      a.cohomologyClass = arithmeticClasses F E ∧ (∀ p, QuotientGroup.mk (b p) = a p) ∧
      (∃ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T))
        (hz : IsLocallyConstant z.val), lcClass z hz = y ∧
          ∀ σ, z.val σ = adelicTateCochain F T E x b (σ.restrictNormal E)) ∧
      κ.val (Multiplicative.ofAdd (cocharacterLattice.towerExtension F E
        (AlgebraicClosure F) T x)) = v

/-- The normalized isomorphism in Kottwitz (1986), (2.1.1). -/
def GlobalTorusTateNakayamaStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → Finite (TorusAdeleH1 F T) ∧
      ∃! e : TorusAdeleH1 F T ≃* (Components (geometricAction F T) →* ℂˣ),
        ∀ y κ v, e y (component (geometricAction F T) κ) = v ↔ HasAdelicTorusValue F T y κ v

end Langlands.Stabilization.Elliptic
