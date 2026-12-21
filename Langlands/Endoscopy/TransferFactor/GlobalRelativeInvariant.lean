import Langlands.Endoscopy.TransferFactor.GlobalInvariant
import Langlands.Endoscopy.TransferFactor.InvariantQuotient

/-! # The two-torus adelic invariant and its pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

section Functoriality

variable {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)

/-- Evaluation of a torus morphism on points over an algebra. -/
abbrev torusMap (A : Type) [CommRing A] [Algebra F A] :
    Lie.AffinePoints T.toGrp A →* Lie.AffinePoints U.toGrp A :=
  GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F A)

/-- Map on coefficients modulo geometric diagonal points. -/
def mapAdeleQuotient : TorusAdeleQuotient F T →* TorusAdeleQuotient F U :=
  QuotientGroup.map _ _ (torusMap f B) (by
    rintro _ ⟨x, rfl⟩
    refine ⟨torusMap f K x, ?_⟩
    simp only [geometricDiagonal, Lie.affineMap_apply, torusMap,
      GroupScheme.affinePointsTarget_apply, Category.assoc])

theorem mapAdeleQuotient_smul (σ : Γ) (x : TorusAdeleQuotient F T) :
    mapAdeleQuotient f (σ • x) = σ • mapAdeleQuotient f x := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (geometricDiagonal F T.toGrp).range x
  apply congrArg (QuotientGroup.mk' (geometricDiagonal F U.toGrp).range)
    (a₁ := torusMap f B (TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp σ t))
    (a₂ := TensorGaloisPoint.conjugate F K (Adeles F) U.toGrp σ (torusMap f B t))
  simp only [TensorGaloisPoint.conjugate, Lie.affineMap_apply, torusMap,
    GroupScheme.affinePointsTarget_apply, Category.assoc]

/-- Map induced on continuous degree-one cohomology of the adelic quotients. -/
def mapAdeleH1 : TorusAdeleH1 F T →* TorusAdeleH1 F U :=
  mapContinuousH1Hom (mapAdeleQuotient f) (mapAdeleQuotient_smul f)

/-- Compatibility of two fixed dual elements under restriction along `f`. -/
def PullsBack (κ : fixedDual (geometricAction F U)) (κT : fixedDual (geometricAction F T)) : Prop :=
  ∀ x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
    κ.val (ofAdd (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)) = κT.val (ofAdd x)

end Functoriality

variable {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    (p : LiftedTwist F G G₀) (a b : Maximal F G₀)

/-- A presentation of the quotient torus of LS §3.4. The two geometric maps jointly
surject and their product has kernel the antidiagonal center of the common cover. -/
structure RelativeTorus where
  U : CommGroupScheme (Spec (CommRingCat.of F))
  left : (p.choice a).scTorus ⟶ U
  right : (p.choice b).scTorus ⟶ U
  quotient : IsInvariantQuotient F K (p.choice a).scInclusion (p.choice b).scInclusion left right

namespace RelativeTorus

variable {p a b} (r : RelativeTorus p a b)

/-- Image of the pair of single-torus classes, with the first inverted. -/
def mu (y : TorusAdeleH1 F (p.choice a).scTorus) (y' : TorusAdeleH1 F (p.choice b).scTorus) :
    TorusAdeleH1 F r.U :=
  mapAdeleH1 r.left y⁻¹ * mapAdeleH1 r.right y'

/-- The geometric adelic definition of `μ`, with the reference pair second. -/
def HasMu (γT : Lie.AffinePoints a.T.toGrp F) (δ : AdelicGroupPoints F G)
    (γT' : Lie.AffinePoints b.T.toGrp F) (δ' : AdelicGroupPoints F G)
    (c : TorusAdeleH1 F r.U) : Prop :=
  ∃ y y', HasMuT p a γT δ y ∧ HasMuT p b γT' δ' y' ∧ c = r.mu y y'

/-- The pairing on the relative class. The fixed dual point is an argument, so
one can use the specific simultaneous lift of LS §3.4. -/
def HasValue (γT : Lie.AffinePoints a.T.toGrp F) (δ : AdelicGroupPoints F G)
    (γT' : Lie.AffinePoints b.T.toGrp F) (δ' : AdelicGroupPoints F G)
    (κ : fixedDual (geometricAction F r.U)) (v : ℂˣ) : Prop :=
  ∃ c, r.HasMu γT δ γT' δ' c ∧ HasAdelicTorusValue F r.U c κ v

end RelativeTorus

end Langlands.Endoscopy.TransferFactor.Global
