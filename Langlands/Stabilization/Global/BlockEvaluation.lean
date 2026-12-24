import Langlands.Stabilization.Global.BlockLifting
import Langlands.Stabilization.Global.OrbitalProducts

/-! # Evaluating global matching rows through the stable tensor quotient -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G} {A : FamilySystem.{u,i,r} D L a} {e : A.E}
  {τ : HeckeData.Symmetries F G}

namespace FamilySystem
namespace BlockRealization

/-- Local strongly regular points and the common global measure conversion. -/
structure Indices (B : A.BlockRealization e τ) where
  atBlock : A.Regular e → ∀ i, (B.matrix.atPlace i).regular
  weight : A.Regular e → ℂ

namespace Indices
variable {B : A.BlockRealization e τ} (R : B.Indices)

def productRows : A.ProductRows e τ where
  joint := {
    transfer := LinearMap.pi fun j =>
      (LinearMap.proj (R.atBlock j none)).comp B.joint.transfer
    stable := LinearMap.pi fun j =>
      (LinearMap.proj (R.atBlock j none)).comp B.joint.stable }
  place p := {
    transfer := LinearMap.pi fun j =>
      (LinearMap.proj (R.atBlock j (some p))).comp (B.place p).transfer
    stable := LinearMap.pi fun j =>
      (LinearMap.proj (R.atBlock j (some p))).comp (B.place p).stable }
  sourceUnit p j := (B.matrix.atPlace (some p)).row (R.atBlock j (some p)) (B.X.unit (some p))
  stableUnit p j :=
    (B.Y.atPlace (some p)).orbital (R.atBlock j (some p)).val (B.Y.unit (some p))
  weight := R.weight

/-- Stable evaluation at one stage, in coordinates in which the stable unit
integrals at each global row equal one almost everywhere. -/
structure Evaluates (S : Finset (FinitePlace F)) : Prop where
  bound : B.bound ⊆ S
  normalized : ∀ j, {p | R.productRows.stableUnit p j ≠ 1}.Finite
  formula : ∀ j (y : B.Y.At (transferBlocks S)),
    B.rows (B.Y.classOf B.E (B.Y.includeAt ⟨transferBlocks S, B.exceptional S bound⟩ y)) j =
      R.weight j * B.Y.orbitalAt (transferBlocks S)
        (fun i => (R.atBlock j i.val).val) y *
      ∏' p : {p // p ∉ S}, R.productRows.stableUnit p.val j

end Indices
end BlockRealization

/-- The single-place rows use the same local points and measure coordinates
as the tensor model, with its joint infinite block. -/
def ProductData.BlockRows {S : Finset (Place F)} {U : Finset A.E}
    (P : A.ProductData τ S U) : Prop :=
  ∀ d : U, ∃ (B : A.BlockRealization d.val τ) (R : B.Indices),
    B.M.K = P.source.K ∧ B.N.K = (P.target d).K ∧ P.Refines d R.productRows ∧
    R.Evaluates (finitePlacesIn S)

end FamilySystem

/-- The stable formula implies both restricted product formulas and unit
matching, and thus supplies the restricted formulas for localization. -/
def BlockEvaluationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : HeckeData F G}
    {A : FamilySystem.{u,i,r} D L a} {τ : HeckeData.Symmetries F G},
  (∀ {e : A.E} {B : A.BlockRealization e τ} (R : B.Indices) {S : Finset (FinitePlace F)},
    R.Evaluates S → R.productRows.Factors B.M B.N S ∧
    ∀ p ∉ S, R.productRows.sourceUnit p = R.productRows.stableUnit p) ∧
  ∀ {S : Finset (Place F)} {U : Finset A.E} (P : A.ProductData τ S U),
    P.BlockRows → P.RestrictedFormulas

end Langlands.Stabilization.Global
