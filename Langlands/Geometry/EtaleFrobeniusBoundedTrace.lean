import Langlands.Geometry.EtaleGaloisTraceCounit
import Langlands.Geometry.ProEtaleGaloisTrace
import Langlands.Geometry.LambdaAdicRealization
import WeilConjectures.TraceFormula.OrdinaryKunnethGlobal
import WeilConjectures.TraceFormula.ExceptionalKunnethFunctoriality
import WeilConjectures.TraceFormula.HomologyWeilLowerStar

/-! # The bounded constructible Galois trace after pullback -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]
  {X Y : Over (Spec (.of Ω))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "U[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerStar ℓ f
local notation "B[" f "]" => boundedConstructibleUpperStarLowerStarAdjunction ℓ f
local notation "D[" w "]" => boundedConstructibleUpperStarCompOfEq ℓ w

private theorem compOfEq_hom_hom {r : Y ⟶ Y} {f g : Y ⟶ X} (h : r ≫ f = g)
    (M : Realized ℓ X.left) :
    ((D[h]).hom.app M).hom =
      (leftDerivedUpperStarCompOfEq Λ (p := r.left) (q := f.left)
        (congrArg Over.Hom.left h)).hom.app M.obj := by
  subst g
  simp [boundedConstructibleUpperStarCompOfEq, leftDerivedUpperStarCompOfEq]

private theorem compOfEq_inv_hom {r : Y ⟶ Y} {f g : Y ⟶ X} (h : r ≫ f = g)
    (M : Realized ℓ X.left) :
    ((D[h]).inv.app M).hom =
      (leftDerivedUpperStarCompOfEq Λ (p := r.left) (q := f.left)
        (congrArg Over.Hom.left h)).inv.app M.obj := by
  subst g
  simp [boundedConstructibleUpperStarCompOfEq, leftDerivedUpperStarCompOfEq]

/-- The pullback of the bounded constructible Galois trace is the sum of counits
transported by deck transformations. -/
def BoundedGaloisTracePullbackStatement {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] {X Y : Over (Spec (.of Ω))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : Y ⟶ X) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y ⟶ Y))
    [∀ a, IsIso (ρ a).left] (hρ : ∀ a, ρ a ≫ f = f)
    (hmul : ∀ a b, (ρ a).left ≫ (ρ b).left = (ρ (a * b)).left)
    (hgal : IsGaloisAction f.left (fun a => (ρ a).left)) (M : Realized ℓ X.left) : Prop :=
  (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).map
    ((boundedConstructibleGaloisTrace ℓ f (ρ := fun a => (ρ a).left)
      (fun a => congrArg Over.Hom.left (hρ a)) hmul hgal).app M) =
    ∑ a, (boundedConstructibleUpperStarCompOfEq ℓ (hρ a)).hom.app
        ((boundedConstructibleLowerStar ℓ f).obj
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M)) ≫
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (ρ a)).map
        ((boundedConstructibleUpperStarLowerStarAdjunction ℓ f).counit.app
          ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f).obj M)) ≫
      (boundedConstructibleUpperStarCompOfEq ℓ (hρ a)).inv.app M

set_option maxHeartbeats 400000 in
theorem boundedGaloisTrace_pullback (f : Y ⟶ X) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y ⟶ Y))
    [∀ a, IsIso (ρ a).left] (hρ : ∀ a, ρ a ≫ f = f)
    (hmul : ∀ a b, (ρ a).left ≫ (ρ b).left = (ρ (a * b)).left)
    (hgal : IsGaloisAction f.left (fun a => (ρ a).left)) (M : Realized ℓ X.left) :
    (U[f]).map ((boundedConstructibleGaloisTrace ℓ f (ρ := fun a => (ρ a).left)
      (fun a => congrArg Over.Hom.left (hρ a)) hmul hgal).app M) =
    ∑ a, (D[hρ a]).hom.app ((R[f]).obj ((U[f]).obj M)) ≫
      (U[ρ a]).map ((B[f]).counit.app ((U[f]).obj M)) ≫ (D[hρ a]).inv.app M := by
  have ht := derivedGaloisTrace_pullback Λ f.left (ρ := fun a => (ρ a).left)
    (fun a => congrArg Over.Hom.left (hρ a)) hmul hgal M.obj
  unfold DerivedGaloisTracePullbackStatement at ht
  apply (ObjectProperty.ι _).map_injective
  rw [Functor.map_sum]
  refine Eq.trans ?_ (ht.trans ?_)
  · rfl
  · apply Finset.sum_congr rfl
    intro a _
    symm
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      compOfEq_hom_hom, compOfEq_inv_hom, boundedConstructibleUpperStar_map_hom,
      counit_app_hom_boundedConstructibleUpperStarLowerStarAdjunction]
    rfl

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
