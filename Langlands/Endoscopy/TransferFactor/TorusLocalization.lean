import Langlands.Endoscopy.TransferFactor.GlobalSplitting
import Langlands.Endoscopy.TransferFactor.AdelicPairingStatement
import Langlands.Endoscopy.TransferFactor.RootProductStatement
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.FiniteCompletionLocalField

/-! # The local and global torus pairings in LS (6.3.1) -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj TensorProduct Classical
open Langlands.GroupScheme Langlands.Galois Langlands.Global
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Infinity

/-- At an infinite place, the Tate representative for a norm-zero
cocharacter evaluates at `-1` on the nonidentity Galois element. -/
def HasInfiniteTorusValue (M : Type) [Field M]
    (T : CommGroupScheme (Spec (CommRingCat.of M)))
    (κ : fixedDual (torusAction M (AlgebraicClosure M) T))
    (y : TorusH1 M (AlgebraicClosure M) T) (d : ℂˣ) : Prop :=
  ∃ (_ : Fintype Gal(AlgebraicClosure M/M))
    (x : cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap M (AlgebraicClosure M))).obj T)),
    (∑ σ : Gal(AlgebraicClosure M/M), torusAction M (AlgebraicClosure M) T σ x) = 0 ∧
    κ.val (ofAdd x) = d ∧
    ∃ (z : Cocycle Gal(AlgebraicClosure M/M) (Lie.AffinePoints T.toGrp (AlgebraicClosure M)))
      (hz : IsLocallyConstant z.val), lcClass z hz = y ∧
      ∀ σ, z.val σ = if σ = 1 then 1 else
        WeilGm.cocharacterValue M (AlgebraicClosure M) T (CommGroupScheme.groupHom x)
          (AlgebraicClosure M) (-1)

end Infinity

variable {F : Type} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- A simultaneous choice of embeddings over the places. -/
abbrev Embeddings (F : Type) [Field F] [NumberField F] :=
  ∀ v : Places F, AlgebraicClosure F →ₐ[F] AlgebraicClosure (Completion F v)

/-- Local cohomology at the specified completion. -/
abbrev PlaceH1 (v : Places F) :=
  TorusH1 (Completion F v) (AlgebraicClosure (Completion F v)) (localTorus T v)

abbrev PlaceDual (v : Places F) :=
  fixedDual (torusAction (Completion F v) (AlgebraicClosure (Completion F v)) (localTorus T v))

/-- Restriction of a fixed dual element along a decomposition group, expressed
on each geometric cocharacter after the base change comparison. -/
def IsDualImage (v : Places F) (emb : K →ₐ[F] AlgebraicClosure (Completion F v))
    (κ : fixedDual (geometricAction F T)) (χ : PlaceDual T v) : Prop :=
  letI : Algebra K (AlgebraicClosure (Completion F v)) := emb.toRingHom.toAlgebra
  letI : IsScalarTower F K (AlgebraicClosure (Completion F v)) :=
    IsScalarTower.of_algebraMap_eq fun x => (emb.commutes x).symm
  let e := StarActionFiniteStage.towerIsoOf (algebraBaseMap F (Completion F v))
    (algebraBaseMap (Completion F v) (AlgebraicClosure (Completion F v))) T
    (algebraBaseMap F (AlgebraicClosure (Completion F v)))
    (Lie.algebraBaseMap_tower (k := F) («K» := Completion F v) (L := AlgebraicClosure (Completion F v)))
  ∀ x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
    χ.val (ofAdd (cocharacterLattice.congr e (cocharacterLattice.towerExtension F K
      (AlgebraicClosure (Completion F v)) T x))) = κ.val (ofAdd x)

local instance finiteVal (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v
local instance finiteLocal (v : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  FiniteCompletion.isNonarchimedeanLocalField v
local instance finiteChar (v : FinitePlace F) : CharZero (FiniteCompletion F v) :=
  charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective

/-- The local Tate–Nakayama value, using the local transfer factor's pairing at
finite places and the archimedean Tate representative at infinity. -/
def HasPlaceValue : ∀ v : Places F, PlaceDual T v → PlaceH1 T v → ℂˣ → Prop
  | .inl w => HasInfiniteTorusValue (InfiniteCompletion F w) (localTorus T (.inl w))
  | .inr w => HasTorusValue (FiniteCompletion F w) (AlgebraicClosure (FiniteCompletion F w))
      (localTorus T (.inr w))

def PairsAt (i : Embeddings F) (κ : fixedDual (geometricAction F T))
    (v : Places F) (x : PlaceH1 T v) (d : ℂˣ) : Prop :=
  ∃ χ : PlaceDual T v, IsDualImage T v (i v) κ χ ∧ HasPlaceValue T v χ x d

/-- Projection to the completion, using the field model of `Completion`. -/
def placeProjection (F : Type) [Field F] [NumberField F] :
    ∀ v : Places F, Adeles F →ₐ[F] Completion F v
  | .inl w => adeleProjection F (.inl w)
  | .inr w => adeleProjection F (.inr w)

/-- Evaluation of geometric adeles at a chosen place of the algebraic closure. -/
def geometricComponent (v : Places F) (emb : K →ₐ[F] AlgebraicClosure (Completion F v)) :
    OverAdeles F T.toGrp →* Lie.AffinePoints (localTorus T v).toGrp
      (AlgebraicClosure (Completion F v)) :=
  (Lie.affineBaseChangeEquiv F (Completion F v) T.toGrp
    (AlgebraicClosure (Completion F v))).symm.toMonoidHom.comp
    (Lie.affineMap T.toGrp (Algebra.TensorProduct.lift emb
      ((IsScalarTower.toAlgHom F (Completion F v) (AlgebraicClosure (Completion F v))).comp
        (placeProjection F v)) (fun _ _ => Commute.all _ _)))

/-- A class in `H¹(F,T(Ā)/T(F̄))` and a family of local classes come from the
same cocycle in geometric adelic points. -/
def IsAssembled (i : Embeddings F) (y : TorusAdeleH1 F T)
    (x : ∀ v, PlaceH1 T v) : Prop :=
  ∃ z : Γ → OverAdeles F T.toGrp, IsLocallyConstant z ∧
    (∀ σ τ, z (σ * τ) = z σ * TensorGaloisPoint.conjugate F K (Adeles F) T.toGrp σ (z τ)) ∧
    (∃ (w : Cocycle Γ (TorusAdeleQuotient F T)) (hw : IsLocallyConstant w.val),
      lcClass w hw = y ∧ ∀ σ, w.val σ = QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (z σ)) ∧
    ∀ v : Places F,
      ∃ (w : Cocycle Gal(AlgebraicClosure (Completion F v)/Completion F v)
          (Lie.AffinePoints (localTorus T v).toGrp (AlgebraicClosure (Completion F v))))
        (hw : IsLocallyConstant w.val), lcClass w hw = x v ∧
        ∀ σ, w.val σ = geometricComponent T v (i v) (z (decompositionMonoidHom (Completion F v) (i v) σ))

/-- Local-to-global compatibility of Tate–Nakayama duality for tori. -/
def TorusLocalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus T.toGrp → ∀ (i : Embeddings F) (y : TorusAdeleH1 F T) (x : ∀ v, PlaceH1 T v),
      IsAssembled T i y x → ∀ (κ : fixedDual (geometricAction F T)) (d : Places F → ℂˣ),
      (∀ v, PairsAt T i κ v (x v) (d v)) →
      d.HasFiniteMulSupport ∧ HasAdelicTorusValue F T y κ (∏ᶠ v, d v)

end Langlands.Endoscopy.TransferFactor.Global
