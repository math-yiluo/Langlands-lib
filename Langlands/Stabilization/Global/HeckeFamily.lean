import Langlands.Stabilization.Global.CompatibleFamily
import Langlands.Stabilization.Global.HeckeSystem

/-! # Global matching families and the comparison of Hecke classes -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data Langlands.Endoscopy.Tempered

namespace Langlands.Stabilization.Global

universe u i v s h m j

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type i}
  {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}

namespace HeckeSystem

variable (B : HeckeSystem X E) (datum : E → EndoscopicDatum L a)
  (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (B.Y e).G)

/-- Use exactly the two orbital maps of the Hecke system at every coordinate. -/
def family : FamilySystem.{u,i,0} X.D L a where
  E := E
  datum := datum
  elliptic := ell
  group e := (B.Y e).G
  H e := (B.Y e).D
  σ := σ
  Regular e := (B.Y e).Regular
  transfer e := (B.M e).orbital
  stable e := (B.Y e).stable

/-- Forget the symmetry and common source, retaining the representatives. -/
def representatives (Y : (B.family datum ell σ).Fam) : B.Tests :=
  fun e => ⟨(Y.val e).val, (Y.val e).property.1⟩

/-- The support here is that of the actual representatives. -/
def support (Y : (B.family datum ell σ).Fam) : Finset E :=
  Y.property.1.toFinset

/-- The comparison over the full family, independent of a level or a choice of source. -/
def FamilyIdentity {Q : Type v} (q : ↥(X.U.CA X.D) → Q)
    (A : X.U.ClassParts X.D) (A' : B.Classes) : Prop :=
  ∀ (f : X.D.space) (Y : (B.family datum ell σ).Fam), (B.family datum ell σ).Matches f Y.val →
    Finsupp.mapDomain q (A f) = ∑ e ∈ B.support datum ell σ Y,
      B.iota e • (B.M e).classTerm q (A' e (B.representatives datum ell σ Y e))

end HeckeSystem

/-- Compatibility and the grouped comparison for the same system, together with
projection to any member whose symmetric orbital image lifts. -/
def HeckeFamilyStatement : Prop :=
  HeckeLevelsStatement → FamilyProjectionStatement.{u,i,0,s,h,m,j} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type i}
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (B : HeckeSystem X E) (datum : E → EndoscopicDatum L a)
    (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (B.Y e).G),
    B.Admissible → B.SymmetricTransfer σ →
    let J := B.family datum ell σ
    J.HasTransfers ∧ J.FiniteImages ∧
    (∀ f : X.D.space, ∃ Y : J.Fam, J.Matches f Y.val) ∧
    (∀ (e : E), J.Lifts e → Function.Surjective (J.member e) ∧
      ∀ {C : ComponentTerms.{s,h}} (T : SpectralSide.{s,h,m,j} C)
        (b : T.Fam ≃ J.Fam) (c : C.H ≃ J.Test e),
        (∀ Y, c (T.member Y) = J.member e (b Y)) → T.Embeds) ∧
    ∀ {Q : Type v} (q : ↥(X.U.CA X.D) → Q) (A : X.U.ClassParts X.D) (A' : B.Classes),
      (∀ e, (B.Y e).Stable (A' e)) → B.ClassIdentity q A A' → B.FamilyIdentity datum ell σ q A A'

end Langlands.Stabilization.Global
