import Langlands.Stabilization.Global.SimpleGlobal
import Langlands.Stabilization.Global.SimpleSplit
import Langlands.Stabilization.Global.HeckeIdentityTest
import Langlands.LocalField.CharZeroPadicRealization

/-! # Linear lifting of a simple member of a compatible family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.EvenOrthogonal (Cuts)
open Langlands.Endoscopy.SplitBC (Family)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
  Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe u i w b z m j

namespace SimpleClassical

/-- The four alternatives for the rational upper group, using the field
of the given nonarchimedean local family. -/
def AtCompletion {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] (Z : LocalFamily.{0,b} k) (e : Z.Ell) : Prop :=
  let F := CharZeroLocalField.padicField k
  (∃ (c : Family) (n : ℕ) (i : rationalPoints (Z.upper e).H ≃* SplitBC.points c n F.Carrier),
    Charts Z e i (SplitStep F c n)) ∨
  (∃ (m : ℕ) (δ : F.Carrierˣ)
    (i : rationalPoints (Z.upper e).H ≃* EvenOrthogonal.MatrixModel.points m δ),
    Charts Z e i (EvenStep F m δ) ∧ Reflection F Z e m δ i) ∨
  (∃ (E : PadicField.{0} (CharZeroLocalField.residueChar k))
    (_ : Algebra F.Carrier E.Carrier) (_ : Algebra.IsQuadraticExtension F.Carrier E.Carrier)
    (c : Family) (n : ℕ) (i : rationalPoints (Z.upper e).H ≃* QuasiSplitUnitary.points F E c n),
    ∀ φ : ∀ d : Cuts n, Unitary.Chart F E c d, (∀ d, Unitary.Reads F E c (φ d)) →
      Charts Z e i (UnitaryStep F E c n φ)) ∨
  (∃ (N : ℕ) (i : rationalPoints (Z.upper e).H ≃* GeneralLinear N k),
    Charts Z e i SimpleSplit.Reorders)

end SimpleClassical

namespace FamilySystem

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a} {e : A.E}

/-- Local matching rows with signed chart descriptions at the finite places. -/
def BlockRealization.ClassicalAt (B : A.BlockRealization e (fun _ => .refl _))
    (p : FinitePlace F) : Prop :=
  letI : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
  letI : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
    FiniteCompletion.isNonarchimedeanLocalField p
  letI : CharZero (FiniteCompletion F p) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F p)).injective
  ∃ (Z : LocalFamily.{0,b} (FiniteCompletion F p)) (R : RowLaws.{0})
    (_ : Z.GeometricTransfer.{0,b,z} R) (d : Z.Ell),
    SimpleClassical.AtCompletion Z d ∧ (B.place p).FromLocal Z d

/-- Both the source and the family depend linearly on the prescribed
representative. Outside that member the support is exactly the support
of the transferred stable images. -/
def LinearSection (A : FamilySystem.{w,i,0} D L a) (e : A.E) : Prop :=
  ∃ (f : A.Test e →ₗ[ℂ] D.space) (s : A.Test e →ₗ[ℂ] A.Fam), ∀ g,
    A.Matches (f g) (s g).val ∧ A.member e (s g) = g ∧
    (f g = 0 ↔ A.imageAt e g = 0) ∧
    ∀ d, d ≠ e → (A.member d (s g) = 0 ↔ A.transfer d (f g) = 0)

end FamilySystem

/-- Simple projection with a common linear choice of sources and families. -/
def SimpleSectionsStatement : Prop :=
  SimpleGlobalStatement.{u,i,w,b,z,m,j} → SimpleGlobalLemmas.{i,w,b,z,m,j} →
  HeckeIdentityTestStatement → SimpleClassicalStatement.{0,b} → SimpleSplitStatement.{0,b} →
  SimpleOrbitStatement.{0,0} → SimpleRationalStatement.{0,0,b} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a),
    B.Admissible → B.SymmetricTransfer J.σ → IsConnectedReductive Z.G → Z.D.X = ⊥ →
    ∀ (e : J.simple) (D : J.system.BlockRealization e.val (fun _ => .refl _)),
      D.InfiniteModel → (∀ p, D.ClassicalAt.{i,w,b,z} p) →
      J.system.Lifts e.val ∧ Function.Surjective (J.system.member e.val) ∧
      J.system.LinearSection e.val ∧
      ∀ {C : ComponentTerms.{0,0}} (T : SpectralSide.{0,0,m,j} C)
        (b : T.Fam ≃ J.system.Fam) (c : C.H ≃ J.system.Test e.val),
        (∀ Y, c (T.member Y) = J.system.member e.val (b Y)) → T.Embeds

end Langlands.Stabilization.Global
