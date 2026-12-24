import Langlands.Stabilization.Descent.ParameterReduction
import Langlands.GroupScheme.AffineWeilBilinearSpecialFibre
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.SimplyConnected.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # The exceptional parameters of MW VII.3.3 and VII.3.5 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Global GroupScheme StableParameters

namespace GeometricCoefficients.Triplet

variable {F E : Type} [Field F] [Field E] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]

/-- The Cartan matrix of the simple roots in the supplied numbering. -/
def HasDiagram (p : SplitPinning H) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ e : ↥p.base.support ≃ Fin n, ∀ a b : ↥p.base.support,
    p.rootDatum.pairing a.val b.val = M (e a) (e b)

/-- Diagram and order in the four foldings at the end of III.6.2. -/
def ParticularDiagram (p : SplitPinning H) (θ : p.Iso p) : Prop :=
  (orderOf θ.indexEquiv = 2 ∧
    ((∃ n : ℕ, 3 ≤ n ∧ HasDiagram p (CartanMatrix.D (n + 1))) ∨
      (∃ n : ℕ, 2 ≤ n ∧ HasDiagram p (CartanMatrix.A (2 * n - 1))) ∨
      HasDiagram p (CartanMatrix.E 6))) ∨
  (orderOf θ.indexEquiv = 3 ∧ HasDiagram p (CartanMatrix.D 4))

/-- The marked point of the restricted twisted space can differ from
the rational origin of the triplet chart. -/
def Particular (X : Triplet F) : Prop :=
  X.a = 1 ∧ ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
    (H : GroupScheme (Spec (CommRingCat.of E))) (_ : IsAffineHom H.X.hom)
    (_ : IsAffine H.X.left) (_ : LocallyOfFiniteType H.X.hom)
    (_ : IsSimplyConnected H) (p : SplitPinning H) (θ : p.Iso p)
    (e : X.group.G ≅ AffineWeil.groupScheme F E H) (a : rationalPoints X.group.G),
    ParticularDiagram p θ ∧
      (X.twist ≪≫ X.group.G.innerIso a) ≪≫ e = e ≪≫ AffineWeil.mapIso F E θ.groupIso

end GeometricCoefficients.Triplet

namespace StableParameters

variable {k : Type} [Field k] (C : Coordinates k)

/-- A central torus parameter fixed by the Galois action. -/
def FixedOrigin (m : C.Mu) : Prop :=
  (∃ e : C.E, m = C.present 1 e) ∧ ∀ σ, C.base σ m = m

/-- Classes admitting a representative with central fixed torus parameter. -/
def centralClasses : Set (Stab C) :=
  {x | ∃ p : Pair C, p.classOf = x ∧ FixedOrigin C p.mu}

/-- Properties of the central points of the particular pinned coordinates. -/
def FullCentre : Prop :=
  Finite C.E ∧ (∀ e w, C.act w (C.present 1 e) = C.present 1 e) ∧
    ∀ e, C.central (C.present 1 e) = ⊤

end StableParameters

namespace GeometricCoefficients

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input.Parameters

variable {A : Input F V} (P : A.Parameters)

/-- The global exceptional locus of VII.3.3. -/
def exceptional : Set P.Param := {x | A.X.Particular ∧ x ∈ centralClasses P.source}

/-- The product of the local exceptional loci of VII.3.5. -/
def exceptionalV : Set P.ProductParam :=
  {y | A.X.Particular ∧ ∀ v, y v ∈ centralClasses (P.target v)}

def CentreCompatibility : Prop :=
  A.X.Particular →
    FullCentre P.source ∧ (∀ v, FullCentre (P.target v)) ∧
    (∀ v, Function.Injective (P.restriction v).torus) ∧
    (∀ v e, ∃ e', (P.restriction v).torus (P.source.present 1 e) =
      (P.target v).present 1 e') ∧
    ∀ x ∈ P.exceptional, ∃ O, x ∈ P.fibre O

end Input.Parameters

namespace System.Parameters

/-- The exceptional part of VI.5.4, supplied by spectral stabilization in X.8.5. -/
def ExceptionalVI54Statement {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) : Prop :=
  ∀ i O, (P.data i).chiV O ∈ (P.data i).exceptionalV →
    S.AE i O = (S.input i).invariant O

/-- Finiteness and rigidity at exceptional parameters, the last reduction
of VII.3.5 and the recovery of VII.1.10(i) in VII.3.6. -/
def ExceptionalParametersStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters), (∀ i, (P.data i).CentreCompatibility) →
    (∀ i O, SumsOn ((P.data i).fibre O) (P.data i).invariant ((S.input i).invariant O)) →
    (∀ i O, SumsOn ((P.data i).fibre O) (P.AE i) (S.AE i O)) →
    (∀ i, (P.data i).exceptional.Finite ∧ (P.data i).exceptionalV.Finite ∧
      ∀ x ∈ (P.data i).exceptional, (P.data i).loc x ∈ (P.data i).exceptionalV ∧
        ∀ y, (P.data i).loc y = (P.data i).loc x → y = x) ∧
    ((∀ i x, x ∉ (P.data i).exceptional → P.AE i x = (P.data i).invariant x) →
      (∀ i O, (P.data i).chiV O ∉ (P.data i).exceptionalV →
        S.AE i O = (S.input i).invariant O) ∧
      (P.ExceptionalVI54Statement → P.VII110iStatement))

end System.Parameters

end GeometricCoefficients

end Langlands.Stabilization.Descent
