import Langlands.Stabilization.Descent.NonstandardPlaces
import Langlands.Stabilization.Descent.NonstandardNilpotent
import Langlands.Stabilization.Descent.GeometricCoefficients

/-! # Exponential descent of the untwisted coefficient at the identity -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Descent.Nonstandard

open Global GroupScheme StableCorrespondence GeometricCoefficients
open Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {A : Pinned F} {V : Finset (Place F)}

def ordinaryLevel (X : Space F) (v : FinitePlace F) (K : Level X v) : Prop :=
  letI := (atCompletion X (.inr v)).reductive.isAffineHom
  K.val.origin ∈ K.val.K

/-- An ordinary group as a quasi-split inner entry of the coefficient system,
with the hyperspecial subgroups themselves as the outside cosets. -/
structure Ordinary (A : Pinned F) (V : Finset (Place F)) where
  system : GeometricCoefficients.System.{u} F V
  index : system.Inner
  identify : A.group ≅ (system.input index.val).X.group.G
  untwisted : (system.input index.val).X.twist = Iso.refl _
  dual : (system.input index.val).X.dualTwist = 1
  trivial : (system.input index.val).X.a = 1
  levels : ∀ v h, ordinaryLevel _ v ((system.input index.val).levels v h)
  identity : Points (system.input index.val).X.space V
  one : ∀ v, (identity v).val = 1

namespace Ordinary

variable (U : Ordinary.{u} A V)

abbrev input := U.system.input U.index.val

def identityClass : U.input.Class :=
  fun v => ⟨_, Set.mem_range_self (U.identity v)⟩

def unipotent : Dist U.input.ordinary := U.system.SA U.index U.identityClass

end Ordinary

abbrev Pins (V : Finset (Place F)) := ∀ v : V, LocalPin v.val

variable (P : Pins V)

abbrev LieFamily := ∀ v, (P v).lie
abbrev GroupFamily := ∀ v, rationalPoints (P v).group
abbrev TestFamily := ∀ v, ↥(tests (P v))
abbrev Measures := ∀ v, AmbientHaar (P v)

/-- Joint graph of the matrix exponential series. -/
def ExpGraph (X : LieFamily P) (g : GroupFamily P) : Prop :=
  ∀ v, IsLieExponential (P v).group (X v) (g v)

/-- Pullback equality in a neighborhood of each nilpotent tuple. -/
def ExpGerm (φ : GroupFamily P → ℂ) (f : LieFamily P → ℂ) : Prop :=
  ∀ X : LieFamily P, (∀ v, X v ∈ nilCone (P v)) →
    ∀ᶠ Y in 𝓝 X, ∀ g, ExpGraph P Y g → φ g = f Y

def productTest (f : TestFamily P) (X : LieFamily P) : ℂ :=
  ∏ v, (f v).val (X v)

/-- Functions on the local groups in coordinates where each reference
compact has volume one. -/
structure Chart (U : Ordinary.{u} A V) (P : Pins V) where
  identify : ∀ v, (P v).group ≅
    (GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F v.val))).obj A.group
  realize : U.input.ordinary.Test →ₗ[ℂ] (GroupFamily P → ℂ)
  faithful : Function.Injective realize
  reference : ∀ v, Set (rationalPoints (P v).group)
  compact : ∀ v, IsCompact (reference v)
  interior : ∀ v, (interior (reference v)).Nonempty
  graph : ∀ X : LieFamily P, (∀ v, X v ∈ nilCone (P v)) →
    ∀ᶠ Y in 𝓝 X, ∃! g, ExpGraph P Y g

namespace Chart

variable {P : Pins V} {U : Ordinary.{u} A V} (C : Chart U P)

/-- Evaluate with the Haar measures used in the local orbital integrals. -/
def value (dg : Measures P) : U.input.ordinary.Test →ₗ[ℂ] ℂ :=
  (∏ v, (((dg v).val (C.reference v)).toReal : ℂ)) •
    U.unipotent.comp U.input.ordinary.classOf

def Extends (f : TestFamily P) (φ : U.input.ordinary.Test) : Prop :=
  ExpGerm P (C.realize φ) (productTest P f)

/-- Local extension of products of tests and support of the global coefficient. -/
structure GermConditions : Prop where
  extend : ∀ f, ∃ φ, C.Extends f φ
  supported : ∀ φ, ExpGerm P (C.realize φ) 0 →
    U.unipotent (U.input.ordinary.classOf φ) = 0

def Represents (dg : Measures P) (H : MultilinearMap ℂ (fun v => ↥(tests (P v))) ℂ) : Prop :=
  ∀ f φ, C.Extends f φ → H f = C.value dg φ

end Chart

/-- The germ rule on product tests determines a unique multilinear functional. -/
def NonstandardExponentialStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A : Pinned F) (V : Finset (Place F))
    (U : Ordinary.{u} A V) (P : Pins V) (C : Chart U P) (dg : Measures P),
    C.GermConditions → ∃! H, C.Represents dg H

end Langlands.Stabilization.Descent.Nonstandard
