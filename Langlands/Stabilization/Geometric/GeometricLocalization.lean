import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! Local test variation and support for expansions over semisimple parts. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

namespace GlobalCentralTorus.Character

variable (ζ : Z.Character) (V : Finset (Place F))

/-- All classes lying over the given geometric semisimple part. -/
def locus (p : ζ.Part V) : Set (G.Points V) :=
  {x | ∃ s ∈ p.val, ∃ c, Z.HasSemisimpleClass (Z.domain V) c s.val ∧ x ∈ c}

/-- Invariance of the Weyl tuple under passage to the geometric semisimple part. -/
def WeylConstant : Prop :=
  ∀ (p : ζ.Part V) (s : ζ.SS V), s ∈ p.val →
    ∀ x ∈ s.val, ∀ y ∈ ζ.locus V p, G.weylTuple V x = G.weylTuple V y

end GlobalCentralTorus.Character

/-- The domain of the form in (7.5) or (7.6). -/
def GeometricRange.tests (k : GeometricRange) (T : GeometricTests ζ V) : Submodule ℂ T.space :=
  match k with
  | .orbital => ⊤
  | .elliptic => T.adm

/-- Which semisimple parts are tested in a given range. -/
def GeometricRange.allowed (k : GeometricRange) (p : ζ.Part V) : Prop :=
  match k with
  | .orbital => True
  | .elliptic => G.AdmissibleSet V (ζ.locus V p)

namespace GeometricTests

/-- A set bounded by the supports of finitely many tests. -/
def Bounded (T : GeometricTests ζ V) (X : Set (G.Points V)) : Prop :=
  ∃ E : Finset T.space, X ⊆ ⋃ f ∈ E, T.support f

/-- Local finiteness with respect to test supports, before evaluation. -/
def LocallyFinite (T : GeometricTests ζ V) (P : Set (ζ.Part V)) : Prop :=
  ∀ X, T.Bounded X → {p ∈ P | ¬ Disjoint X (ζ.locus V p)}.Finite

end GeometricTests

namespace DistributionBasis

variable (D : DistributionBasis ζ V T)

/-- Finite local interpolation, with control of support independent of the
finite list and preservation of the kernel of stable orbital integrals. -/
def LocalVariation (k : GeometricRange) : Prop :=
  ∀ p : ζ.Part V, k.allowed p → ∀ f : T.space, ∃ X, T.Bounded X ∧
    ∀ s : Finset D.Γ, ∃ g ∈ k.tests T, T.support g ⊆ X ∧
      (f ∈ D.stablyNull → g ∈ D.stablyNull) ∧
      ∀ γ ∈ s, D.invariant γ g = if γ.1 = p then D.invariant γ f else 0

/-- Distribution-valued families indexed by semisimple parts. -/
abbrev Blocks := ∀ p, D.U p

/-- Evaluation by summing the contributions of all semisimple parts. -/
def blockSum (d : D.Blocks) (f : T.space) : ℂ :=
  ∑ᶠ p, (d p).val f

end DistributionBasis

end Langlands.Stabilization.Geometric
