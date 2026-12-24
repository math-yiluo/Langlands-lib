import Langlands.Endoscopy.LieKernel.Analysis

/-! # Compactness on regular Cartan subalgebras -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- Harish-Chandra's compactness lemma at a regular point: near `x` in its Cartan,
the conjugators carrying a point into a fixed compact set lie in one compact set
modulo the torus. -/
def CompactnessLemmaStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ x, Regular G x → ∃ U ∈ 𝓝 x, ∀ K : Set (Space G), IsCompact K →
      ∃ C : Set (rationalPoints G), IsCompact C ∧
        ∀ (v : Cartan G x) (g : rationalPoints G), v.val ∈ U → g • v.val ∈ K →
          ∃ c ∈ C, ∃ t ∈ torus G x, g = c * t

/-- The points of a regular Cartan whose orbit meets a compact set lie in a compact
subset of the Cartan. -/
def CartanPropernessStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ x, Regular G x → ∀ K : Set (Space G), IsCompact K →
      ∃ C : Set (Cartan G x), IsCompact C ∧
        ∀ (v : Cartan G x) (g : rationalPoints G), g • v.val ∈ K → v ∈ C

def CartanCompactnessStatement : Prop :=
  CompactnessLemmaStatement.{u} ∧ CartanPropernessStatement.{u}

end Langlands.Endoscopy.LieKernel
