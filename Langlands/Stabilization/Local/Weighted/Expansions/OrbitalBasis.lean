import Langlands.Endoscopy.Weighted.OrbitValues
import Mathlib.LinearAlgebra.Basis.Defs

/-! # Orbital coordinates on one semisimple fibre -/

open MulAction Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v s w

/-- Normalized orbital generators for the linear extension in II.3.2. The
coverage condition uses the stabilizer test for equivariant distributions. -/
def OrbitalBasisStatement : Prop :=
  ∀ (A : Tests.{u,v}) (Y : Type s) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (p : A.Index → Y)
    (P : OrbitalSpace A p) (c : Y) (ι : Type w) (x : ι → P.X)
    (L : ∀ i, OrbitMeasure P (x i)),
    (∀ i, P.π (x i) = c) →
    Function.Injective (fun i => orbit P.G (x i)) →
    (∀ y, P.π y = c → Distribution.PositiveStabilizer P.ω y →
      ∃ i, y ∈ orbit P.G (x i)) →
    (∀ i, ∀ g : P.G, g • x i = x i → P.ω g = 1) →
    (∀ i, (L i).Descends) →
    ∃! B : Module.Basis ι ℂ (geometricAt A (classFilter p c)),
      ∀ i, (L i).Represents (B i).val

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.OrbitalBasisStatement
