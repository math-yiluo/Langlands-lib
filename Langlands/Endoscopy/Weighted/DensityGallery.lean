import Langlands.Endoscopy.Weighted.DensityMass
import Langlands.Endoscopy.Weighted.DensityPiece
import Langlands.Endoscopy.Weighted.GalleryLimit

/-! # From adjacent ratios to a piece of a moving orbit -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

universe t m e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

namespace DensityData.Reference
variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}
  {A : DensityData.{t,m} R} {D : ℕ} {Q : A.Coordinates}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E} {L : (Q.chart D).LeviData Φ a}
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {H : Subgroup G} {J : Subgroup M} {δ : Torus F I → ℝ≥0}

/-- The terminal height is measured on the reference marginal. The raw
extremal norm can be compared there without inverting the orbit map. -/
def Along (U : ParabolicMotion B C J H (𝓝[positions F S] 1) δ) (Z : A.Reference U.D.marginal)
    (V : OrbitChart.ExtremalData L) (p : V.Λ → Torus F I → (A.idx → F) → V.κ → F) : Prop :=
  ∀ ω, (∀ b, Measurable (fun x => ‖p ω b x‖)) ∧
    ∃ (g : Torus F I → LeftQuotient J × U.D.P.U → ℝ) (T : HeightGallery H)
      (N : Fin T.length → ParabolicMotion B C J H (𝓝[positions F S] 1) δ)
      (r : Fin T.length → V.B) (d : Fin T.length → ℕ),
      (∀ b, Measurable (g b)) ∧
      (∀ᶠ b in 𝓝[positions F S] 1, Z.Matches (g b) (fun x => ‖p ω b x‖)) ∧
      (∀ i, (N i).D.r.ν = U.D.r.ν) ∧ (∀ i b, (N i).D.P.j ((N i).p b) = U.D.P.j (U.p b)) ∧
      (∀ i, T.step (N i) i (fun b => (eval (V.ψ (r i)) b : F)) (d i)) ∧
      (∀ j, (∑ i with r i = j, d i) = V.order ω j) ∧ T.terminal U id Z.L g

end DensityData.Reference

/-- Triangular equations provide the denominator and the gallery comparison
provides positive mass in the additive Haar chart. -/
def DensityGalleryStatement : Prop :=
  ∀ {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {S : Finset (I → ℤ)}, Dense (positions F S) →
    ∀ {R : RadicalOrbit F S} {A : DensityData.{t,m} R} {D : ℕ} {Q : A.Coordinates}
      {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {Φ : Finset E} {a : Submodule ℝ E}, IsRootSet Φ → IsLeviSpace Φ a →
    ∀ {L : (Q.chart D).LeviData Φ a} (V : OrbitChart.ExtremalData L)
      (p : V.Λ → Torus F I → (A.idx → F) → V.κ → F),
      (∀ ω, TriangularOutput (positions F S) D (fun k b x => p ω b x k)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
      [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
      {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
      [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
      {B : TwistedSpace G X} {C : TwistedSpace M Y} {H : Subgroup G} {J : Subgroup M}
      {δ : Torus F I → ℝ≥0} (U : ParabolicMotion B C J H (𝓝[positions F S] 1) δ)
      (Z : A.Reference U.D.marginal), Z.Along U V p →
      V.Denominators p ∧ V.Mass p ∧ V.Bounds p ∧
      ∀ {P : MovingOrbit F I B H} {σ : Measure (LeftQuotient H)} (W : A.Presentation P σ),
        W.Heights V p → P.Piece.{t,m,e,u,v} S σ

end Langlands.Endoscopy.Weighted.Unramified
