import Langlands.Endoscopy.Weighted.GalleryMass
import Langlands.Endoscopy.Weighted.TriangularWalls

/-! # A criterion for the weighted limit in terms of rank one ratios -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight TorusCancellation

universe t m e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

namespace OrbitChart.ExtremalData

variable {I : Type} [Fintype I] {S : Finset (I → ℤ)} {D : ℕ} {R : RadicalOrbit F S}
  {C : OrbitChart.{t,m} R D} {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Φ : Finset E} {a : Submodule ℝ E} {A : C.LeviData Φ a}
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {P : TwistedSpace M Y}
  {J : Subgroup M} {H : Subgroup G} {σ : Torus F I → ℝ≥0}

/-- In each gallery, collect the rank one exponents with the same character
index. The reference coordinates and the ambient orbital measure are shared. -/
def Galleries (V : ExtremalData A) (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F)
    (U : ParabolicMotion B P J H (𝓝[positions F S] 1) σ)
    (f : LeftQuotient J × U.D.P.U → (C.L.ι → F)) : Prop :=
  ∀ ω, (∀ b, Measurable (fun x => ‖w ω b x‖)) ∧
    ∃ (L : HeightGallery H) (Q : Fin L.length → ParabolicMotion B P J H (𝓝[positions F S] 1) σ)
      (r : Fin L.length → V.B) (d : Fin L.length → ℕ),
      (∀ i, (Q i).D.r.ν = U.D.r.ν) ∧ (∀ i b, (Q i).D.P.j ((Q i).p b) = U.D.P.j (U.p b)) ∧
      (∀ i, L.step (Q i) i (fun b => (eval (V.ψ (r i)) b : F)) (d i)) ∧
      (∀ j, (∑ i with r i = j, d i) = V.order ω j) ∧
      L.terminal U f C.L.K (fun b x => ‖w ω b x‖)

end OrbitChart.ExtremalData

/-- A single limit for the signed sum of Levi terms, retaining all original
measures and tests. The hypotheses use rank one formulas in place of bounds
on the corrected extremal vectors. -/
def GalleryLimitStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), SeparatesConstants F S →
    ∀ (R : RadicalOrbit F S) (D : ℕ) (C : OrbitChart.{t,m} R D), 0 < C.L.μ C.L.K →
    ∀ (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (A : C.LeviData Φ a) (V : OrbitChart.ExtremalData A)
    (w : V.Λ → Torus F I → (C.L.ι → F) → V.κ → F), V.Realizes w →
    (∀ ω, TriangularOutput (positions F S) D (fun k b x => w ω b x k)) →
    ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {P : TwistedSpace M Y} {J : Subgroup M} {H : Subgroup G}
    {σ : Torus F I → ℝ≥0} (U : ParabolicMotion B P J H (𝓝[positions F S] 1) σ)
    (f : LeftQuotient J × U.D.P.U → (C.L.ι → F)), MeasurePreserving f U.D.marginal C.L.μ →
    V.Galleries w U f →
      (∀ᶠ b in 𝓝[positions F S] 1, ∀ L, C.IntegrableAt (A.weight L) b) ∧
      let c := limUnder (𝓝[positions F S] 1) A.deformation
      CompactValue.{t,m} S A.deformation c ∧ Tendsto A.deformation (𝓝[positions F S] 1) (𝓝 c)

end Langlands.Endoscopy.Weighted.Unramified
