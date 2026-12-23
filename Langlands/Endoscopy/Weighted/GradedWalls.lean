import Langlands.Endoscopy.Weighted.GradedBlock
import Langlands.Endoscopy.Weighted.GradedOrder
import Langlands.Endoscopy.Weighted.WallRepresentative

/-! # From oriented rank-one blocks to adjacent height ratios -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- One rank-one block and one extremal character for each adjacent pair
oriented away from the reference chamber. The normalization uses the pole
order of this vector, independently of any target weight. -/
def GradedWalls {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
    {A : Subgroup M} {H : Subgroup G} {δ : Torus F I → ℝ≥0}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (Φ : Finset E) (a : Submodule ℝ E) (P : Finset E) (h : G → Finset E → a)
    {Ω J : Type} [Fintype Ω] (α : Ω → E) (c : Ω → ℝ) (q : Ω → J) (ψ : J → I → ℤ)
    (s : ℝ) : Prop :=
  ∀ U ∈ parabolics Φ a, ∀ V ∈ parabolics Φ a, ∀ y, IsAdjacentAlong Φ a U V y →
    U \ V ⊆ P →
    ∃ (r : J) (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ),
      (∀ i, α i ∈ V \ U → q i = r) ∧
      N.D.P.i = Q.D.P.i ∧ N.D.P.K = Q.D.P.K ∧ (∀ n : N.D.P.U, h n.val U = 0) ∧
      N.D.r.ν = Q.D.r.ν ∧ (∀ b, N.D.P.j (N.p b) = Q.D.P.j (Q.p b)) ∧ N.locallyFinite ∧
      (∀ (m : M) (u : N.D.P.U), N.D.P.i m * u.val * (N.D.P.i m)⁻¹ ∈ N.D.P.U) ∧
      ∃ (n : ℕ) (D : RankOne.GradedBlock F N.D.P.U n) (κ : Type) (_ : Fintype κ)
        (f : κ → MvPolynomial (Fin n) F) (wt₀ : a →ₗ[ℝ] ℝ),
        wt₀ y < 0 ∧
        (∑ i with α i ∈ V \ U, c i • restrictedRoot a (α i)) =
          ((D.law.poleOrder f : ℝ) / wt₀ y) • y ∧
        (∀ᶠ b in 𝓝[positions F S] 1, D.Action (N.D.P.adU (N.p b)).symm (eval (ψ r) b : F)) ∧
        (∀ x, (D.E x).val.val ∈ Q.D.P.U ∧
          ∀ T ∈ parabolics Φ a, V \ U ⊆ T → h (D.E x).val.val V = h (D.E x).val.val T) ∧
        ∃ (ρ : G →* Module.End F (κ → F)) (v : κ → F) (ξ : M →* Fˣ),
          (∀ w, Continuous fun m => ρ (N.D.P.i m) w) ∧ Continuous ξ ∧
          (∀ m, ρ (N.D.P.i m) v = (ξ m : F) • v) ∧
          v ≠ 0 ∧ (∀ u : N.D.P.U, D.proj u = 1 → ρ u.val v = v) ∧
          (∀ x, (fun j => MvPolynomial.eval x (f j)) = ρ (D.E x).val.val⁻¹ v) ∧
          ∀ u : N.D.P.U, Real.exp (-wt₀ (h u.val V) / s) = ‖ρ u.val⁻¹ v‖

/-- A target weight only needs dominance and field-valued absolute values
on the original radical. Its integral wall exponents are conclusions. -/
def GradedWallsStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
    {A : Subgroup M} {H : Subgroup G} {δ : Torus F I → ℝ≥0}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (Φ : Finset E) (a : Submodule ℝ E) (P : Finset E) (h : G → Finset E → a),
    IwasawaHeights Q.D.P Φ a P h →
    ∀ {Ω J : Type} [Fintype Ω] (α : Ω → E) (c : Ω → ℝ) (q : Ω → J) (ψ : J → I → ℤ)
      (s : ℝ), 0 < s → (∀ b ∈ positions F S, ∀ r, eval (ψ r) b ≠ 1) →
      GradedWalls Q Φ a P h α c q ψ s → ∀ T ∈ parabolics Φ a, ∀ wt : a →ₗ[ℝ] ℝ,
      (∀ β ∈ T, 0 ≤ wt (restrictedRoot a β)) →
      (∀ u : Q.D.P.U, ∃ z : F, Real.exp (-wt (h u.val T) / s) = ‖z‖) →
      AdjacentHeights Q Φ a P T h α c q ψ wt s

end Langlands.Endoscopy.Weighted.Unramified
