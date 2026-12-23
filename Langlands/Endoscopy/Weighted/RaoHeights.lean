import Langlands.Endoscopy.Weighted.RaoChambers
import Langlands.Endoscopy.Weighted.GalleryMass
import Langlands.Endoscopy.Weighted.LeviWeight
import Langlands.Endoscopy.Weighted.UnitSpecialization

/-! # From Iwasawa heights and single walls to height galleries -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t e u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G}
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F] {I : Type} [Fintype I]
  {S : Finset (I → ℤ)} {δ : Torus F I → ℝ≥0}

/-- Height identities for one reference parabolic, with the same Levi and
compact subgroup for every chamber. -/
structure IwasawaHeights (D : ParabolicChart B C) (Φ : Finset E) (a : Submodule ℝ E)
    (P : Finset E) (h : G → Finset E → a) : Prop where
  valid : P ∈ parabolics Φ a
  positive : ∀ g, IsPositiveOrthogonalSet Φ a (-(h g))
  continuous : ∀ U ∈ parabolics Φ a, Continuous (fun g => h g U)
  zero : ∀ n : D.U, h n.val P = 0
  left : ∀ m, ∃ z, ∀ g, ∀ U ∈ parabolics Φ a, h (D.i m * g) U = z + h g U
  right : ∀ g, ∀ k : D.K, ∀ U ∈ parabolics Φ a, h (g * k.val) U = h g U

/-- The rank-one calculation on the earlier radical. The later height
exponential there is already the quotient, since the earlier one is one. -/
def ParabolicMotion.WallRatio (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (χ : Torus F I → F) (d : ℕ) (f : G → ℝ) : Prop :=
  ∃ (g : Torus F I → LeftQuotient A × N.D.P.U → ℝ) (k : ℕ) (s : ℝ),
    (∀ b, Measurable (g b)) ∧ (d : ℝ) = (k : ℝ) * s ∧
    RankOne.PolynomialRatio F (𝓝[positions F S] 1) N.D.l.ν N.D.P.du χ k s g ∧
    ∀ᶠ b in 𝓝[positions F S] 1, ∀ᵐ x ∂N.D.product,
      g b (x.1, (N.D.change (N.p b) (N.hl b) x).2.1) = ‖χ b - (χ b)⁻¹‖ ^ d * f x.2.1.val

/-- An assertion for individual oriented adjacent pairs, independent of
any path. All listed roots entering at this wall have one primitive label. -/
def AdjacentHeights (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (Φ : Finset E) (a : Submodule ℝ E) (P T : Finset E) (h : G → Finset E → a)
    {Ω J : Type} [Fintype Ω] (α : Ω → E) (c : Ω → ℝ) (q : Ω → J) (ψ : J → I → ℤ)
    (μ : a →ₗ[ℝ] ℝ) (s : ℝ) : Prop :=
  ∀ U ∈ parabolics Φ a, ∀ V ∈ parabolics Φ a, ∀ y, IsAdjacentAlong Φ a U V y →
    U \ V ⊆ P \ T → V \ U ⊆ T \ P →
    ∃ (r : J) (d : ℕ) (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ),
      (∀ i, α i ∈ V \ U → q i = r) ∧
      (d : ℝ) = μ (∑ i with α i ∈ V \ U, c i • restrictedRoot a (α i)) ∧
      N.D.P.i = Q.D.P.i ∧ N.D.P.K = Q.D.P.K ∧ (∀ n : N.D.P.U, h n.val U = 0) ∧
      N.D.r.ν = Q.D.r.ν ∧ (∀ b, N.D.P.j (N.p b) = Q.D.P.j (Q.p b)) ∧ N.locallyFinite ∧
      N.WallRatio (fun b => (eval (ψ r) b : F)) d (fun g => Real.exp (-μ (h g V) / s))

/-- The modified weight is unchanged under Levi and compact translations. -/
def IwasawaWeightStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (D : ParabolicChart B C)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (P : Finset E) (h : G → Finset E → a), IwasawaHeights D Φ a P h →
    ∀ (Ω : Type) [Fintype Ω] (α : Ω → E), (∀ i, α i ∈ Φ) → ∀ (t : Ω → ℝ),
    let v := fun g => twistedWeight Φ a (modified a (h g) α t)
    (∀ m g, v (D.i m * g) = v g) ∧ ∀ g (k : D.K), v (g * k.val) = v g

/-- The correction orders at the target determine all products along
one gallery. The final value uses the unnormalized field norm. -/
def IwasawaGalleryStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
    {A : Subgroup M} {H : Subgroup G}
    {F : Type t} [NontriviallyNormedField F] [MeasurableSpace F] {I : Type} [Fintype I]
    {S : Finset (I → ℤ)} {δ : Torus F I → ℝ≥0} (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (E : Type e) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Φ : Finset E) (a : Submodule ℝ E), IsRootSet Φ → IsLeviSpace Φ a →
    ∀ (P T : Finset E) (h : G → Finset E → a), IwasawaHeights Q.D.P Φ a P h →
    T ∈ parabolics Φ a → ∀ (Ω J : Type) [Fintype Ω] (α : Ω → E) (c : Ω → ℝ)
    (q : Ω → J) (ψ : J → I → ℤ) (μ : a →ₗ[ℝ] ℝ) (s : ℝ) (o : J → ℕ), 0 < s →
    (∀ i, α i ∉ P) → (∀ b ∈ positions F S, ∀ r, eval (ψ r) b ≠ 1) →
    (∀ j, (o j : ℝ) = μ (∑ i with q i = j ∧ α i ∈ T, c i • restrictedRoot a (α i))) →
    AdjacentHeights Q Φ a P T h α c q ψ μ s →
    ∃ (Γ : HeightGallery H) (N : Fin Γ.length → ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
      (r : Fin Γ.length → J) (d : Fin Γ.length → ℕ),
      Γ.adapted Q 0 ∧ (∀ i, (N i).D.r.ν = Q.D.r.ν) ∧
      (∀ i b, (N i).D.P.j ((N i).p b) = Q.D.P.j (Q.p b)) ∧
      (∀ i, Γ.step (N i) i (fun b => (eval (ψ (r i)) b : F)) (d i)) ∧
      (∀ j, (∑ i with r i = j, d i) = o j) ∧
      ∀ g, Γ.v (Fin.last Γ.length) g ^ s = Real.exp (-μ (h g T))

def RaoHeightsStatement : Prop :=
  IwasawaWeightStatement.{e,u,v,w,z} ∧ IwasawaGalleryStatement.{t,e,u,v,w,z}

end Langlands.Endoscopy.Weighted.Unramified
