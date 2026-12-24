import Langlands.Endoscopy.Weighted.OrdinaryPositivity
import Langlands.Endoscopy.Weighted.RaoCover

/-! # Integral orders and orbit weights from parabolic lines -/

noncomputable section
open Classical Filter Topology MeasureTheory CategoryTheory AlgebraicGeometry Module
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight CentralProjection BasisRestriction

universe t e u v w z

attribute [local instance] twistedHeightTopology

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I : Type} [Fintype I] {S : Finset (I → ℤ)} {G : Type u} [Group G] [TopologicalSpace G]
  {MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine MD.X.left]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a : Submodule ℝ E}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F

/-- Dominant parabolic lines recovering all height coordinates. Algebraicity
is needed only for the orbit vectors on the rational group of the radical chart. -/
structure RaoLineData {R : RadicalOrbit F S} (j : rationalPoints R.G →* G)
    (D : IwasawaFamily G MD ↥(parabolics Φ a)) (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a) where
  κ : Type
  J : Type
  [fk : Fintype κ]
  [fj : Fintype J]
  [nk : Nonempty κ]
  s : ℝ
  positive : 0 < s
  normalization : ∀ x : F, LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ ^ s
  weight : ↥(parabolics Φ a) → J → a →ₗ[ℝ] ℝ
  dual : ↥(parabolics Φ a) → J → a
  recover : ∀ T, ∀ x : a, x = ∑ i, weight T i x • dual T i
  dominant : ∀ T i, ∀ β ∈ T.val, 0 ≤ weight T i (restrictedRoot a β)
  rep : ↥(parabolics Φ a) → J → G →* Module.End F (κ → F)
  v : ↥(parabolics Φ a) → J → κ → F
  line : ∀ T i, IwasawaLine D π T (weight T i) (rep T i) (v T i)
  algebraic : ∀ T i, R.AlgebraicVector (fun g => rep T i (j g) (v T i))

attribute [instance] RaoLineData.fk RaoLineData.fj RaoLineData.nk

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G} {δ : Torus F I → ℝ≥0}

/-- A graded block on each oriented wall. Its elements admit Iwasawa
factorizations with the same Levi projection in all chambers on the entering
side. The normalization concerns just one polynomial vector for this wall. -/
def IwasawaBlocks (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (D : IwasawaFamily G MD ↥(parabolics Φ a)) (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a)
    (P : Finset E) {Ω J : Type} [Fintype Ω] (α : Ω → E) (c : Ω → ℝ) (q : Ω → J)
    (ψ : J → I → ℤ) : Prop :=
  ∀ (U V : ↥(parabolics Φ a)) (y : a), IsAdjacentAlong Φ a U.val V.val y →
    U.val \ V.val ⊆ P →
    ∃ (r : J) (N : ParabolicMotion B C A H (𝓝[positions F S] 1) δ),
      (∀ i, α i ∈ V.val \ U.val → q i = r) ∧
      N.D.P.i = Q.D.P.i ∧ N.D.P.K = Q.D.P.K ∧
      (∀ n : N.D.P.U, ∃ p : D.par U, p.val = n.val ∧ D.proj U p = 1) ∧
      N.D.r.ν = Q.D.r.ν ∧ (∀ b, N.D.P.j (N.p b) = Q.D.P.j (Q.p b)) ∧ N.locallyFinite ∧
      (∀ (m : M) (u : N.D.P.U), N.D.P.i m * u.val * (N.D.P.i m)⁻¹ ∈ N.D.P.U) ∧
      ∃ (n : ℕ) (L : RankOne.GradedBlock F N.D.P.U n) (κ : Type) (_ : Fintype κ)
        (f : κ → MvPolynomial (Fin n) F) (wt : a →ₗ[ℝ] ℝ),
        wt y < 0 ∧
        (∑ i with α i ∈ V.val \ U.val, c i • restrictedRoot a (α i)) =
          ((L.law.poleOrder f : ℝ) / wt y) • y ∧
        (∀ᶠ b in 𝓝[positions F S] 1, L.Action (N.D.P.adU (N.p b)).symm (eval (ψ r) b : F)) ∧
        (∀ x, (L.E x).val.val ∈ Q.D.P.U ∧ ∃ m, ∀ T : ↥(parabolics Φ a), V.val \ U.val ⊆ T.val →
          ∃ (p : D.par T) (k : D.K), (L.E x).val.val = p.val * k.val ∧ D.proj T p = m) ∧
        (∀ u : N.D.P.U, L.proj u = 1 → ∃ p : D.par V, p.val = u.val ∧ D.proj V p = 1) ∧
        ∃ (ρ : G →* Module.End F (κ → F)) (v : κ → F),
          IwasawaLine D π V wt ρ v ∧ (∀ w, Continuous fun m => ρ (N.D.P.i m) w) ∧
          ∀ x, (fun l => MvPolynomial.eval x (f l)) = ρ (L.E x).val.val⁻¹ v

/-- The paired exponents are natural numbers. These lines and blocks give
both the heights and the full weight hypotheses of the radical cover. -/
def RaoLinesStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
    {A : Subgroup M} {H : Subgroup G} {δ : Torus F I → ℝ≥0}
    {MD : GroupScheme (Spec (CommRingCat.of F))} [IsAffine MD.X.left]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : Finset E} {a : Submodule ℝ E} (Q : ParabolicMotion B C A H (𝓝[positions F S] 1) δ)
    (P : MovingOrbit F I B H) {R : RadicalOrbit F S} (j : rationalPoints R.G →* G)
    (D : IwasawaFamily G MD ↥(parabolics Φ a)) (π : (rationalCharacters MD →+ ℝ) →ₗ[ℝ] a)
    (φ : M →ₜ* rationalPoints MD) (P₀ : ↥(parabolics Φ a)) (Z : RaoLineData (R := R) j D π),
    IsRootSet Φ → IsLeviSpace Φ a → SeparatingLines D π → Q.D.P.K ≤ D.K.toSubgroup →
    (∀ m, Q.D.P.i m = D.incl (φ m)) →
    (∀ n : Q.D.P.U, ∃ p : D.par P₀, p.val = n.val ∧ D.proj P₀ p = 1) →
    ∀ {Ω J : Type} [Fintype Ω] [Fintype J] (α : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ)
      (q : Ω → J) (ψ : J → I → ℤ) (mult : Ω → ℕ),
      (∀ i, α i ∈ Φ) → (∀ i, α i ∉ P₀.val) →
      (∀ L : leviSpaces Φ a, ∀ s : Index (normal a L.val) (finrank ℝ (normal a L.val))
        (directions a α), Permitted S (χ ∘ enumerate s)) →
      (∀ i, 0 < mult i) → (∀ i, ∀ b : Torus F I, eval (χ i) b = eval (ψ (q i)) b ^ mult i) →
      (∀ b ∈ positions F S, ∀ r, eval (ψ r) b ≠ 1) → IwasawaBlocks Q D π P₀.val α c q ψ →
      (∀ᶠ b in 𝓝[positions F S] 1, ∀ g, P.v b g =
        twistedWeight Φ a (modified a (ordinaryHeight D π g) α (parameters χ c b))) →
      (∀ T i r, ∃ k : ℕ, (k : ℝ) = Z.weight T i
        (∑ l with q l = r ∧ α l ∈ T.val, c l • restrictedRoot a (α l))) ∧
      IwasawaHeights Q.D.P Φ a P₀.val (ordinaryHeight D π) ∧
      RaoWeights Q P (R := R) j Φ a P₀.val (ordinaryHeight D π)

end Langlands.Endoscopy.Weighted.Unramified
