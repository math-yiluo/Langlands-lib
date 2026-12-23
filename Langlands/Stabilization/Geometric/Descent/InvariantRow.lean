import Langlands.Stabilization.Geometric.Descent.RawInvariantRows
import Langlands.Stabilization.Geometric.Descent.MeasureMatching
import Langlands.Stabilization.Geometric.Descent.RationalDescentSum

/-! # A row of the invariant expansion and its descendant -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u t

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}

/-- A term before central projection, retaining the rational representative
and the choice of measure relative to which the raw coefficient is given. -/
structure InvariantRow (A : DistributionBasis χ S T) where
  rep : RationalOrbit χ S
  measure : OrbitalLift.QuotientMeasure rep.heightPoint
  ratio : ℂˣ
  realizes : rep.HasOrbitalRatio A measure ratio
  raw : ℂ

namespace InvariantRow

variable (y : InvariantRow A) (K : ∀ i, Levels (G.component i).G)

def label : A.Γ := A.orbital y.rep.orbitalClass

def fibre {e₁ : A.Γ} (h : y.label = e₁) : RationalFibre q (A.semisimple e₁) :=
  y.rep.fibre q h

/-- Include both the component and the semisimple lift in the pair. -/
def key : Σ i, Σ s, RationalPair G i s := ⟨y.rep.i, y.rep.s, y.rep.pair⟩

/-- Summand of the central projection (2.6). -/
def mass : ℂ :=
  (Nat.card (y.rep.pair.unitStabilizer S q.kernel (K y.rep.i)) : ℂ)⁻¹ * y.raw * (y.ratio : ℂ)

variable {i : G.Index} {s : (G.component i).points} {p : RationalPair G i s}
    {k : H.Indices S} {d : LocalDescendant q (q.quotientAt S i s) k}
    {J : JordanSlice d χ ζ} (R : J.GermTransport A D .ordinary)
    {B : Type t} (P : D.UnipotentLifts B) (a : B → ℂ) (b : B)

/-- The input from (2.4) at the specified lift and matching of the two ordinary
measures. A scale `z` from the descendant to the ambient integral acts inversely
on its coefficient. -/
structure Descends (p : RationalPair G i s) : Prop where
  fixed : y.key = ⟨i, s, p⟩
  comparison : ∃ z : ℂˣ, R.MatchesMeasure y.measure (P.measure b) z ∧
    y.raw = invariantWeight (G.component i).reductive S (K i) s *
      (Nat.card (p.stabilizer S) : ℂ)⁻¹ * (a b / (z : ℂ))

private theorem label_eq_iff {e₁ e₂ : A.Γ} (h : e₁.1 = e₂.1) :
    e₁ = e₂ ↔ A.invariant e₁ = A.invariant e₂ := by
  rcases e₁ with ⟨w, g⟩
  rcases e₂ with ⟨v, e⟩
  change w = v at h
  subst v
  refine ⟨congrArg _, fun he => ?_⟩
  have hi : (A.A w) g = (A.A w) e := Subtype.ext he
  exact congrArg (Sigma.mk w) ((A.A w).injective hi)

variable (N : NormalizedRows P k)
    (h : ConjugationCompatible (d.testValues U) (D.invariantUnipAt k))
    {e₁ : A.Γ} {x : ↥(D.ΓunipAt k)} (hγ : A.invariant e₁ = R.ordinary x)
    (hB : R.BasisOn (J.ordinaryFamily A e₁.1)) (hw : y.label.1 = e₁.1)
    (hy : y.Descends K R P a b p)

include h hγ hB hw hy in
theorem descent : (y.label = e₁ ↔ (N.lift b).label ∈ d.invariantOrbit D x) ∧
    y.mass K = p.rawMass S q.kernel (K i) (a b) (P.ratio b) := by
  obtain ⟨z, hz, hr⟩ := hy.comparison
  have hB' : R.BasisOn (J.ordinaryFamily A y.label.1) := hw.symm ▸ hB
  obtain ⟨hl, hc⟩ := (R.matchesMeasure_iff y.realizes (P.realizes b)
    (N.label_val b).symm h hB' z).mp hz
  have hu : y.rep.pair.unitStabilizer S q.kernel (K y.rep.i) =
      p.unitStabilizer S q.kernel (K i) :=
    congrArg (fun w : Σ i, Σ s, RationalPair G i s =>
      w.2.2.unitStabilizer S q.kernel (K w.1)) hy.fixed
  constructor
  · rw [label_eq_iff hw, hγ, ← R.ordinary_eq_iff h, ← hl]
    rfl
  · rw [mass, hu, hr, hc, Units.val_mul, RationalPair.rawMass]
    have hz' := z.ne_zero
    field_simp

end InvariantRow
end Langlands.Stabilization.Geometric.Descent
