import Langlands.Endoscopy.Cover.AdmissibleSet
import Langlands.Endoscopy.Cover.LGroup
import Langlands.Endoscopy.TransferFactor.ChiEmbedding

/-! # Tits cocycles and the L-group of a signed cover -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped Classical

universe u v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

/-- A character of the cocharacter lattice given by `(-1)` to the label. -/
def labelSign (a : R) : DualPoints (cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :=
  TransferFactor.tensorPoint (latticePairing _) (-1) (D.label a)

/-- The product over the `+,-,+` indices of Definition 3.3.2. -/
def titsValue (p : D.Gauge) (sr : (K ≃ₐ[F] K) × (K ≃ₐ[F] K)) :=
  ∏ a ∈ (Set.finite_univ : (Set.univ : Set R).Finite).toFinset with
    a ∈ p.pos ∧ D.act sr.1⁻¹ a ∉ p.pos ∧ D.act (sr.1 * sr.2)⁻¹ a ∈ p.pos, D.labelSign a

/-- The cochain `s_{p/q}` changing a gauge `p` to a gauge `q`. -/
def gaugeChange (p q : D.Gauge) (s : K ≃ₐ[F] K) : AnalyticDual (torusAction F K T) :=
  (AnalyticDual.character _).symm <|
    ∏ a ∈ (Set.finite_univ : (Set.univ : Set R).Finite).toFinset with
      (a ∈ p.pos ∧ D.act s⁻¹ a ∉ p.pos ∧ a ∈ q.pos ∧ D.act s⁻¹ a ∈ q.pos) ∨
      (a ∈ p.pos ∧ D.act s⁻¹ a ∈ p.pos ∧ a ∉ q.pos ∧ D.act s⁻¹ a ∈ q.pos), D.labelSign a

/-- A simultaneous realization of the displayed products as normalized cocycles. -/
structure TitsSystem where
  cocycle : D.Gauge → TwoCocycle (torusAction F K T)
  eval : ∀ p, TwoCocycle.eval _ (cocycle p) = D.titsValue p

variable {D} (P : D.TitsSystem)

/-- The Galois form in coordinates given by a gauge. -/
abbrev TitsSystem.LGroup (p : D.Gauge) := TorusLGroup (P.cocycle p)

/-- Kaletha's transition on the underlying twisted products. -/
def TitsSystem.transition (p q : D.Gauge) (x : P.LGroup p) : P.LGroup q :=
  ⟨x.left * D.gaugeChange p q x.right, x.right⟩

/-- Order dividing two, the explicit change of gauge, and composition up to
conjugation by the dual torus. -/
def TitsSystem.Coherent : Prop :=
  (∀ p, P.cocycle p ^ 2 = 1) ∧
  (∀ p q, IsLocallyConstant (D.gaugeChange p q) ∧
    ∀ s r, lCocycle (P.cocycle p) (s, r) * D.gaugeChange p q (s * r) =
      D.gaugeChange p q s * (s • D.gaugeChange p q r) * lCocycle (P.cocycle q) (s, r)) ∧
  (∀ p q, ∃ e : P.LGroup p ≃ₜ* P.LGroup q, ∀ x, e x = P.transition p q x) ∧
  (∀ p x, P.transition p p x = x) ∧
  (∀ p q r, ∃ a : AnalyticDual (torusAction F K T), ∀ x,
    P.transition q r (P.transition p q x) =
      NormalizedTwoCocycle.Extension.inl (lCocycle (P.cocycle r)) a * P.transition p r x *
      (NormalizedTwoCocycle.Extension.inl (lCocycle (P.cocycle r)) a)⁻¹)

end CoverDatum

/-- Kaletha, Definitions 3.3.2 and 3.3.3, including the transition identities.
Local constancy of the finite permutation action allows absolute Galois groups. -/
def TitsSystemStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (R : Type v) [Finite R]
    (D : CoverDatum F K T R), IsLocallyConstant D.act →
    Nonempty D.Gauge ∧ Nonempty D.TitsSystem ∧ ∀ P : D.TitsSystem, P.Coherent

end Langlands.Endoscopy.Cover
