import Langlands.Endoscopy.ECR.TemperedSystem

/-! # A Jacquet criterion for detection on discrete parameters -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Langlands.LocalFactor CommonClosure
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r o a b c
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}

namespace SignOccurrence
variable (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)

/-- Base and length of every exchanged summand, including the two halves of the
non-good part. The first factor is read from the realized class. -/
def jordanMultiset : Multiset (IrreducibleBasis.{l,0} (weilSubgroup F E) × ℕ) :=
  X.param.blocks.bind fun b =>
    (baseSupport (R.realize b)).map fun ρ => (ρ, C.arthurDim b)

/-- The exponent occurs somewhere in a weight string, possibly in its interior. -/
def HasWeight (ρ : IrreducibleBasis.{l,0} (weilSubgroup F E)) (x : ℝ) : Prop :=
  ∃ n : ℕ, (ρ,n) ∈ X.jordanMultiset ∧ ∃ t : Fin n,
    2 * x = (n : ℝ) - 1 - 2 * (t.val : ℝ)

end SignOccurrence

/-- Normalized Jacquet multiplicities (positive GL ranks only) and induction by a
unitary supercuspidal. Labels of residual irreducibles range over all ranks and
need not be unitary. `central` is the exponent of the absolute value in the
central character, before division by the GL degree. -/
structure CuspidalJacquet (S : Spectrum.{u,v,w,g,r} C) (E : Extension F) where
  Rep : Type a
  GLRep : Type b
  Cusp : Type c
  label : ∀ G, S.Irr G ↪ Rep
  base : Cusp → IrreducibleBasis.{l,0} (weilSubgroup F E)
  degree : Cusp → ℕ+
  twist : Cusp → ℝ → GLRep
  central : GLRep → ℝ
  central_twist : ∀ ρ x, central (twist ρ x) = ((degree ρ).val : ℝ) * x
  jacquet : Rep → (GLRep × Rep →₀ ℕ)
  induce : Cusp → Rep → (Rep →₀ ℕ)

namespace CuspidalJacquet
variable (J : CuspidalJacquet.{u,v,w,l,g,r,a,b,c} S E)
    (X : SignOccurrence.{u,v,w,i,l,g,r,o} R S)

/-- The chosen representation, in the common set of irreducible labels. -/
def source := J.label X.param.group (X.old.label X.index)

/-- The first GL factor of a proper cuspidal support occurs in a normalized
Jacquet module, with the remaining representation still irreducible. -/
def HasFirst : Prop :=
  ∃ ρ x σ, 0 < J.jacquet (J.source X) (J.twist ρ x, σ)

/-- The tempered inequalities of Theorem C.1.3. -/
def Casselman (π : J.Rep) : Prop :=
  ∀ τ σ, 0 < J.jacquet π (τ,σ) → 0 ≤ J.central τ

/-- Select the GL label in the Jacquet sum as in Definition C.2.1. -/
def derivative (ρ : J.Cusp) (x : ℝ) : J.Rep →₀ ℂ :=
  Finsupp.mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero
    ((J.jacquet (J.source X)).curry (J.twist ρ x))

/-- Compare all coefficients after extending the target by zero to all ranks. -/
def Computes {keep : Finset X.param.I} {d : X.param.I → ℕ}
    (A : X.PacketDerivative keep d) (ρ : J.Cusp) (x : ℝ) : Prop :=
  Finsupp.embDomain (J.label A.change.param.group) (A.D (X.old.label X.index)) =
    J.derivative X ρ x

/-- Constituent and parameter comparisons at the selected occurrence. Only the
unitary twist needs reciprocity, coarsening and induction compatibility. -/
structure Comparisons (T : X.DerivativeTests) : Prop where
  tempered : J.Casselman (J.source X)
  lift : ∀ ρ, J.derivative X ρ 0 ≠ 0 → ∃ σ,
    0 < J.jacquet (J.source X) (J.twist ρ 0, σ) ∧ 0 < J.induce ρ σ (J.source X)
  coarsen : ∀ ρ σ, 0 < J.jacquet (J.source X) (J.twist ρ 0, σ) →
    ∀ τ δ, 0 < J.jacquet σ (τ,δ) → ∃ υ, 0 < J.jacquet (J.source X) (υ,δ) ∧
      J.central υ = J.central (J.twist ρ 0) + J.central τ
  induction : ∀ ρ σ, J.Casselman σ → 0 < J.induce ρ σ (J.source X) →
    {(J.base ρ, 1), (s.conjugateDual (J.base ρ), 1)} ≤ X.jordanMultiset
  support : ∀ ρ x, 0 < x → J.derivative X ρ x ≠ 0 → X.HasWeight (J.base ρ) x
  missing : ∀ ρ x (n : ℕ), 0 < x → 2 * x + 1 = (n : ℝ) →
    s.conjugateDual (J.base ρ) = J.base ρ → (J.base ρ, n) ∉ X.jordanMultiset →
    J.derivative X ρ x = 0
  lower : ∀ ρ x j (hj : 2 < X.length j), X.base j = J.base ρ →
    2 * x + 1 = (X.length j : ℝ) → J.Computes X (T.lower j hj) ρ x
  remove : ∀ ρ x j (hj : X.length j = 2), X.base j = J.base ρ →
    2 * x + 1 = (X.length j : ℝ) → J.Computes X (T.remove j hj) ρ x

end CuspidalJacquet

/-- The `detect` field of `TemperedSystem` from proper support and Jacquet
comparisons, without the other fields of that system. -/
def DiscreteDetectionStatement {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p}
    {E : Extension F} {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}
    (J : CuspidalJacquet.{u,v,w,l,g,r,a,b,c} S E)
    (allows : SignOccurrence.{u,v,w,i,l,g,r,o} R S → Prop)
    (rank : ∀ G, S.Irr G → ℕ)
    (tests : ∀ X, allows X → X.Discrete → X.DerivativeTests) : Prop :=
  (∀ X, allows X → X.Discrete → 0 < X.repRank rank → J.HasFirst X) →
  (∀ X hx hd, J.Comparisons X (tests X hx hd)) →
  ∀ X hx hd, 0 < X.repRank rank → (tests X hx hd).Positive

end Langlands.Endoscopy.ECR
