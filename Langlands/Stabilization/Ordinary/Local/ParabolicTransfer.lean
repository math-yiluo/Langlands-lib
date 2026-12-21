import Langlands.Endoscopy.Weighted.OrbitalGerm
import Langlands.Stabilization.Ordinary.TestRestrictions

/-! # Induction at singular supports and the parabolic test restriction -/

noncomputable section
open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Ordinary.TestRestrictions

set_option autoImplicit false

universe u v w l z r

namespace Langlands.Stabilization.Ordinary.Local

/-- On regular indices near the target support, the auxiliary constant term
`U` of transfer matches the ordinary constant term `C`. -/
def MatchesNear {H : Type w} [AddCommGroup H] [Module ℂ H] {A B : Tests.{u,v}}
    (m : Matching A B) (G : Filter B.Index) (C : H →ₗ[ℂ] A.Q) (U : H →ₗ[ℂ] B.Q) : Prop :=
  ∀ f, ∀ᶠ y in G, ∀ hy : y ∈ m.regular,
    B.eval y (U f) = ∑ i ∈ (m.coeff ⟨y, hy⟩).support, m.coeff ⟨y, hy⟩ i * A.eval i (C f)

/-- Passage from regular rows to singular induction, including the specific
transfer of the inducing distribution when Levi transfer is available. -/
def SingularInductionStatement : Prop :=
  ∀ (H : Type w) [AddCommGroup H] [Module ℂ H] (A B : Tests.{u,v})
    (m : Matching A B) (F : Filter A.Index) (G : Filter B.Index)
    (C : H →ₗ[ℂ] A.Q) (U : H →ₗ[ℂ] B.Q), RowsNear m F G → Detects B G m.regular →
    MatchesNear m G C U →
    (geometricAt B G).map U.dualMap ≤ (geometricAt A F).map C.dualMap ∧
    ∀ (T : A.Q →ₗ[ℂ] B.Q), m.IsTransfer T → ∀ δ ∈ geometricAt B G,
      T.dualMap δ ∈ geometricAt A F ∧ U.dualMap δ = C.dualMap (T.dualMap δ)

/-- The selected labels span the distributions induced from the listed
Levis at each central translate. This also applies to the identity constant
term and the full set of labels. -/
def SpansInduced {H : Type w} [AddCommGroup H] [Module ℂ H] {Z : Type z} {R : Type r}
    {L : Type l} (A : L → Tests.{u,v}) (C : ∀ p, H →ₗ[ℂ] (A p).Q)
    (F : ∀ (_ : Z) (p : L), Filter (A p).Index) (orb : Z → R → H →ₗ[ℂ] ℂ) (s : Set R) : Prop :=
  ∀ z, Submodule.span ℂ (orb z '' s) = ⨆ p, (geometricAt (A p) (F z p)).map (C p).dualMap

/-- Arthur III pp. 27–28 and 36. The parabolic restriction is equivalent to
local vanishing of all the proper constant terms. It also kills the
endoscopic evaluations induced from singular auxiliary distributions. -/
def ParabolicVanishingStatement : Prop :=
  ∀ (H : Type w) [AddCommGroup H] [Module ℂ H] (Z : Type z) (R : Type r)
    (L : Type l) (A : L → Tests.{u,v}) (C : ∀ p, H →ₗ[ℂ] (A p).Q)
    (F : ∀ (_ : Z) (p : L), Filter (A p).Index) (orb : Z → R → H →ₗ[ℂ] ℂ) (par : Set R),
    SpansInduced A C F orb par →
    (∀ f, f ∈ localZero orb par ↔ ∀ z p, C p f ∈ vanishing (A p) (F z p)) ∧
    ∀ f ∈ localZero orb par, ∀ (z : Z) (p : L) (B : Tests.{u,v}) (G : Filter B.Index)
      (m : Matching (A p) B) (U : H →ₗ[ℂ] B.Q), RowsNear m (F z p) G →
      Detects B G m.regular → MatchesNear m G (C p) U → ∀ δ ∈ geometricAt B G, δ (U f) = 0

/-- The induction compatibility and its consequence on the restricted tests. -/
def ParabolicTransferStatement : Prop :=
  SingularInductionStatement.{u,v,w} ∧ ParabolicVanishingStatement.{u,v,w,l,z,r}

end Langlands.Stabilization.Ordinary.Local
