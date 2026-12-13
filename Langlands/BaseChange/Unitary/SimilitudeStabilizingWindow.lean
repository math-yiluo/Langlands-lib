import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.NearIdentityConcordance

/-! # A regular elliptic window from a stabilizing bump -/

open AlgebraicGeometry CategoryTheory NumberField Set
open _root_.Algebra
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance high] leftQuotientMeasurableSpace

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "G₁" => PlaceGroupPoints k G (.inr D.v₁)
local notation "H₁" => PlaceGroupPoints k H (.inr D.v₁)

/-- Upper points with a regular elliptic stable norm at the stabilizing place. -/
def similitudeStabilizingLocus : Set H₁ :=
  {z | ∃ y : G₁, IsSimilitudeRegularAt iG D.v₁ true y ∧ IsSimilitudeStableNorm j τ l y z}

/-- A single regular elliptic norm and its nonzero matched bump give
a nonempty open window of upper points with regular elliptic norms. -/
theorem exists_stabilizingWindow_of_regularNorm (hBumps : SimilitudeStabilizingBumps D)
    {g : G₁} {u : H₁}
    (hg : IsSimilitudeRegularAt iG D.v₁ true g) (hu : IsSimilitudeStableNorm j τ l g u) :
    ∃ U : Set H₁, IsOpen U ∧ U.Nonempty ∧
      U ⊆ similitudeStabilizingLocus D := by
  obtain ⟨_, _, _, φ, _, hcut, _, hNZ⟩ := hBumps g u hg hu
  let U := {z : H₁ | φ z ≠ 0}
  have ho : IsOpen U := isOpen_compl_singleton.preimage φ.continuous
  have hne : U.Nonempty := by
    by_contra h
    apply hNZ
    unfold SimilitudeLocalOrbitalMeasures.value
    apply twistedOrbitalIntegral_eq_zero_of_forall
    intro x
    by_contra hx
    exact h ⟨_, hx⟩
  exact ⟨U, ho, hne, fun {z} hz => hcut.2 z (subset_tsupport _ hz)⟩

end

end Langlands.BaseChange.Unitary
