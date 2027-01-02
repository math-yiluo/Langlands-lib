import Langlands.Stabilization.Geometric.Descent.MeasuredTransferTests
import Langlands.Stabilization.Geometric.Descent.UnipotentSupportedTransfer

/-! # From stable test comparisons to the unipotent rows at a rational class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

universe s t

namespace Langlands.Stabilization.Geometric.Descent

open Parameter UnipotentSource Transfer GeometricRange

variable {F : Type} [Field F] [NumberField F] {C : Component F} {x : C.points}
    {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved}

namespace Parameter.RationalTerm

open _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable (R : RationalTerm.{s} C x) (z : AdelicallyConjugateClasses (F := F) (G := C.G) x)

/-- The scalar on transferred tests before the unipotent transfer entry. -/
def transferScale : ℂ := by
  let := C.reductive.isAffineHom
  let := R.hI.smooth
  let := R.hI.isAffineHom
  let := R.hI.connectedSpace
  let := R.I.geometricallyConnected_of_connected
  exact R.H.phase R.hi ⟨(MatchedPair.base R.h).cocycle, MatchedPair.cocycle_local C.reductive R.h⟩ z *
    R.theta

theorem factor_eq_scale (u : R.U) : R.factor z u = R.transferScale z * R.delta u := by
  unfold factor transferScale
  exact (mul_assoc _ _ _).symm

end Parameter.RationalTerm

/-- Both proper and principal transfer have unipotent image at a visible label. -/
theorem UnipotentSource.tests_unipotent {A : CoefficientCase.{0,0,0,0} F}
    (h : A ∈ W.cases) (ht : ∀ i, (A.C.proper.aux i).ToralImages) (hm : A.C.proper.Matches)
    (i : Option A.C.proper.reps.Index) (b : Visible h i) (k : A.D.ΔE)
    (hk : (tests h hm i).image b.val = some k) : A.ζ.IsUnipotentPart A.V k.1 := by
  cases i with
  | none =>
    have he : b.val.val = k := Option.some.inj hk
    subst k
    exact b.property.2.1.2
  | some i => exact ((ht i).preservesIdentity _ _ hk).mp b.property.2.1.2

namespace MeasuredOrbit.Line

variable {G Q : GlobalKGroup F} {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    {X : MeasuredOrbit.{0,0,0,0} p} (L : X.Line e)
    {K' : ∀ i, Levels (G.component i).G} {a' : χ.OrbitalClass S}
    {d' : RationalFibre q (A.semisimple (A.orbital a'))} {p' : RationalFibre.BoundedRep K' d'}
    {Y : MeasuredOrbit.{0,0,0,0} p'} (N : Y.Line e)
    {J : Type t} {R : J → RationalTerm.{s} C x}

/-- Reference transfer for a supported stable label. The scale of the
reference line is retained even when its basis is already adapted. -/
structure ReferenceEntry (D : StableLeviLabel.{0,0,0,0} F S) (δ : ℂ) where
  test : TestTransfer Y.D D.B.D
  unipotent : ∀ k, test.image D.δ = some k → (Y.E.character χ).IsUnipotentPart S k.1
  entry : (N.scale : ℂ) * test.entry D.δ N.index.val = δ

variable {h : X.problem ∈ W.cases} {B : Labels R S} (M : DatumMap R B h)
    (hm : X.C.proper.Matches) (z : AdelicallyConjugateClasses (F := F) (G := C.G) x)
    (U : ∀ j u, (R j).coeff u ≠ 0 → N.ReferenceEntry (B.stable j u) ((R j).delta u))

/-- Compare stable evaluations after descending the same ambient test.
The reference entry is needed only on the coefficient support. -/
structure SourceTests : Prop where
  aligned : L.Aligned N
  outside : ∀ i, M.rep i = none → ∀ b : Visible h i, (stable h i b).coeff ≠ 0 →
    ∀ f ∈ T.adm, ∃ g, X.Transfers (tests h hm i) f g ∧
      (UnipotentSource.problem h i).D.endoscopic b.val.val g = 0
  inside : ∀ i j (hj : M.rep i = some j) b (hb : (R j).coeff (M.labels i j hj b) ≠ 0),
    ∀ f ∈ T.adm, ∃ g g', X.Transfers (tests h hm i) f g ∧
      Y.Transfers (U j (M.labels i j hj b) hb).test f g' ∧
      (UnipotentSource.problem h i).D.endoscopic b.val.val g =
        ((Nat.card (M.Fibre j) : ℂ)⁻¹ * (R j).transferScale z) *
          (B.stable j (M.labels i j hj b)).B.D.endoscopic (B.stable j (M.labels i j hj b)).δ.val g'

variable {L N M hm z U} (H : L.SourceTests N M hm z U)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived)
    (hv : A.LocalVariation elliptic) (he : A.admissibleΓ e)
    (hs : A.semisimple e = A.semisimple (A.orbital a))
    (hs' : A.semisimple e = A.semisimple (A.orbital a'))

include H hQ hv he hs hs' in
theorem SourceTests.supported : M.Supported hm z (X.atLabel e) := by
  constructor
  · intro i hi b hb
    exact L.transfer_zero (tests h hm i) hQ hv he hs b.val (tests_unipotent h M.toral hm i b)
      (H.outside i hi b hb)
  · intro i j hj b hb
    let u := M.labels i j hj b
    let V := U j u hb
    have hr : Y.atLabel e (V.test.entry (B.stable j u).δ) = (R j).delta u := by
      rw [N.evaluate hQ]
      exact V.entry
    unfold DatumMap.value
    rw [L.transfer_eq (tests h hm i) hQ hv he hs N V.test hs' H.aligned b.val (B.stable j u).δ
      (tests_unipotent h M.toral hm i b) V.unipotent _ (H.inside i j hj b hb), hr,
      RationalTerm.factor_eq_scale, mul_assoc]

def SourceTests.assignment (H : L.SourceTests N M hm z U) (hc : X.C.EllipticComparison)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived) (hv : A.LocalVariation elliptic)
    (he : A.admissibleΓ e) (hs : A.semisimple e = A.semisimple (A.orbital a))
    (hs' : A.semisimple e = A.semisimple (A.orbital a')) :
    RationalTerm.Assignment R z X.C.unipotentCoeff
      (fun i => X.atLabel e (X.D.transfer (X.C.unipotentLabel i))) :=
  (H.supported hQ hv he hs hs').assignment hc

end MeasuredOrbit.Line
end Langlands.Stabilization.Geometric.Descent
