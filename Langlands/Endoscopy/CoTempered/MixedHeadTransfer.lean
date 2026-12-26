import Langlands.Endoscopy.CoTempered.MixedKernel
import Langlands.Endoscopy.CoTempered.MixedFactorComparison
import Langlands.BaseChange.TwistedLocalGroupTransport

/-! # The two stable factors in the twisted standard trace of AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Whittaker TwistedGL
open MeasureTheory BaseChange HarmonicAnalysis
universe u v w i g r o a
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)

/-- The representation of the diagonal constituent in quotient coordinates. -/
abbrev kernelRep (y z : Key K) (e : (D.gl y).glGroup.X ≃ₜ* (D.gl z).glGroup.X) :
    Representation ℂ (D.gl y).glGroup.X ((D.gl z).glGroup.model (D.gl z).rep) :=
  ((D.gl z).glGroup.model (D.gl z).rep).representation.comp e.toMonoidHom

/-- The two GL constituents, identified on the group of the quotient. The kernel
carries its Whittaker-normalized action and the quotient carries Arthur descent. -/
structure PrincipalSequence (y z : Key K) where
  e : (D.gl y).glGroup.X ≃ₜ* (D.gl z).glGroup.X
  haar : (D.gl y).glGroup.haar.map e = (D.gl z).glGroup.haar
  I : SmoothRep.{0,g,r} ℂ (D.gl y).glGroup.X
  admissible : IsAdmissible I.representation
  j : (kernelRep D y z e).IntertwiningMap
    I.representation
  q : I.representation.IntertwiningMap ((D.gl y).glGroup.model (D.gl y).rep).representation
  inj : Function.Injective j
  surj : Function.Surjective q
  exact_seq : j.toLinearMap.range = q.toLinearMap.ker
  irred : (kernelRep D y z e).IsIrreducible
  N : Subgroup (D.gl y).glGroup.X
  χ : N →* ℂˣ
  nongeneric : ∀ ℓ : functionals N χ ((D.gl y).glGroup.model (D.gl y).rep).representation, ℓ = 0
  Ωd : functionals N χ (kernelRep D y z e)
  Ωi : functionals N χ I.representation
  S : WhittakerTwist (D.gl y).twist _ Ωd
  T : WhittakerTwist (D.gl y).twist _ Ωi
  unique : ∀ ℓ : functionals N χ (kernelRep D y z e), ∃ c : ℂ, ℓ = c • Ωd
  normalized : S.op = (D.gl z).extension
  descent : IsArthurDescent ((D.gl y).glGroup.model (D.gl y).rep).representation T (D.gl y).extension

variable {D} {y z : Key K}

/-- Twisted character on the middle term. -/
def PrincipalSequence.trace (R : PrincipalSequence D y z) :=
  twistedDistribution (D.gl y).glGroup.haar R.I.representation R.admissible R.T.op.toLinearMap

variable (D) (y) (s : A (B.P y).I)

/-- Key of one ordered side, with `true` for the negative side. -/
def keyAt : Bool → Key K
  | false => (D.choice y s).pos.key
  | true => (D.choice y s).neg.key

/-- Connected test at the corresponding principal key. -/
def testAt (h : (D.E y s).Tests) : (n : Bool) → B.S.ConnectedTest (B.P (keyAt D y s n)).group
  | false => (D.choice y s).pos.atKey rfl h.1
  | true => (D.choice y s).neg.atKey rfl h.2

def stable (h : (D.E y s).Tests) (n : Bool) : ℂ :=
  B.S.connectedValue _ (B.packet (keyAt D y s n)) (testAt D y s h n)

variable (z) (c : A (B.P z).I)

/-- Principal matching data on both sides of an endoscopic split. The side `n`
changes by the exact sequence. The other side uses a common principal test. -/
structure ProductTests (n : Bool) (h : (D.E y s).Tests) (k : (D.E z c).Tests) where
  R : PrincipalSequence D (keyAt D y s n) (keyAt D z c n)
  f : SchwartzBruhat (D.gl (keyAt D y s n)).glGroup.X
  quotient : (D.L (keyAt D y s n)).matching (D.L (keyAt D y s n)).principal f (testAt D y s h n)
  kernel : (D.L (keyAt D z c n)).matching (D.L (keyAt D z c n)).principal
    (Hecke.TestFunction.pullback R.e.symm.toHomeomorph f) (testAt D z c k n)
  common : keyAt D z c (!n) = keyAt D y s (!n)
  other : SchwartzBruhat (D.gl (keyAt D y s (!n))).glGroup.X
  first : (D.L (keyAt D y s (!n))).matching (D.L (keyAt D y s (!n))).principal other
    (testAt D y s h (!n))
  second : (D.L (keyAt D y s (!n))).matching (D.L (keyAt D y s (!n))).principal other
    (common ▸ testAt D z c k (!n))
end MixedHead

/-- Split the twisted standard trace times the unchanged stable factor into
its two endoscopic values. The principal character relations are needed only
at the three keys of the split. -/
def MixedHeadTransferStatement : Prop :=
  MixedKernelStatement.{g,r,r} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (y : Key K) (s : A (B.P y).I) (z : Key K) (c : A (B.P z).I) (n : Bool)
    (h : (D.E y s).Tests) (k : (D.E z c).Tests) (P : MixedHead.ProductTests D y z s c n h k),
    D.ECR1 (MixedHead.keyAt D y s n) → D.ECR1 (MixedHead.keyAt D z c n) →
    D.ECR1 (MixedHead.keyAt D y s (!n)) →
    P.R.trace P.f * MixedHead.stable D y s h (!n) = (D.E y s).value h + (D.E z c).value k

end Langlands.Endoscopy.CoTempered
