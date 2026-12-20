import Langlands.Endoscopy.Classification.LocalAubert
import Langlands.Endoscopy.TwistedAubert.TerminalSign
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # The alternating trace on the GL test chart of a packet table -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open BaseChange MeasureTheory HarmonicAnalysis TwistedAubert
universe u v w i g r o a l b d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
    (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
    (D : Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K)
    {G : Type b} [Group G] [TopologicalSpace G]
    (e : G ≃ₜ* (D.gl x).glGroup.X)

/-- The actual irreducible GL action in the coordinates of the complex. -/
abbrev glRep : Representation ℂ G ((D.gl x).glGroup.model (D.gl x).rep) :=
  (((D.gl x).glGroup.model (D.gl x).rep).representation.comp e.toMonoidHom)

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  (C : TraceDiagram.{b,d} G) (k : ℕ)

/-- Pull both the test and the specified GL measure back to the complex. -/
def euler : Twisted D x :=
  letI := e.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  fun f => C.alternating ((D.gl x).glGroup.haar.map e.symm) k
    (Hecke.TestFunction.pullback e.toHomeomorph f)

private theorem extension_trace (ha : IsAdmissible (glRep D x e))
    (f : SchwartzBruhat (D.gl x).glGroup.X) :
    letI := e.symm.isHaarMeasure_map (D.gl x).glGroup.haar
    (D.L x).extendedTheta f =
      twistedDistribution ((D.gl x).glGroup.haar.map e.symm) (glRep D x e) ha
        (D.gl x).extension.toLinearMap (Hecke.TestFunction.pullback e.toHomeomorph f) := by
  have hcomp : (glRep D x e).comp e.symm.toMonoidHom =
      ((D.gl x).glGroup.model (D.gl x).rep).representation := by
    ext g v
    change ((D.gl x).glGroup.model (D.gl x).rep).representation (e (e.symm g)) v = _
    rw [e.apply_symm_apply]
  have h := twistedDistribution_comp_equiv e.symm (D.gl x).glGroup.haar
    (glRep D x e) ha (hcomp.symm ▸ (D.gl x).rep.property)
      (D.gl x).extension.toLinearMap f
  refine Eq.trans ?_ h
  change twistedDistribution (D.gl x).glGroup.haar
    ((D.gl x).glGroup.model (D.gl x).rep).representation (D.gl x).rep.property
    (D.gl x).extension.toLinearMap f = _
  congr 2
  exact hcomp.symm

/-- Agreement on a single nonzero quotient vector suffices for the normalized
character comparison on all tests in the table. -/
theorem normalized_euler (q : (C.ρ k).IntertwiningMap (glRep D x e)) (hq : C.Resolves k q)
    (θ : G → G) (hθ : ∀ g, e (θ g) = (D.gl x).twist (e g))
    (ht : ∀ g v, C.op k (C.ρ k g v) = C.ρ k (θ g) (C.op k v))
    (hβ : C.Detects k q (D.gl x).extension.toLinearMap (U.R.beta (B.P x).blocks)) :
    U.Normalized D x (euler D x e C k) := by
  let := e.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  have hirr : (glRep D x e).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr
      (D.gl x).rep.val.exists_eq.choose_spec.choose
  have ha : IsAdmissible (glRep D x e) :=
    isAdmissible_comp_continuousMulEquiv _ e (D.gl x).rep.property
  have hA : ∀ g y, (D.gl x).extension.toLinearMap (glRep D x e g y) =
      glRep D x e (θ g) ((D.gl x).extension.toLinearMap y) := by
    intro g y
    change (D.gl x).extension (((D.gl x).glGroup.model (D.gl x).rep).representation (e g) y) =
      ((D.gl x).glGroup.model (D.gl x).rep).representation (e (θ g)) ((D.gl x).extension y)
    rw [hθ, (D.gl x).intertwines]
  intro f
  refine (extension_trace D x e ha f).trans ?_
  unfold euler
  rw [C.alternating_signed _ k hirr ha q hq θ _ ht hA _ hβ, ← mul_assoc,
    ← sq, InfinitesimalData.beta, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]

end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
