import Langlands.Endoscopy.Classification.LocalReferenceMotions
import Langlands.Endoscopy.Classification.LocalAubertConnectedOverlap
import Langlands.Representation.Character.ModularConjugationProof

/-! # Principal preimages up to equality of character traces -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet PrincipalCuts SimultaneousTransfer Hecke.TestFunction
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w i g r o a t d l

namespace TransferCoordinate.TestAction
variable {A : TransferCoordinate.{t,t,d}} {L : LocalGroup.{g}}
    {q : SchwartzBruhat (connected L).X →ₗ[ℂ] A.stable.Q}
    (P : A.TestAction q)

/-- Each connected motion comes from conjugation in the full group
by an element of modular factor one. -/
def InnerMotions (L : LocalGroup.{g})
    {q : SchwartzBruhat (connected L).X →ₗ[ℂ] A.stable.Q} (P : A.TestAction q) : Prop :=
  ∀ σ, ∃ a : L.X, Distribution.renardModular a = 1 ∧
    ∀ x, (P.move σ x).val = a * x.val * a⁻¹

theorem innerMotions_of_involutions
    (h : ∀ σ, ∃ a : L.X, a * a = 1 ∧ ∀ x, (P.move σ x).val = a * x.val * a⁻¹) :
    P.InnerMotions L := by
  intro σ
  obtain ⟨a,ha,m⟩ := h σ
  refine ⟨a,?_,m⟩
  have e : Distribution.renardModular a * Distribution.renardModular a = 1 := by
    rw [← map_mul,ha,map_one]
  exact (mul_self_inj zero_le zero_le).mp (e.trans (one_mul _).symm)

theorem innerMotions_of_fixed (h : ∀ σ x, P.move σ x = x) : P.InnerMotions L :=
  P.innerMotions_of_involutions fun σ => ⟨1,one_mul _,fun x => by simp [h]⟩

private theorem change_zero (h : P.InnerMotions L) (σ : A.topGroup)
    (f : SchwartzBruhat (connected L).X) :
    ∃ a : L.X, Distribution.renardModular a = 1 ∧
      SchwartzBruhat.extendZero L.identity.isOpen (P.change σ f) =
      pullback (Distribution.conjugationHomeomorph a) (SchwartzBruhat.extendZero L.identity.isOpen f) := by
  obtain ⟨a,ha,move⟩ := h σ
  refine ⟨a,ha,?_⟩
  apply Subtype.ext
  funext z
  change SchwartzBruhat.extendZero L.identity.isOpen (P.change σ f) z =
    SchwartzBruhat.extendZero L.identity.isOpen f (a * z * a⁻¹)
  by_cases hz : z ∈ L.identity
  · let y : (connected L).X := ⟨z,hz⟩
    change SchwartzBruhat.extendZero L.identity.isOpen (P.change σ f) y.val =
      SchwartzBruhat.extendZero L.identity.isOpen f (a * y.val * a⁻¹)
    rw [← move y]
    exact (SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen (P.change σ f) y).trans
      (SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen f (P.move σ y)).symm
  · have hn : a * z * a⁻¹ ∉ L.identity := by
      intro hm
      obtain ⟨y,hy⟩ := (P.move σ).surjective ⟨a * z * a⁻¹,hm⟩
      have eq : a * y.val * a⁻¹ = a * z * a⁻¹ := (move y).symm.trans (congrArg Subtype.val hy)
      exact hz ((mul_left_cancel (mul_right_cancel eq)) ▸ y.property)
    exact (SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen (P.change σ f) hz).trans
      (SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen f hn).symm

theorem mean_theta (h : P.InnerMotions L) (π : L.Irr.{g,r})
    (f : SchwartzBruhat (connected L).X) :
    L.theta π (SchwartzBruhat.extendZero L.identity.isOpen (P.mean f)) =
      L.theta π (SchwartzBruhat.extendZero L.identity.isOpen f) := by
  apply P.preserve ((L.theta π).comp (SchwartzBruhat.extendZero L.identity.isOpen)) f
  intro σ
  obtain ⟨a,ha,eq⟩ := P.change_zero h σ f
  refine (congrArg (L.theta π) eq).trans ?_
  change L.theta π (pullback _ _) = L.theta π (SchwartzBruhat.extendZero L.identity.isOpen f)
  unfold LocalGroup.theta
  rw [Character.distribution_conjugation_modular,ha]
  simp

end TransferCoordinate.TestAction

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- A principal preimage is only needed after preserving all the
ordinary character values on a connected test. -/
def Transfers.TraceImages (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K) : Prop :=
  ∀ h : B.S.ConnectedTest (B.P y).group, ∃ z f, (D.L y).matching (D.L y).principal f z ∧
    ∀ π : B.S.Irr (B.P y).group, B.S.theta _ π z.val = B.S.theta _ π h.val

namespace Orbital.Atlas.FactorEntry
variable {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] {Q : Atlas k D}
    {M : Multiset B.C.Block} {p : B.Side x M} {I : Type g}
    {row : I → (B.group p.key).ConjugacyRow} {A : TransferCoordinate.{t,t,d}}
    (E : Q.FactorEntry p row A)
    (P : A.TestAction (E.coord.connectedClass E.chart.group.toHomeomorph))

/-- The row normalization rescales the projected input before lifting it. -/
theorem traceImages (inner : P.InnerMotions (B.group p.key)) :
    Q.table.row.TraceImages p.key := by
  let L := B.group p.key
  intro h
  let f := restrict L h.val
  let z : B.S.ConnectedTest (B.P p.key).group :=
    ⟨SchwartzBruhat.extendZero L.identity.isOpen (P.mean f),
      fun _ hz => SchwartzBruhat.extendZero_apply_of_not_mem _ _ hz⟩
  let c := (B.correction (B.P p.key).group)⁻¹
  let t := E.tests.symm (c • P.mean f)
  have ht : A.stable.classOf t ∈ A.projected := by
    unfold t
    rw [map_smul,map_smul]
    exact A.projected.smul_mem _ (P.mem f)
  obtain ⟨g,hg⟩ := A.backward ht
  refine ⟨z,E.chart.source.symm (Datum.testCast E.coord.source g),?_,?_⟩
  · have m := (E.realizes g t).mpr hg
    have eq : p.atKey rfl (factorTarget p (E.tests t)) = B.scale _ c z := by
      rw [factorTarget,Side.atKey_fromKey,show E.tests t = c • P.mean f from E.tests.apply_symm_apply _]
      apply Subtype.ext
      exact map_smul (SchwartzBruhat.extendZero L.identity.isOpen) c (P.mean f)
    rw [eq] at m
    exact m
  · intro π
    have rest : SchwartzBruhat.extendZero L.identity.isOpen f = h.val := by
      apply Subtype.ext
      funext y
      by_cases hy : y ∈ L.identity
      · exact SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen f ⟨y,hy⟩
      exact (SchwartzBruhat.extendZero_apply_of_not_mem _ f hy).trans (h.property y hy).symm
    exact (P.mean_theta inner π f).trans (congrArg (L.theta π) rest)

end Orbital.Atlas.FactorEntry

namespace AubertFamily
open private cast_value from Langlands.Endoscopy.Classification.LocalAubertConnectedOverlap
variable {n : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)

theorem connected_of_traceImages {y : Key K} (images : D.TraceImages y)
    (pr : U.NormalizedPrincipal D y) (old : D.ECR1 y)
    (hy : y.G.degree ≤ n) (cy : y.G.CoTempered y.ψ)
    (hs : (U.source y hy cy).Star U.J) (hv : (U.source y hy cy).Virtual U.J)
    (h : B.S.ConnectedTest (B.P y).group) :
    B.S.connectedValue (B.P y) (B.packet y) h =
      U.R.beta (B.P y).blocks * (U.source y hy cy).sum U.J 0 h.val := by
  let Y := U.source y hy cy
  obtain ⟨z,f,m,agree⟩ := images h
  have same (Q : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} (B.P y)) :
      B.S.distribution (B.P y) Q 0 z.val = B.S.distribution (B.P y) Q 0 h.val := by
    unfold ECR.Spectrum.distribution
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (agree (Q.label j)))
  obtain ⟨T,principal,norm⟩ := pr hy cy
  refine (same (B.packet y)).symm.trans ?_
  refine Eq.trans ?_ ((Y.data U.J hs hv).connectedValue h)
  refine Eq.trans ?_ (same (Y.packet U.J))
  refine Eq.trans ?_ ((Y.data U.J hs hv).connectedValue z).symm
  exact (old f z m).symm.trans ((norm f).trans (congrArg (_ * ·) (principal f z m)))

theorem side_of_traceImages {M : Multiset B.C.Block} (p : B.Side x M)
    (hy : p.key.G.degree ≤ n ∧ p.key.G.CoTempered p.key.ψ)
    (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ) (hs : U.Star) (hv : U.Virtual)
    (images : D.TraceImages p.key) (pr : U.NormalizedPrincipal D p.key) (old : D.ECR1 p.key) :
    U.SideIdentity p hy := by
  have beta : U.R.beta (B.P p.key).blocks = U.R.beta M := by
    rw [p.eq]
    exact (U.source x h c).beta_factor U.J (hs _ _ _) (hv _ _ _) _
  intro z
  rw [← beta]
  exact cast_value U hy p.eq
    (U.connected_of_traceImages images pr old _ _ (hs _ _ _) (hv _ _ _)) z

end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
