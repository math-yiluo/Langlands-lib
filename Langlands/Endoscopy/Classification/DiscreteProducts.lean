import Langlands.Endoscopy.Classification.DiscreteSelection
import Langlands.Endoscopy.Classification.SupplementaryPackets

/-! # One comparison for the full family of local Fourier labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open GlobalPacket Packet Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a b c d e j h l t p m n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)

namespace SimpleLifts.Places

abbrev Labels := ∀ v, (T.aux v).table.S.Irr ((T.aux v).table.P (T.aux v).key).group
abbrev Tests := ∀ v, (T.aux v).table.S.Test ((T.aux v).table.P (T.aux v).key).group

def rowTrace (A : T.Labels) (w : T.Tests) : ℂ :=
  ∏ v, (T.aux v).table.S.theta ((T.aux v).table.P (T.aux v).key).group (A v) (w v)

end SimpleLifts.Places

namespace Transfers.DiscreteSamples
variable {X : B.Transfers.{u,v,w,i,g,r,o,a}}
    (C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

/-- A single spectral identity before choosing any supplementary member.
The global component is represented by a vector of block signs. -/
structure OrdinaryProducts (T : D.Places) where
  assembly : SimpleLifts.Assembly T
  factors : PairFactors D.blocks
  signs : factors.Signs
  free : ∀ v, (T.aux v).packet.MultiplicityFree
  onto : ∀ v, Function.Surjective (T.aux v).packet.pairing
  U : AuxiliaryFamily.{h,l,t,p,i} (B.P x).family.Full
  J : Type j
  [finite : Fintype J]
  A : J → T.Labels
  rows : SpectralRows (B.S.Irr (B.P x).group) U.Tuple J
  flip : x.G.kind = .evenO → (∀ k : D.blocks.Index, Even k.val.degree) →
    ∀ π : T.Members, ∃ (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection),
      ((T.aux v).table.group (T.aux v).key).identity.toSubgroup.index = 2 ∧
        Nonempty (((T.supplement free π).retain A rows).Reflected F ((T.aux v).packet.label (π v)))
  lift : D.blocks.family.Full → Packet.A D.blocks.Index
  section_eq : ∀ y, D.blocks.family.centralRelations.mkQ (lift y) = y
  gl : D.blocks.family.Full → B.S.Test (B.P x).group → ℂ
  evaluates : ∀ y f, C.Evaluates (assembly.matchAt.localization.full y) f (gl y f)
  global : letI := Fintype.ofFinite D.blocks.family.Full
           let z := D.blocks.family.centralRelations.mkQ (Late.arthurVector D.blocks)
           ∀ f t (w : T.Tests),
             (Late.orbitCount D.blocks x.G.kind : ℂ) * ∑ y, signs.epsilon (z + y) *
               (gl y f * U.value (assembly.matchAt.localization.full (z + y)) t) *
                 (∏ v, (T.aux v).packetFactor (lift y) (w v)) =
             (Fintype.card D.blocks.family.Full : ℂ) * ∑ k, (rows.weight k : ℂ) *
               B.S.theta (B.P x).group (rows.localLabel k) f * U.trace (rows.aux k) t * T.rowTrace (A k) w

attribute [instance] OrdinaryProducts.finite

namespace OrdinaryProducts
variable {T C} (P : C.OrdinaryProducts T)

/-- Select a tuple for each prescribed character, keeping the spectral
sum, all test spaces, and the localization fixed. -/
def comparison (χ : AddChar (B.P x).family.Full ℂ) : C.ProductComparison χ := by
  let L := P.assembly.matchAt.discreteLocalization P.signs χ
  let h := T.prescribe P.free P.onto L.supplement
  let π := Classical.choose h
  have hc : (T.supplement P.free π).character = L.supplement := Classical.choose_spec h
  refine {
    E := D.E, aut := D.c, involutive := D.involutive, classicalGroup := D.classical,
    unitary := D.unitary, s := D.blocks, deg := P.assembly.degree, comp := D.comp,
    matched := P.assembly.matchAt, factors := P.factors, signs := P.signs,
    U := P.U, S := T.supplement P.free π, prescribed := fun y => ?_,
    J := P.J, A := P.A, rows := P.rows, flip := fun hk ha => ?_, gl := P.gl,
    evaluates := P.evaluates, global := ?_ }
  · exact (congrArg (fun η : AddChar D.blocks.family.Full ℂ => η y) hc).trans (L.prescribe y)
  · obtain ⟨v,F,hi,hF⟩ := P.flip hk ha π
    exact ⟨_,F,_,hi,hF⟩
  · dsimp only
    intro f t w
    refine Eq.trans ?_ (P.global f t w)
    refine congrArg (HMul.hMul (Late.orbitCount D.blocks x.G.kind : ℂ)) ?_
    apply Finset.sum_congr rfl
    intro y _
    have he := T.supplement_value P.free π (P.lift y) w
    rw [P.section_eq] at he
    exact congrArg (HMul.hMul (_ : ℂ)) he

variable (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,m,n} (C.cuts 0)) (hk : X.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → X.ECR1 y)

def isolation : C.provisional.Isolation := C.fromProducts Z hk lower P.comparison

theorem first : ECR.ECR1Statement (P.isolation Z hk lower).packet (X.L x) :=
  C.first_fromProducts Z hk lower P.comparison

end OrdinaryProducts
end Transfers.DiscreteSamples
end Langlands.Endoscopy.Classification.PacketTable
