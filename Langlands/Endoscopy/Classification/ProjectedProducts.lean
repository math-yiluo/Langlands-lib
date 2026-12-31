import Langlands.Endoscopy.Classification.ComponentEvaluation
import Langlands.Endoscopy.Classification.SupplementaryReflection

/-! # Recovering a comparison on arbitrary distinguished tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.Global GlobalPacket Packet Parameter.GlobalGL Parameter.LocalKind Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a b c d e j h l t p m n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {τ : E ≃+* E} (s : Blocks τ)

/-- The coefficient converting the full spectral value on the identity
component to the connected average. -/
def componentFactor (k : ECR.Kind) : ℂ :=
  if k = .evenO ∧ ∃ i : s.Index, Odd i.val.degree then 2 else 1

/-- On even orthogonal groups compare on each component separately.
An odd block supplies a translate on the outer component. -/
structure ProjectedComparison (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (gl : s.family.Full → B.S.Test (B.P x).group → ℂ) (wgt : s.family.Full → ℂ)
    (R : B.S.Test (B.P x).group → ℂ) : Prop where
  connected : ∀ f, (x.G.kind = .evenO → B.S.OnComponent 0 f) →
    Late.cosetValue s x.G.kind (fun y => gl y f * wgt y) 0 = componentFactor s x.G.kind * R f
  outer : x.G.kind = .evenO → ∀ f, B.S.OnComponent 1 f →
    if ∃ i : s.Index, Odd i.val.degree then
      ∃ i : s.Index, Odd i.val.degree ∧
        Late.cosetValue s x.G.kind (fun y => gl y f * wgt y) (s.family.gen i) = 2 * R f
    else R f = 0

namespace Transfers.DiscreteSamples
variable {s} {φ : Components (fixedData τ) nonarchimedean x.G.Weil}
    (M : B.PlaceMatch x s φ) {X : B.Transfers.{u,v,w,i,g,r,o,a}}
    (C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)
    (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,m,n} (C.cuts 0)) (hk : X.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → X.ECR1 y)
    (gl : s.family.Full → B.S.Test (B.P x).group → ℂ)
    (ev : ∀ y f, C.Evaluates (M.localization.full y) f (gl y f))
include Z hk lower ev in
theorem full_of_projected [Fintype s.family.Full] (deg : Parameter.GlobalGL.degree s.sum = x.G.degree)
    (wgt : s.family.Full → ℂ) (R : B.S.Test (B.P x).group → ℂ)
    (split : ∀ f, R f = R (B.partTest x 0 f) + R (B.partTest x 1 f))
    (P : ProjectedComparison s B x gl wgt R) (f : B.S.Test (B.P x).group) :
    (Late.orbitCount s x.G.kind : ℂ) * ∑ y, gl y f * wgt y =
      (Fintype.card s.family.Full : ℂ) * R f := by
  apply (Late.completes_iff s x.G deg (fun y => gl y f * wgt y) rfl).mp
  unfold Late.Completes
  by_cases he : x.G.kind = .evenO
  · have hz := coset_part M C Z hk lower gl ev he 0 f wgt
    rw [map_zero, map_zero] at hz
    have ho := P.outer he _ (B.partTest_support x 1 f)
    rw [hz, P.connected _ (fun _ => B.partTest_support x 0 f), split f]
    unfold componentFactor
    by_cases h : ∃ i : s.Index, Odd i.val.degree
    · rw [ite_eq_left h] at ho
      obtain ⟨i,hi,hr⟩ := ho
      have hd : s.family.det (e i) = 1 := by
        simp [GoodFamily.det, dimParity, e, Finset.sum_ite_eq', Blocks.family,
          ZMod.natCast_eq_one_iff_odd.mpr hi]
      have ht := coset_part M C Z hk lower gl ev he (e i) f wgt
      rw [hd] at ht
      have heq : s.family.centralRelations.mkQ (e i) = s.family.gen i := rfl
      rw [heq] at ht
      rw [ite_eq_left (And.intro he h), ite_eq_left (And.intro he h)]
      exact ⟨i,hi,by rw [mul_add, ht.trans hr]⟩
    · rw [ite_eq_right h] at ho
      simp only [h, and_false, ite_false, one_mul, ho, add_zero]
  · have h := P.connected f (fun h => (he h).elim)
    simpa only [componentFactor, he, false_and, ite_false, one_mul] using h

variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x}

/-- A family of ordinary rows and local factors before comparing spectra.
One reflection acts on all rows in the case of global multiplicity two. -/
structure ProductData (T : D.Places) where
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
  reflection : x.G.kind = .evenO → (∀ k : D.blocks.Index, Even k.val.degree) →
    ∃ (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection),
      Nonempty (SimpleLifts.Places.OuterRows A rows v F) ∧ T.EvenFactors v ∧
      (T.aux v).table.EvenAction (T.aux v).key ∧ Function.Injective (T.aux v).packet.pairing
  lift : D.blocks.family.Full → Packet.A D.blocks.Index
  section_eq : ∀ y, D.blocks.family.centralRelations.mkQ (lift y) = y
  gl : D.blocks.family.Full → B.S.Test (B.P x).group → ℂ
  evaluates : ∀ y f, C.Evaluates (assembly.matchAt.localization.full y) f (gl y f)

attribute [instance] ProductData.finite

namespace ProductData
variable {T : D.Places} {C} (P : C.ProductData T)

def coefficient (t : P.U.Tests) (w : T.Tests) (y : D.blocks.family.Full) : ℂ :=
  let z := D.blocks.family.centralRelations.mkQ (Late.arthurVector D.blocks)
  P.signs.epsilon (z + y) * P.U.value (P.assembly.matchAt.localization.full (z + y)) t *
    ∏ v, (T.aux v).packetFactor (P.lift y) (w v)

def spectral (t : P.U.Tests) (w : T.Tests) (f : B.S.Test (B.P x).group) : ℂ :=
  ∑ k, (P.rows.weight k : ℂ) * B.S.theta (B.P x).group (P.rows.localLabel k) f *
    P.U.trace (P.rows.aux k) t * T.rowTrace (P.A k) w

theorem spectral_split (t : P.U.Tests) (w : T.Tests) (f : B.S.Test (B.P x).group) :
    P.spectral t w f = P.spectral t w (B.partTest x 0 f) + P.spectral t w (B.partTest x 1 f) := by
  unfold spectral
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [B.partTest_trace x _ f, mul_add, add_mul, add_mul]

def Projected : Prop :=
  ∀ t w, ProjectedComparison D.blocks B x P.gl (P.coefficient t w) (P.spectral t w)

/-- Recover the identity on arbitrary products, with the same row set for
all supplementary tests. -/
def ordinary (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,m,n} (C.cuts 0)) (hk : X.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → X.ECR1 y) (h : P.Projected) :
    C.OrdinaryProducts T := by
  refine {
    assembly := P.assembly, factors := P.factors, signs := P.signs, free := P.free,
    onto := P.onto, U := P.U, J := P.J, A := P.A, rows := P.rows, flip := ?_,
    lift := P.lift, section_eq := P.section_eq, gl := P.gl, evaluates := P.evaluates, global := ?_ }
  · intro he ha π
    obtain ⟨v,F,⟨Q⟩,hd,hv,hi⟩ := P.reflection he ha
    exact ⟨v,F,SimpleLifts.Places.flip_of_outer P.A P.rows P.assembly P.free he v F Q hd hv hi π⟩
  · let _ := Fintype.ofFinite D.blocks.family.Full
    dsimp only
    intro f t w
    refine Eq.trans ?_ (full_of_projected P.assembly.matchAt C Z hk lower P.gl P.evaluates
      P.assembly.degree _ _ (P.spectral_split t w) (h t w) f)
    refine congrArg (HMul.hMul (Late.orbitCount D.blocks x.G.kind : ℂ)) ?_
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [coefficient]
    ring

end ProductData
end Transfers.DiscreteSamples
end Langlands.Endoscopy.Classification.PacketTable
