import Langlands.Endoscopy.Classification.ProperPrincipal

/-! # Ordered transfer from a joint span of residual matches -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet Packet.BlockProjection HarmonicAnalysis ECR.Parabolic OrderedCuts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I} {t : A (B.P y).I}

/-- Only the lower test must have a transfer on a generator. The upper factor
product can be compared by principal transfer or directly. -/
def orderedSpan (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {x y : Key K} (s : A (B.P x).I) (t : A (B.P y).I) :
    Submodule ℂ (SchwartzBruhat (B.group y).X × ProductTest D x s) :=
  Submodule.span ℂ {z | B.S.Support (B.P y) t z.1 ∧ ∃ h : (D.E x s).Tests,
    z.2 = pair h ∧ ∃ k, (D.E y t).Matches z.1 k ∧ (D.E x s).value h = (D.E y t).value k}

namespace orderedSpan
open private KernelRows.ordered KernelRows.ordered_pair from Langlands.Endoscopy.Classification.ResidualKernel

theorem single {f : B.S.Test (B.P y).group} (hf : B.S.Support (B.P y) t f)
    {h : (D.E x s).Tests} {k : (D.E y t).Tests} (hm : (D.E y t).Matches f k)
    (he : (D.E x s).value h = (D.E y t).value k) : (f,pair h) ∈ D.orderedSpan s t :=
  Submodule.subset_span ⟨hf,h,rfl,k,hm,he⟩

theorem linked {f : B.S.Test (B.P y).group} (hf : B.S.Support (B.P y) t f)
    {h : (D.E x s).Tests} {k : (D.E y t).Tests} (hm : (D.E y t).Matches f k)
    {b : Multiset B.C.Block} {T : GeneralLinearData.{u,v,w,l} B.C b}
    {F : Factors.{u,v,w,i,g,max g (r+1),o,a,g,l} T (D.E y t) (D.E x s)}
    (hl : F.Linked h k) : (f,pair h) ∈ D.orderedSpan s t :=
  single hf hm (F.value_eq hl)

private theorem comparison (hy : ECR.ECR2Statement (B.packet y) (D.E y t))
    {z : SchwartzBruhat (B.group y).X × ProductTest D x s} (hz : z ∈ D.orderedSpan s t) :
    KernelRows.ordered D x s z.2 = B.occurrenceForm y t z.1 := by
  let L : (SchwartzBruhat (B.group y).X × ProductTest D x s) →ₗ[ℂ] ℂ :=
    (KernelRows.ordered D x s).comp (LinearMap.snd ℂ _ _) -
      (B.occurrenceForm y t).comp (LinearMap.fst ℂ _ _)
  have le : D.orderedSpan s t ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro z ⟨hf,h,he,k,hm,hv⟩
    change KernelRows.ordered D x s z.2 - B.occurrenceForm y t z.1 = 0
    rw [he,KernelRows.ordered_pair,hv,B.occurrenceForm_apply,hy _ hf _ hm,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (le hz))

theorem value (hy : ECR.ECR2Statement (B.packet y) (D.E y t))
    {f : B.S.Test (B.P y).group} {h : (D.E x s).Tests} (hz : (f,pair h) ∈ D.orderedSpan s t) :
    (D.E x s).value h = B.S.distribution (B.P y) (B.packet y) t f := by
  rw [← KernelRows.ordered_pair, ← B.occurrenceForm_apply]
  exact comparison hy hz

theorem sum (hy : ECR.ECR2Statement (B.packet y) (D.E y t)) {f : B.S.Test (B.P y).group}
    {n : ℕ} (h : Fin n → (D.E x s).Tests) (hz : (f,∑ j, pair (h j)) ∈ D.orderedSpan s t) :
    ∑ j, (D.E x s).value (h j) = B.S.distribution (B.P y) (B.packet y) t f := by
  have e := comparison hy hz
  simp only [map_sum,KernelRows.ordered_pair,B.occurrenceForm_apply] at e
  exact e

end orderedSpan
end

namespace Operators.ProperModel
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {p : B.Presentation x} (hp : 0 < p.t)
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper hp).gl j))).X]
    [SecondCountableTopology (B.group (p.proper hp).residual).X]
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q)
    (C : (p.proper hp).OriginChart R.linear (R.model p))
    (ord : SimultaneousTransfer.ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
include M C ord

/-- Keep the original ordered embedding, even when only its class agrees with
that of a padded representative. The lower representative is specified too. -/
theorem ordered {s : A (B.P x).I} {t : A (B.P p.residual).I}
    (e : (B.P x).family.centralRelations.mkQ s = (B.P x).family.centralRelations.mkQ (pad p.keep t))
    (hy : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual t))
    (hs : ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
      (C.fullResidual f,pair h) ∈ D.orderedSpan s t) : ECR.ECR2Statement Q (D.E x s) := by
  intro f hf h hm
  refine (orderedSpan.value hy (hs f hf h hm)).trans ?_
  refine (padded.{u,v,w,i,g,r,o,a} hp M C ord t f).symm.trans ?_
  simp only [ECR.Spectrum.distribution,map_add,e]

theorem ordered_linked (t : A (B.P p.residual).I)
    (hy : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual t))
    (link : let small := D.E p.residual t
            let large := D.E x (pad p.keep t)
            ∀ f, B.S.Support (B.P x) (pad p.keep t) f → ∀ h, large.Matches f h →
              ∃ (T : GeneralLinearData.{u,v,w,l} B.C (p.proper hp).glBlocks)
                (F : Factors.{u,v,w,i,g,max (g+1) (r+1),o,a,g,l} T small large) (k : small.Tests),
                small.Matches (C.fullResidual f) k ∧ F.Linked h k) :
    ECR.ECR2Statement Q (D.E x (pad p.keep t)) := by
  apply ordered.{u,v,w,i,g,r,o,a} hp M C ord rfl hy
  intro f hf h hm
  obtain ⟨T,F,k,hk,hl⟩ := link f hf h hm
  exact orderedSpan.linked (C.supported (s := t) hf) hk hl

end Operators.ProperModel
end Langlands.Endoscopy.Classification.PacketTable.Transfers
