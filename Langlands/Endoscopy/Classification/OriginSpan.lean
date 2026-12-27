import Langlands.Endoscopy.Classification.OriginChart
import Langlands.Endoscopy.Classification.OriginTransfer

/-! # Generating the graph of residual descent by matched pairs -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}

private def packetForm (B : PacketTable.{u,v,w,i,g,max g r,o} K) (x : Key K)
    (s : A (B.P x).I) : Distribution (B.group x).X :=
  ((↑(B.C.kind (B.P x).group).index : ℂ)⁻¹) •
    ∑ j, (B.packet x).pairing j ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) •
      (B.group x).theta ((B.packet x).label j)

private theorem packetForm_apply (x : Key K) (s : A (B.P x).I) (f : SchwartzBruhat (B.group x).X) :
    packetForm B x s f = B.S.distribution (B.P x) (B.packet x) s f := by
  simp only [packetForm, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

namespace ProperInduction
variable (p : B.ProperInduction x) (D : B.Transfers.{u,v,w,i,g,max g r,o,a})

abbrev TestPair := SchwartzBruhat (B.group x).X × SchwartzBruhat (B.group p.residual).X

/-- Supported pairs of full tests with linked tensor matches. The GL data
and the endoscopic factor identifications may vary with the pair. -/
def OriginPairs : Set p.TestPair :=
  let z := (B.P p.residual).sArthur
  let small := D.E p.residual z
  let large := D.E x (pad p.keep z)
  {v | B.S.Support (B.P x) (pad p.keep z) v.1 ∧ B.S.Support (B.P p.residual) z v.2 ∧
    ∃ (A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks)
      (F : Factors.{u,v,w,i,g,max (g+1) (r+1),o,a,g,l} A small large)
      (n : ℕ) (h : Fin n → large.Tests) (k : Fin n → small.Tests),
      MatchesSum large v.1 h ∧ MatchesSum small v.2 k ∧ (∀ j, F.Linked (h j) (k j)) ∧
      (n ≠ 1 → TensorRelation (B.packet x) large n ∧ TensorRelation (B.packet p.residual) small n)}

variable {p D}

theorem pure_mem {v : p.TestPair}
    (hf : B.S.Support (B.P x) (pad p.keep (B.P p.residual).sArthur) v.1)
    (hg : B.S.Support (B.P p.residual) (B.P p.residual).sArthur v.2)
    {A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks}
    {F : Factors.{u,v,w,i,g,max (g+1) (r+1),o,a,g,l} A (D.E p.residual (B.P p.residual).sArthur)
      (D.E x (pad p.keep (B.P p.residual).sArthur))}
    {h : (D.E x (pad p.keep (B.P p.residual).sArthur)).Tests}
    {k : (D.E p.residual (B.P p.residual).sArthur).Tests}
    (hm : (D.E x (pad p.keep (B.P p.residual).sArthur)).Matches v.1 h)
    (km : (D.E p.residual (B.P p.residual).sArthur).Matches v.2 k)
    (hl : F.Linked h k) : v ∈ p.OriginPairs.{u,v,w,i,g,r,o,a,l} D := by
  refine ⟨hf,hg,A,F,1,fun _ => h,fun _ => k,?_,?_,fun _ => hl,fun hn => (hn rfl).elim⟩
  · rw [MatchesSum, Fin.sum_univ_one]
    exact hm
  · rw [MatchesSum, Fin.sum_univ_one]
    exact km

/-- Equality extends on the product of the two test spaces. Neither
projection of an individual generator need determine the other. -/
theorem origin_on_span
    (hQ : ECR.ECR2Statement (B.packet x) (D.E x (pad p.keep (B.P p.residual).sArthur)))
    (hP : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual (B.P p.residual).sArthur))
    {v : p.TestPair} (hv : v ∈ Submodule.span ℂ (p.OriginPairs.{u,v,w,i,g,r,o,a,l} D)) :
    B.S.distribution (B.P x) (B.packet x) (B.P x).sArthur v.1 =
      B.S.distribution (B.P p.residual) (B.packet p.residual) (B.P p.residual).sArthur v.2 := by
  let z := (B.P p.residual).sArthur
  let L : p.TestPair →ₗ[ℂ] ℂ := (packetForm B x (pad p.keep z)).comp (LinearMap.fst ℂ _ _) -
    (packetForm B p.residual z).comp (LinearMap.snd ℂ _ _)
  have he (u : p.TestPair) : L u = 0 ↔
      B.S.distribution (B.P x) (B.packet x) (pad p.keep z) u.1 =
      B.S.distribution (B.P p.residual) (B.packet p.residual) z u.2 := by
    change packetForm B x (pad p.keep z) u.1 - packetForm B p.residual z u.2 = 0 ↔ _
    rw [sub_eq_zero, packetForm_apply, packetForm_apply]
  have le : Submodule.span ℂ (p.OriginPairs.{u,v,w,i,g,r,o,a,l} D) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro u ⟨hf,hg,A,F,n,h,k,hm,km,hl,hs⟩
    apply (he u).mpr
    have both : TensorRelation (B.packet x) (D.E x (pad p.keep z)) n ∧
        TensorRelation (B.packet p.residual) (D.E p.residual z) n := by
      by_cases hn : n = 1
      · subst n
        simp only [TensorRelation, ite_true]
        exact ⟨hQ,hP⟩
      exact hs hn
    rw [← both.1.apply hf hm, ← both.2.apply hg km]
    exact Finset.sum_congr rfl fun j _ => F.value_eq (hl j)
  have eq := (he v).mp (le hv)
  simpa only [ECR.Spectrum.distribution, z, map_add, p.shift] using eq

variable {T : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]

namespace OriginChart
variable (C : p.OriginChart T P) (D : B.Transfers.{u,v,w,i,g,max g r,o,a})

/-- The graph is tested only on functions supported on the identity component. -/
def Spanned : Prop := ∀ f : (B.group x).IdentityTest,
  (f.val, (C.residual f).val) ∈ Submodule.span ℂ (p.OriginPairs.{u,v,w,i,g,r,o,a,l} D)

variable {C D}

theorem Spanned.comparison (hs : C.Spanned.{u,v,w,i,g,r,o,a,l} D)
    (hQ : ECR.ECR2Statement (B.packet x) (D.E x (pad p.keep (B.P p.residual).sArthur)))
    (hP : ECR.ECR2Statement (B.packet p.residual) (D.E p.residual (B.P p.residual).sArthur)) :
    C.Comparison := by
  intro f
  have e := origin_on_span (p := p) (D := D) (v := (f.val,(C.residual f).val)) hQ hP (hs f)
  unfold arthurTrace
  exact e

end OriginChart

variable (M : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)

def MatrixChart.origin : p.OriginChart T P where
  dg := M.dg
  haar := M.haar
  coords := M.coords
  components := M.components

theorem MatrixChart.spanned (h : M.LinkedTests D) : M.origin.Spanned.{u,v,w,i,g,r,o,a,l} D := by
  intro f
  have hpad : pad p.keep (B.P p.residual).sArthur ∈ (B.P x).family.plus := by
    rw [GoodFamily.plus, LinearMap.mem_ker, p.alignment.det, ECR.Parameter.det_sArthur]
  have hf : B.S.Support (B.P x) (pad p.keep (B.P p.residual).sArthur) f.val :=
    fun _ => ⟨fun _ => f.property, fun hn => (hn hpad).elim⟩
  obtain ⟨F,ht⟩ := h (B.P p.residual).sArthur
  obtain ⟨n,a,b,ha,hb,hl,hs⟩ := ht f.val hf
  exact Submodule.subset_span ⟨hf,M.residual_support hf,M.data,F,n,a,b,ha,hb,hl,hs⟩

end ProperInduction
end Langlands.Endoscopy.Classification.PacketTable
