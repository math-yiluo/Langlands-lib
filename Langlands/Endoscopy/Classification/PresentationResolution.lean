import Langlands.Endoscopy.Classification.MarkedWords
import Langlands.Representation.Aubert.Twisted.DiagonalTrace

/-! # Transport between presentations by resolutions on occurrence spaces -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open HarmonicAnalysis Packet BaseChange MeasureTheory JacquetLanglands
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u v w i g r o a

private theorem trace_sum_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Fintype ι] (T : finiteRankEnd V) (S : ι → Module.End ℂ V)
    (A : Module.End ℂ V) (h : ∑ j, S j = A) :
    (∑ j, FiniteRankEnd.trace (⟨T.val.comp (S j), T.property.comp_right (S j)⟩ :
      finiteRankEnd V)) = FiniteRankEnd.trace
        (⟨T.val.comp A,T.property.comp_right A⟩ : finiteRankEnd V) := by
  rw [← map_sum]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  rw [Submodule.coe_sum]
  ext v
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,← h,map_sum]

section Resolutions
variable {G : Type*} [Group G] {I J : Type*} [Fintype I] [Fintype J]
    {V : I → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    {U : J → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]

/-- Diagonal blocks of two resolutions. No bijection of the two occurrence sets
or vanishing of off-diagonal blocks is required. -/
structure TwoResolutions (ρ : ∀ k, Representation ℂ G (V k))
    (π : ∀ j, Representation ℂ G (U j)) where
  forward : ∀ k j, (ρ k).IntertwiningMap (π j)
  back : ∀ k j, (π j).IntertwiningMap (ρ k)
  source : ∀ k, ∑ j, (back k j).toLinearMap ∘ₗ (forward k j).toLinearMap = LinearMap.id
  target : ∀ j, ∑ k, (forward k j).toLinearMap ∘ₗ (back k j).toLinearMap = LinearMap.id

variable {ρ : ∀ k, Representation ℂ G (V k)} {π : ∀ j, Representation ℂ G (U j)}
    (E : TwoResolutions ρ π)

theorem TwoResolutions.separate (k : I) {v w : V k}
    (h : ∀ j, E.forward k j v = E.forward k j w) : v = w := by
  have res (z) : ∑ j, E.back k j (E.forward k j z) = z := by
    have e := LinearMap.congr_fun (E.source k) z
    rw [LinearMap.sum_apply,LinearMap.id_apply] at e
    exact e
  exact (res v).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [h j]).trans (res w))

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem TwoResolutions.trace (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (aρ : ∀ k, IsAdmissible (ρ k)) (aπ : ∀ j, IsAdmissible (π j))
    (T : ∀ k, Module.End ℂ (V k)) (S : ∀ j, Module.End ℂ (U j))
    (h : ∀ k j v, E.forward k j (T k v) = S j (E.forward k j v)) (f : SchwartzBruhat G) :
    ∑ k, twistedDistribution μ (ρ k) (aρ k) (T k) f =
      ∑ j, twistedDistribution μ (π j) (aπ j) (S j) f := by
  let A (k j) := (E.forward k j).toLinearMap ∘ₗ T k ∘ₗ (E.back k j).toLinearMap
  let F (k j) := twistedDistribution μ (π j) (aπ j) (A k j) f
  refine Eq.trans (b := ∑ k, ∑ j, F k j) (Finset.sum_congr rfl ?_) ?_
  · intro k _
    have e := Aubert.Twisted.twistedDistribution_eq_sum_diagonal μ (ρ k) (aρ k)
      π aπ (E.back k) (E.forward k) (E.source k) (T k)
    have eq := LinearMap.congr_fun e f
    rw [LinearMap.sum_apply] at eq
    exact eq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  apply trace_sum_right (Character.finiteRankIntegratedAction μ (π j) (aπ j) f)
    (fun k => A k j) (S j)
  ext v
  have e := LinearMap.congr_fun (E.target j) v
  rw [LinearMap.sum_apply,LinearMap.id_apply] at e
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ (congrArg (S j) e)
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => h k j (E.back k j v)
end Resolutions

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p q : B.Presentation x}

abbrev OccurrenceResolution (R : D.Operators) (q p : B.Presentation x) :=
  TwoResolutions (fun k => R.ind q ((B.packet q.residual).toSupport k))
    (fun j => R.ind p ((B.packet p.residual).toSupport j))

namespace OccurrenceResolution
variable (E : R.OccurrenceResolution q p)

def Carries (n : q.Normalizer) (m : p.Normalizer) : Prop :=
  ∀ k j v, E.forward k j (R.pairedOp q ((B.packet q.residual).toSupport k) n v) =
    R.pairedOp p ((B.packet p.residual).toSupport j) m (E.forward k j v)

/-- For each generator one lift with the correct component suffices. -/
def OnGenerators : Prop :=
  ∀ n ∈ Set.range q.residualGen ∪ Set.range q.permGen ∪ Set.range q.reflGen,
    ∃ m, p.componentHom m = q.componentHom n ∧ E.Carries n m

private theorem carries_one (laws : R.ActionLaws q) (desc : R.Descent p) :
    E.Carries 1 1 := by
  intro k j v
  rw [pairedOp_one (laws.unit _) (laws.extension _),pairedOp_one (desc.unit _) (desc.extension _)]
  rfl

private theorem carries_mul (laws : R.ActionLaws q) (desc : R.Descent p)
    {a b : q.Normalizer} {c d : p.Normalizer} (ac : E.Carries a c) (bd : E.Carries b d) :
    E.Carries (a*b) (c*d) := by
  intro k j v
  obtain ⟨_,h₁,h₂⟩ := laws.translates ((B.packet q.residual).toSupport k)
  obtain ⟨_,h₃,h₄⟩ := desc.translates ((B.packet p.residual).toSupport j)
  have es := pairedOp_mul h₁ h₂ (laws.extension _) a b
  have et := pairedOp_mul h₃ h₄ (desc.extension _) c d
  exact (congrArg (E.forward k j) (LinearMap.congr_fun es v)).trans
    ((ac k j (R.pairedOp q ((B.packet q.residual).toSupport k) b v)).trans
      ((congrArg (R.pairedOp p ((B.packet p.residual).toSupport j) c) (bd k j v)).trans
        (LinearMap.congr_fun et (E.forward k j v)).symm))

private theorem carries_congr (desc : R.Descent p) {n : q.Normalizer} {b m : p.Normalizer}
    (ab : E.Carries n b) (eq : p.componentHom b = p.componentHom m) : E.Carries n m := by
  intro k j v
  exact (ab k j v).trans (LinearMap.congr_fun
    (desc.constant ((B.packet p.residual).toSupport j) b m eq) (E.forward k j v))

theorem transport (H : E.OnGenerators) (laws : R.ActionLaws q) (desc : R.Descent p)
    (n : q.Normalizer) (m : p.Normalizer) (hm : p.componentHom m = q.componentHom n) :
    E.Carries n m := by
  have hn : n ∈ Submonoid.closure (Set.range q.residualGen ∪ Set.range q.permGen ∪
      Set.range q.reflGen) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,q.closure_generators]
    exact Subgroup.mem_top _
  have aux : ∃ b, p.componentHom b = q.componentHom n ∧ E.Carries n b := by
    refine Submonoid.closure_induction (motive := fun a _ =>
      ∃ b, p.componentHom b = q.componentHom a ∧ E.Carries a b)
      H ⟨1,by rw [map_one,map_one],E.carries_one laws desc⟩ ?_ hn
    rintro a b _ _ ⟨c,hc,ac⟩ ⟨d,hd,bd⟩
    exact ⟨c*d,by rw [map_mul,map_mul,hc,hd],E.carries_mul laws desc ac bd⟩
  obtain ⟨b,hb,ab⟩ := aux
  exact E.carries_congr desc ab (hb.trans hm.symm)

theorem descent (H : E.OnGenerators) (laws : R.ActionLaws q) (desc : R.Descent p) :
    R.Descent q := by
  refine ⟨laws.unit,laws.translates,laws.extension,?_,laws.residual⟩
  intro c n hn
  obtain ⟨k,hk⟩ := c.property
  have eq : (B.packet q.residual).toSupport k = c := Subtype.ext hk
  subst c
  have tr := E.transport H laws desc n 1 ((map_one _).trans hn.symm)
  apply LinearMap.ext
  intro v
  apply E.separate k
  intro j
  rw [tr k j v,pairedOp_one (desc.unit _) (desc.extension _)]
  rfl

theorem value (z : q.Word) (w : p.Word) (h : E.Carries (q.word z) (p.word w))
    (f : B.S.Test (B.P x).group) : R.value q z f = R.value p w f := by
  unfold Operators.value
  exact congrArg ((↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ·)
    (E.trace (B.group x).haar (fun k => R.adm q _) (fun j => R.adm p _)
      (fun k => R.pairedOp q ((B.packet q.residual).toSupport k) (q.word z))
      (fun j => R.pairedOp p ((B.packet p.residual).toSupport j) (p.word w)) h f)

theorem marked (H : E.OnGenerators) (laws : R.ActionLaws q) (desc : R.Descent p)
    (z : q.Word) (f : B.S.Test (B.P x).group) :
    R.value q z f = R.markedValue p (q.component z + (B.P x).sArthur) f := by
  apply E.value
  apply E.transport H laws desc
  rw [p.componentHom_word,q.componentHom_word,p.shiftedWord_class,add_assoc,
    show (B.P x).sArthur + (B.P x).sArthur = 0 from funext fun _ => CharTwo.add_self_eq_zero _,
    add_zero]

end OccurrenceResolution
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
