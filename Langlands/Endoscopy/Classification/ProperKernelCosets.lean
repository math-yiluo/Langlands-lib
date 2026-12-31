import Langlands.Endoscopy.Classification.ProperKernelTest

/-! # Propagation of the kernel trace test at a single level -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis HarmonicAnalysis.HomogeneousFunctions.Renard
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a

namespace CompactDetection
open Hecke
variable (G : LocalGroup.{g}) (L : OpenSubgroup G.X) (hL : IsCompact (L : Set G.X))

include hL in
/-- A commuting operator fixing the level subspace is invisible to every
right invariant test of that level. -/
theorem twist_of_fixed {E : Type v} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G.X E) (adm : IsAdmissible ρ) (T : Module.End ℂ E)
    (comm : ∀ y v, ρ y (T v) = T (ρ y v)) (fix : ∀ v, v ∈ fixedVectors ρ L.toSubgroup → T v = v)
    (f : SchwartzBruhat G.X) (hf : ∀ k : L, ∀ y, f (y * (k : G.X)) = f y) :
    BaseChange.twistedDistribution G.haar ρ adm T f =
      BaseChange.twistedDistribution G.haar ρ adm 1 f := by
  let J : ρ.IntertwiningMap ρ := ⟨T,fun y => LinearMap.ext fun v => (comm y v).symm⟩
  let e := HeckeAlgebra.normalizedIndicator G.haar L hL
  let A := heckeAction G.haar ρ adm.1
  have hT (v : E) : A e (T v) = A e v := by
    have eq : T (A e v) = A e (T v) := integratedAction_intertwiner G.haar adm.1 adm.1 J
      (HeckeAlgebra.toTestFunction G.haar e) v
    exact eq.symm.trans (fix _ (heckeAction_normalizedIndicator_mem G.haar ρ adm.1 L hL v))
  let F : HeckeAlgebra G.haar := f
  have hm : A F * A e = A F := by
    rw [← map_mul, show F * e = F from
      HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant G.haar L hL F hf]
  rw [BaseChange.twistedDistribution_apply, BaseChange.twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change A F (T v) = A F v
  rw [← hm, Module.End.mul_apply, Module.End.mul_apply, hT]

variable {H : Type u} [Group H] {J : Type i} [Fintype J]
    {V : J → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ G.X (V j)) (adm : ∀ j, IsAdmissible (ρ j))
    (τ : ∀ j, Representation ℂ H (V j)) (s : Finset H)

/-- The trace difference distribution for a finite set in a commuting action. -/
def involutionDefect : Distribution G.X :=
  ∑ h ∈ s, ((∑ j, BaseChange.twistedDistribution G.haar (ρ j) (adm j) (τ j 1)) -
    ∑ j, BaseChange.twistedDistribution G.haar (ρ j) (adm j) (τ j h))

theorem involutionDefect_apply (f : SchwartzBruhat G.X) :
    involutionDefect G ρ adm τ s f =
      ∑ h ∈ s, ((∑ j, BaseChange.twistedDistribution G.haar (ρ j) (adm j) (τ j 1) f) -
        ∑ j, BaseChange.twistedDistribution G.haar (ρ j) (adm j) (τ j h) f) := by
  simp only [involutionDefect,LinearMap.sum_apply,LinearMap.sub_apply]

theorem involutionDefect_of_indicator
    (hc : ∀ j h y v, ρ j y (τ j h v) = τ j h (ρ j y v)) (hs : ∀ h ∈ s, h * h = 1)
    (van : involutionDefect G ρ adm τ s (G.indicator L hL) = 0)
    (f : SchwartzBruhat G.X) (hf : ∀ k : L, ∀ y, f (y * (k : G.X)) = f y) :
    involutionDefect G ρ adm τ s f = 0 := by
  rw [involutionDefect_apply] at van ⊢
  have fix := (total_iff G.haar ρ adm τ hc s hs L hL).mp van
  refine Finset.sum_eq_zero fun h hh => sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_one]
  exact (twist_of_fixed G L hL (ρ j) (adm j) (τ j h) (hc j h) (fix h hh j) f hf).symm

end CompactDetection

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p q : B.Presentation x}

namespace ActionLaws
open private defect_apply_iff from Langlands.Endoscopy.Classification.ProperKernelTest

theorem defect_of_indicator (d : R.ActionLaws q) (L : OpenSubgroup (B.group x).X)
    (hL : IsCompact (L : Set (B.group x).X)) (van : R.kernelDefect q ((B.group x).indicator L hL) = 0)
    (f : SchwartzBruhat (B.group x).X) (hf : ∀ k : L, ∀ y, f (y * (k : (B.group x).X)) = f y) :
    R.kernelDefect q f = 0 := by
  let c := (B.packet q.residual).toSupport
  let ρ := fun j => R.ind q (c j)
  let adm := fun j => R.adm q (c j)
  let τ := fun j => d.kernelAction (c j)
  have eq (t : SchwartzBruhat (B.group x).X) : R.kernelDefect q t = 0 ↔
      CompactDetection.involutionDefect (B.group x) (V := fun j => R.Space q (c j))
        ρ adm τ q.kernelChecks t = 0 := by
    rw [CompactDetection.involutionDefect_apply]
    refine defect_apply_iff (R := R) (p := q) t (fun h => ∑ j,
      BaseChange.twistedDistribution (B.group x).haar (ρ j) (adm j) (τ j h) t) ?_
    intro h
    exact d.trace_word h (kernelWord q h) (kernelWord_spec q h) t
  exact (eq f).mpr (CompactDetection.involutionDefect_of_indicator (B.group x) L hL
    (V := fun j => R.Space q (c j)) ρ adm τ q.kernelChecks (fun j => d.commutes (c j))
    q.kernelChecks_sq ((eq _).mp van) f hf)

/-- Any common spanning level certifies the kernel test, without further shrinking. -/
theorem descent_at_level (d : R.ActionLaws q) (C : R.ProperLevel p q) :
    R.Descent q ↔ R.kernelDefect q ((B.group x).indicator C.level C.compact) = 0 := by
  refine ⟨fun h => by rw [h.defect_zero,LinearMap.zero_apply],fun van => ?_⟩
  let A : (ProperIndex q → ℂ) →ₗ[ℂ] ℂ := ∑ h ∈ q.kernelChecks,
    (LinearMap.proj (R := ℂ) (φ := fun _ : ProperIndex q => ℂ) (.inl 1) - LinearMap.proj (.inl h))
  have eq (f : SchwartzBruhat (B.group x).X) : A (R.properValues p q f) = R.kernelDefect q f := by
    simp only [A,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.proj_apply,properValues,
      LinearMap.pi_apply,kernelDefect]
  have all := (C.basis 0).detects A
  simp only [eq] at all
  have hz := all.mpr fun j => d.defect_of_indicator C.level C.compact van _
    (cosetTest_mul_stab C.level C.compact ((C.basis 0).point j))
  apply (d.descent_iff_indicators (B.group x).identity).mpr
  intro U hu hi
  exact hz ⟨(B.group x).indicator U hu,fun y hy =>
    (B.group x).indicator_zero U hu hi y (fun e => hy (ite_eq_left e))⟩

end ActionLaws
end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
