import Langlands.Endoscopy.TwistedAubert.ParameterFiltration
import Mathlib.Topology.Germ
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite analytic sections of an algebraic complex vector space -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Filter _root_.Topology
universe v w
variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Finite sums of scalar functions analytic at zero times fixed vectors.
No norm on the vector space is required. -/
inductive AnalyticSection : (ℂ → V) → Prop
  | term (c : ℂ → ℂ) (hc : AnalyticAt ℂ c 0) (v : V) : AnalyticSection (fun z => c z • v)
  | add {f g : ℂ → V} : AnalyticSection f → AnalyticSection g → AnalyticSection (f + g)

namespace AnalyticSection
variable {f g : ℂ → V}

theorem const (v : V) : AnalyticSection (fun _ => v) := by
  simpa using term (fun _ => 1) analyticAt_const v

theorem mul (h : AnalyticSection f) (c : ℂ → ℂ) (hc : AnalyticAt ℂ c 0) :
    AnalyticSection (fun z => c z • f z) := by
  induction h with
  | term a ha v => simp only [smul_smul]; exact term _ (hc.mul ha) v
  | add _ _ ha hb => simp only [Pi.add_apply,smul_add]; exact ha.add hb

theorem continuous_dual (h : AnalyticSection f) (l : Module.Dual ℂ V) :
    ContinuousAt (fun z => l (f z)) 0 := by
  induction h with
  | term c hc v => simp only [map_smul]; exact hc.continuousAt.smul continuousAt_const
  | add _ _ ha hb => simp only [Pi.add_apply,map_add]; exact ha.add hb

theorem extend (hf : AnalyticSection f) (hg : AnalyticSection g) (e : f =ᶠ[𝓝[≠] 0] g) :
    f =ᶠ[𝓝 0] g := by
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE e
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  have h := ((hf.continuous_dual l).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hg.continuous_dual l)).mp (e.fun_comp l)
  exact h.eq_of_nhds

theorem divide (h : AnalyticSection f) :
    ∃ g : ℂ → V, AnalyticSection g ∧ ∀ z, f z - f 0 = z • g z := by
  induction h with
  | term c hc v =>
    obtain ⟨p,hp⟩ := hc
    refine ⟨_,term (dslope c 0) ⟨_,hp.has_fpower_series_dslope_fslope⟩ v,fun z => ?_⟩
    have he := sub_smul_dslope c 0 z
    rw [sub_zero,smul_eq_mul] at he
    rw [← sub_smul,smul_smul,he]
  | add _ _ ha hb =>
    obtain ⟨a,ha,ea⟩ := ha
    obtain ⟨b,hb,eb⟩ := hb
    refine ⟨_,ha.add hb,fun z => ?_⟩
    simp only [Pi.add_apply,smul_add,← ea,← eb]
    abel

/-- The space of germs of finite analytic sections. -/
def space (V : Type v) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (Germ (𝓝 (0 : ℂ)) V) where
  carrier := {x | ∃ f : ℂ → V, AnalyticSection f ∧ Germ.ofFun f = x}
  zero_mem' := ⟨_,const 0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨_,h.add k,rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,h,rfl⟩
    exact ⟨_,h.mul (fun _ => c) analyticAt_const,rfl⟩

def germ (h : AnalyticSection f) : space V := ⟨Germ.ofFun f,_,h,rfl⟩

theorem exists_rep (x : space V) : ∃ (f : ℂ → V) (h : AnalyticSection f), h.germ = x := by
  obtain ⟨f,h,he⟩ := x.property
  exact ⟨f,h,Subtype.ext he⟩

theorem germ_eq (hf : AnalyticSection f) (hg : AnalyticSection g) :
    hf.germ = hg.germ ↔ f =ᶠ[𝓝[≠] 0] g := by
  rw [Subtype.ext_iff]
  change (f : Germ (𝓝 (0 : ℂ)) V) = g ↔ _
  rw [Germ.coe_eq]
  exact ⟨fun h => h.filter_mono nhdsWithin_le_nhds, hf.extend hg⟩

def shift : Module.End ℂ (space V) where
  toFun x := ⟨(Germ.ofFun id : Germ (𝓝 (0 : ℂ)) ℂ) • x.val,by
    obtain ⟨f,h,rfl⟩ := exists_rep x
    exact ⟨_,h.mul id analyticAt_id,rfl⟩⟩
  map_add' x y := by
    obtain ⟨f,h,rfl⟩ := exists_rep x
    obtain ⟨g,k,rfl⟩ := exists_rep y
    apply Subtype.ext
    change Germ.ofFun (l := 𝓝 (0 : ℂ)) (fun z => z • (f z + g z)) =
      Germ.ofFun (fun z => z • f z + z • g z)
    simp only [smul_add]
  map_smul' c x := by
    obtain ⟨f,h,rfl⟩ := exists_rep x
    apply Subtype.ext
    change Germ.ofFun (l := 𝓝 (0 : ℂ)) (fun z => z • c • f z) =
      Germ.ofFun (fun z => c • z • f z)
    exact congrArg _ (funext fun z => smul_comm z c (f z))

theorem shift_germ (h : AnalyticSection f) :
    shift h.germ = (h.mul id analyticAt_id).germ := rfl

theorem shift_injective : Function.Injective (shift (V := V)) := by
  intro x y h
  obtain ⟨f,hf,rfl⟩ := exists_rep x
  obtain ⟨g,hg,rfl⟩ := exists_rep y
  rw [shift_germ,shift_germ,germ_eq] at h
  rw [germ_eq]
  filter_upwards [h,self_mem_nhdsWithin] with z hz hn
  exact smul_right_injective V (show z ≠ 0 from hn) hz

/-- At zero the quotient by the parameter is the original vector space. -/
def fiber (V : Type v) [AddCommGroup V] [Module ℂ V] : Specialization.{v,v} V where
  sections := space V
  t := shift
  injective := shift_injective
  eval := Germ.valueₗ.comp (space V).subtype
  onto v := ⟨(const v).germ,rfl⟩
  zero := by
    intro x
    constructor
    · obtain ⟨f,hf,rfl⟩ := exists_rep x
      intro hx
      change f 0 = 0 at hx
      obtain ⟨g,hg,he⟩ := hf.divide
      refine ⟨hg.germ,?_⟩
      rw [shift_germ,germ_eq]
      exact Eventually.of_forall fun z => by simpa only [hx,sub_zero,id] using he z
    · rintro ⟨y,rfl⟩
      obtain ⟨f,hf,rfl⟩ := exists_rep y
      exact zero_smul ℂ (f 0)

end AnalyticSection
end Langlands.Endoscopy.TwistedAubert
