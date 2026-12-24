import Langlands.Endoscopy.TwistedAubert.AnalyticSections

/-! # Specializing analytic operator families from punctured identities -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Filter _root_.Topology
universe u v w
variable {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- A family is analytic on vectors if it sends each constant vector to a finite
analytic section. -/
def AnalyticOperator (a : ℂ → V →ₗ[ℂ] W) : Prop :=
  ∀ v, AnalyticSection (fun z => a z v)

namespace AnalyticOperator
open AnalyticSection
variable {a : ℂ → V →ₗ[ℂ] W} (ha : AnalyticOperator a)

theorem const (A : V →ₗ[ℂ] W) : AnalyticOperator (fun _ => A) :=
  fun x => AnalyticSection.const (A x)

include ha in
theorem apply {f : ℂ → V} (h : AnalyticSection f) : AnalyticSection (fun z => a z (f z)) := by
  induction h with
  | term c hc v => simp only [map_smul]; exact (ha v).mul c hc
  | add _ _ h₁ h₂ => simp only [Pi.add_apply,map_add]; exact h₁.add h₂

include ha in
theorem scale {c : ℂ → ℂ} (hc : AnalyticAt ℂ c 0) :
    AnalyticOperator (fun z => c z • a z) := fun v => (ha v).mul c hc

include ha in
theorem comp {X : Type*} [AddCommGroup X] [Module ℂ X] {b : ℂ → X →ₗ[ℂ] V}
    (hb : AnalyticOperator b) : AnalyticOperator (fun z => (a z).comp (b z)) :=
  fun x => ha.apply (hb x)

private def onGerms (a : ℂ → V →ₗ[ℂ] W) : Germ (𝓝 (0 : ℂ)) V → Germ (𝓝 (0 : ℂ)) W :=
  Germ.map' (fun f z => a z (f z)) (fun _ _ h => h.mono fun z hz => congrArg (a z) hz)

/-- Apply the operator to a germ of sections. -/
def push : space V →ₗ[ℂ] space W where
  toFun x := ⟨onGerms a x.val,by
    obtain ⟨f,h,rfl⟩ := exists_rep x
    exact ⟨_,ha.apply h,rfl⟩⟩
  map_add' x y := by
    obtain ⟨f,h,rfl⟩ := exists_rep x
    obtain ⟨g,k,rfl⟩ := exists_rep y
    apply Subtype.ext
    change Germ.ofFun (l := 𝓝 (0 : ℂ)) (fun z => a z (f z + g z)) =
      Germ.ofFun (fun z => a z (f z) + a z (g z))
    simp only [map_add]
  map_smul' c x := by
    obtain ⟨f,h,rfl⟩ := exists_rep x
    apply Subtype.ext
    change Germ.ofFun (l := 𝓝 (0 : ℂ)) (fun z => a z (c • f z)) =
      Germ.ofFun (fun z => c • a z (f z))
    simp only [map_smul]

theorem push_germ {f : ℂ → V} (h : AnalyticSection f) : ha.push h.germ = (ha.apply h).germ :=
  rfl

theorem push_eval (x : space V) : (fiber W).eval (ha.push x) = a 0 ((fiber V).eval x) := by
  obtain ⟨f,h,rfl⟩ := exists_rep x
  rfl

theorem push_shift (x : space V) : ha.push (shift x) = shift (ha.push x) := by
  obtain ⟨f,h,rfl⟩ := exists_rep x
  rw [shift_germ, push_germ, push_germ, shift_germ, germ_eq]
  exact Eventually.of_forall fun z => map_smul _ z _

private theorem power_germ {f : ℂ → V} (h : AnalyticSection f) (d : ℕ) :
    (shift ^ d) h.germ = (h.mul (fun z => z ^ d) (analyticAt_id.pow d)).germ := by
  induction d with
  | zero =>
    rw [pow_zero,Module.End.one_apply,germ_eq]
    exact Eventually.of_forall fun z => by simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply,ih,shift_germ,germ_eq]
    exact Eventually.of_forall fun z => by simp [smul_smul,pow_succ']

variable {b : ℂ → W →ₗ[ℂ] V} (hb : AnalyticOperator b) {d : ℕ}

theorem push_power (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x, b z (a z x) = z ^ d • x)
    (x : space V) : hb.push (ha.push x) = (shift ^ d) x := by
  obtain ⟨f,hf,rfl⟩ := exists_rep x
  rw [push_germ,push_germ,power_germ,germ_eq]
  exact h.mono fun z hz => hz (f z)

end AnalyticOperator

/-- A pair of analytic operator families which are inverse up to a power of
the parameter away from zero. -/
structure AnalyticComparison (V W : Type v) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : ℕ) where
  f : ℂ → V →ₗ[ℂ] W
  g : ℂ → W →ₗ[ℂ] V
  regular_f : AnalyticOperator f
  regular_g : AnalyticOperator g
  gf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x, g z (f z x) = z ^ d • x
  fg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ y, f z (g z y) = z ^ d • y

namespace AnalyticComparison
open AnalyticSection
variable {X Y : Type v} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {d : ℕ} (C : AnalyticComparison X Y d)

def comparison : (fiber X).Comparison (fiber Y) d where
  f := C.regular_f.push
  g := C.regular_g.push
  ft := C.regular_f.push_shift
  gt := C.regular_g.push_shift
  gf := C.regular_f.push_power C.regular_g C.gf
  fg := C.regular_g.push_power C.regular_f C.fg

/-- The operators extend to analytic families intertwined on the punctured neighborhood. -/
def Intertwines (r : Module.End ℂ X) (s : Module.End ℂ Y) : Prop :=
  ∃ (a : ℂ → Module.End ℂ X) (b : ℂ → Module.End ℂ Y),
    AnalyticOperator a ∧ AnalyticOperator b ∧ a 0 = r ∧ b 0 = s ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x, C.f z (a z x) = b z (C.f z x)

theorem lifts {r : Module.End ℂ X} {s : Module.End ℂ Y} (h : C.Intertwines r s) :
    C.comparison.Lifts r s := by
  obtain ⟨a,b,ha,hb,rfl,rfl,he⟩ := h
  refine ⟨ha.push,hb.push,ha.push_eval,hb.push_eval,ha.push_shift,hb.push_shift,?_⟩
  intro x
  obtain ⟨f,hf,rfl⟩ := exists_rep x
  change (C.regular_f.apply (ha.apply hf)).germ = (hb.apply (C.regular_f.apply hf)).germ
  rw [germ_eq]
  exact he.mono fun z hz => hz (f z)

theorem common {G : Type u} [Group G] {R S : Rep.{v} ℂ G}
    (D : AnalyticComparison R S d) {T : Module.End ℂ R} {U : Module.End ℂ S}
    (hg : ∀ g, D.Intertwines (R.ρ g) (S.ρ g)) (ht : D.Intertwines T U) :
    CommonFactors R T S U :=
  D.comparison.common (fun g => D.lifts (hg g)) (D.lifts ht)

end AnalyticComparison
end Langlands.Endoscopy.TwistedAubert
