import Langlands.Endoscopy.GeometricTransfer.RealRootPhase

/-! # Local regularity of the inverse elliptic transfer sum -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Langlands.Endoscopy.GeometricTransfer.RealRoot

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth representative on one neighbourhood of zero which agrees
 there at the specified regular points. -/
def SmoothAlong (R : Set E) (f : E → ℂ) : Prop :=
  ∃ g : E → ℂ, (∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ g x) ∧
    ∀ᶠ x in 𝓝 (0 : E), x ∈ R → g x = f x

namespace SmoothAlong
variable {R : Set E} {f g : E → ℂ}

theorem neighbourhood (hf : SmoothAlong R f) :
    ∃ (u : E → ℂ) (U : Set E), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ u U ∧ EqOn u f (U ∩ R) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨U, hU, ho, h0⟩ := mem_nhds_iff.mp (hu.and he)
  refine ⟨u, U, ho, h0, fun x hx => ?_, fun x hx => (hU hx.1).2 hx.2⟩
  exact (show ContDiffAt ℝ ∞ u x from (hU hx).1).contDiffWithinAt

theorem of_neighbourhood {u : E → ℂ} {U : Set E} (ho : IsOpen U) (h0 : 0 ∈ U)
    (hu : ContDiffOn ℝ ∞ u U) (he : EqOn u f (U ∩ R)) : SmoothAlong R f := by
  have h : ∀ᶠ x in 𝓝 (0 : E), x ∈ U := ho.mem_nhds h0
  exact ⟨u, h.mono (fun x hx => hu.contDiffAt (ho.mem_nhds hx)),
    h.mono fun _ hx hr => he ⟨hx, hr⟩⟩

theorem congr (hf : SmoothAlong R f) (h : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → f x = g x) :
    SmoothAlong R g := by
  obtain ⟨u, hu, he⟩ := hf
  exact ⟨u, hu, (he.and h).mono fun _ a b => (a.1 b).trans (a.2 b)⟩

theorem const (c : ℂ) : SmoothAlong R (fun _ => c) :=
  ⟨_, Eventually.of_forall (fun _ => contDiffAt_const), Eventually.of_forall fun _ _ => rfl⟩

theorem add (hf : SmoothAlong R f) (hg : SmoothAlong R g) : SmoothAlong R (fun x => f x + g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, hd⟩ := hg
  exact ⟨fun x => u x + v x, (hu.and hv).mono fun _ h => h.1.add h.2,
    (he.and hd).mono fun _ h a => congrArg₂ (· + ·) (h.1 a) (h.2 a)⟩

theorem mul (hf : SmoothAlong R f) (hg : SmoothAlong R g) : SmoothAlong R (fun x => f x * g x) := by
  obtain ⟨u, hu, he⟩ := hf
  obtain ⟨v, hv, hd⟩ := hg
  exact ⟨fun x => u x * v x, (hu.and hv).mono fun _ h => h.1.mul h.2,
    (he.and hd).mono fun _ h a => congrArg₂ (· * ·) (h.1 a) (h.2 a)⟩

theorem sum {J : Type*} (s : Finset J) {u : J → E → ℂ} (h : ∀ j, SmoothAlong R (u j)) :
    SmoothAlong R (fun x => ∑ j ∈ s, u j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (R := R) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {J : Type*} (s : Finset J) {u : J → E → ℂ} (h : ∀ j, SmoothAlong R (u j)) :
    SmoothAlong R (fun x => ∏ j ∈ s, u j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (R := R) 1)
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem pull {T : Set V} {v : V → ℂ} (hv : SmoothAlong T v) (L : E →L[ℝ] V)
    (h : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → L x ∈ T) : SmoothAlong R (fun x => v (L x)) := by
  obtain ⟨u, hu, he⟩ := hv
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  exact ⟨fun x => u (L x), (hl.eventually hu).mono fun x hx => hx.comp x L.contDiff.contDiffAt,
    ((hl.eventually he).and h).mono fun _ hx hr => hx.1 (hx.2 hr)⟩

end SmoothAlong

/-- One row of the local inverse sum. Separate rows may have the same
 endoscopic datum and the same limiting semisimple element. -/
structure Branch (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Target : Type v
  [norm : NormedAddCommGroup Target]
  [space : NormedSpace ℝ Target]
  lift : E →L[ℝ] Target
  targetRegular : Set Target
  targetSign : Target → ℂ
  factor : E → ℂ
  imp : E → ℂ
  count : ℕ
  root : Fin count → Root
  coord : Fin count → E →L[ℝ] ℝ

attribute [instance] Branch.norm Branch.space

namespace Branch
variable (b : Branch.{u,v} E)

def signedProduct (x : E) : ℂ := ∏ i, (b.root i).term (b.coord i x)

/-- The chart identifications on the regular locus and the smooth part
 of the inverse factor. Constants from choices of signs may be included in `imp`. -/
structure Chart (R : Set E) (σ : E → ℂ) : Prop where
  regular : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → b.lift x ∈ b.targetRegular
  avoids : ∀ i, ∀ᶠ x in 𝓝 (0 : E), x ∈ R → (b.root i).wall → b.coord i x ≠ 0
  source : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → σ x = ∏ i, (b.root i).sourceSign (b.coord i x)
  target : ∀ᶠ x in 𝓝 (0 : E), x ∈ R →
    (∏ i, (b.root i).targetSign (b.coord i x)) * b.targetSign (b.lift x) = 1
  inverse : ∀ᶠ x in 𝓝 (0 : E), x ∈ R →
    (b.factor x)⁻¹ = b.imp x * ∏ i, (b.root i).inverseII (b.coord i x)
  smooth : SmoothAlong R b.imp

variable {b} {R : Set E} {σ : E → ℂ}

theorem Chart.signed (h : b.Chart R σ) : SmoothAlong R b.signedProduct := by
  refine SmoothAlong.prod Finset.univ (u := fun i x => (b.root i).term (b.coord i x)) ?_
  intro i
  obtain ⟨g, hg, he⟩ := (b.root i).extension
  have ht : SmoothAlong {t | (b.root i).wall → t ≠ 0} (b.root i).term :=
    ⟨g, hg, Eventually.of_forall he⟩
  exact ht.pull (b.coord i) (h.avoids i)

theorem Chart.summand (h : b.Chart R σ) {v : b.Target → ℂ}
    (hv : SmoothAlong b.targetRegular (fun y => b.targetSign y * v y)) :
    SmoothAlong R (fun x => σ x * ((b.factor x)⁻¹ * v (b.lift x))) := by
  apply ((h.smooth.mul h.signed).mul (hv.pull b.lift h.regular)).congr
  filter_upwards [h.source, h.target, h.inverse] with x hs ht hi hx
  rw [hs hx, hi hx, signedProduct]
  simp only [Root.term, Finset.prod_mul_distrib]
  conv_rhs => rw [← one_mul (_ * _), ← ht hx]
  ring

end Branch

/-- The inverse sum in a source exponential chart, with a common
 measure and orbit-count scalar. -/
def inverseSum {J : Type*} [Fintype J] (b : J → Branch.{u,v} E) (c : ℂ)
    (v : ∀ j, (b j).Target → ℂ) (x : E) : ℂ :=
  c * ∑ j, ((b j).factor x)⁻¹ * v j ((b j).lift x)

theorem smooth_inverseSum {J : Type*} [Fintype J] (b : J → Branch.{u,v} E) (c : ℂ)
    {R : Set E} {σ : E → ℂ} (h : ∀ j, (b j).Chart R σ) (v : ∀ j, (b j).Target → ℂ)
    (hv : ∀ j, SmoothAlong (b j).targetRegular (fun y => (b j).targetSign y * v j y))
    {φ : E → ℂ} (he : ∀ᶠ x in 𝓝 (0 : E), x ∈ R → φ x = inverseSum b c v x) :
    SmoothAlong R (fun x => σ x * φ x) := by
  apply ((SmoothAlong.const c).mul (SmoothAlong.sum Finset.univ (u := fun j x =>
    σ x * (((b j).factor x)⁻¹ * v j ((b j).lift x))) fun j => (h j).summand (hv j))).congr
  filter_upwards [he] with x hx hr
  rw [hx hr, inverseSum, ← Finset.mul_sum, mul_left_comm]

end Langlands.Endoscopy.GeometricTransfer.RealRoot
