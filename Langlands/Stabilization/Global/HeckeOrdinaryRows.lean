import Langlands.Stabilization.Global.HeckeTensorEvaluation
import Langlands.Endoscopy.Global.MatchingTensor

/-! # Evaluating both sides of ordinary transfer on regular rows -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open Filter Langlands.Endoscopy.Global Langlands.RestrictedTensor
open scoped Classical

namespace Langlands.Stabilization.Global.HeckeOrdinaryRows
open HeckeAuxiliaryRead

variable {ι Y : Type} {A B : OrbitalFamily.{0,0,0} ι} {M : MatchingFamily A B}
  {E : Finset ι}

/-- For each global orbital evaluation choose the local strongly regular rows.
The exceptional set for their unit values can depend on the evaluation. -/
structure Points (M : MatchingFamily A B) (Y : Type) where
  row : Y → ∀ i, (M.atPlace i).regular
  unit : ∀ y, ∀ᶠ i in cofinite, (B.atPlace i).orbital (row y i).val (B.unit i) = 1

private theorem mapped {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {a : ∀ i, V i} {b : ∀ i, W i} {L : ∀ i, V i →ₗ[ℂ] W i}
    {l : ∀ i, W i →ₗ[ℂ] ℂ} {hL : ∀ᶠ i in cofinite, L i (a i) = b i}
    {hl : ∀ᶠ i in cofinite, l i (b i) = 1} (x : Space ℂ V E a) :
    RestrictedTensor.map E E b (fun _ => 1) l hl (RestrictedTensor.map E E a b L hL x) =
      RestrictedTensor.map E E a (fun _ => 1) (fun i => (l i).comp (L i))
        (preserves_comp hL hl) x :=
  LinearMap.congr_fun (RestrictedTensor.map_comp E E E a b _ L l hL hl) x

namespace Points
variable (p : Points M Y) (H : M.Inputs E)

/-- Evaluation on the stable orbital quotient. -/
def value (E : Finset ι) : B.Q E →ₗ[ℂ] (Y → ℂ) :=
  tensorValues (fun i (q : (M.atPlace i).regular) => (B.atPlace i).eval q.val)
    p.row p.unit E

def target (E : Finset ι) : B.Test E →ₗ[ℂ] (Y → ℂ) :=
  tensorValues (fun i (q : (M.atPlace i).regular) => (B.atPlace i).orbital q.val)
    p.row p.unit E

include H in
theorem source_unit (y : Y) : ∀ᶠ i in cofinite, (M.atPlace i).row (p.row y i) (A.unit i) = 1 := by
  filter_upwards [p.unit y, H.preserves] with i hi h
  exact (H.localMap_spec i (A.unit i) (p.row y i)).symm.trans
    ((congrArg ((B.atPlace i).eval (p.row y i).val) h).trans hi)

def source (H : M.Inputs E) : A.Test E →ₗ[ℂ] (Y → ℂ) :=
  tensorValues (fun i => (M.atPlace i).row) p.row (p.source_unit H) E

theorem target_eq (g : B.Test E) : p.target E g = p.value E (B.classOf E g) := by
  funext y
  simp only [value, target, tensorValues, LinearMap.pi_apply, LinearMap.comp_apply,
    OrbitalFamily.classOf]
  rw [mapped]
  rfl

theorem source_eq (f : A.Test E) : p.source H f = p.value E (H.onTests f) := by
  funext y
  simp only [value, source, tensorValues, LinearMap.pi_apply, MatchingFamily.Inputs.onTests,
    H.transfer_eq_map, OrbitalFamily.classOf]
  simp only [LinearMap.comp_apply]
  rw [mapped, mapped]
  have h : (fun i => (((B.atPlace i).eval (p.row y i).val).comp (H.localMap i)).comp
      (A.atPlace i).classOf) = (fun i => (M.atPlace i).row (p.row y i)) := by
    funext i
    exact LinearMap.ext fun x => H.localMap_spec i x (p.row y i)
  simp only [h]

/-- All finite patterns of regular rows occur with unit tails. -/
def Realizes (E : Finset ι) : Prop :=
  ∀ (V : Index E) (q : ∀ i : V.val, (M.atPlace i).regular), ∃ y,
    (∀ i : V.val, p.row y i = q i) ∧
      ∀ i ∉ V.val, (B.atPlace i).orbital (p.row y i).val (B.unit i) = 1

include H in
theorem injective (hp : p.Realizes E) : Function.Injective (p.value E) := by
  refine tensorValues_injective (M := E) (u := B.unitQ)
    (fun i (q : (M.atPlace i).regular) => (B.atPlace i).eval q.val) p.row p.unit ?_ hp
  intro i z hz
  apply (H.determines i).eq_of_eval_eq
  intro q
  rw [map_zero]
  exact hz q

theorem matches_iff (hp : p.Realizes E) (f : A.Test E) (g : B.Test E) :
    M.Matches f g ↔ p.source H f = p.target E g := by
  rw [H.matches_iff, p.source_eq, p.target_eq, (p.injective H hp).eq_iff, eq_comm]
  rfl

end Points
end Langlands.Stabilization.Global.HeckeOrdinaryRows

namespace Langlands.Stabilization.Global
open HeckeOrdinaryRows

/-- Regular products factor through the restricted tensor transfer. Realizing
all finite patterns makes this a test for matching in both directions. -/
def HeckeOrdinaryRowsStatement : Prop :=
  ∀ {ι Y : Type} {A B : OrbitalFamily.{0,0,0} ι} {M : MatchingFamily A B}
    {E : Finset ι} (p : Points M Y) (H : M.Inputs E),
    (∀ f, p.source H f = p.value E (H.onTests f)) ∧
    (∀ g, p.target E g = p.value E (B.classOf E g)) ∧
    (∀ f g, M.Matches f g → p.source H f = p.target E g) ∧
    (p.Realizes E → Function.Injective (p.value E) ∧
      ∀ f g, M.Matches f g ↔ p.source H f = p.target E g)

end Langlands.Stabilization.Global
