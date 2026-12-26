import Langlands.Endoscopy.Generic.IsometrySectionProof
import Langlands.Endoscopy.Generic.NilpotentFiberProof
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Semiconj.Units

/-! # Separation of regular orbits in a matrix nilpotent cone -/

open scoped Topology
namespace Langlands.Endoscopy.Generic
open MulAction Filter

/-- Relative openness for a group which locally contains all isometries. -/
theorem regularFiber (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [CharZero E]
    [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (Matrix ι ι E)ˣ)
    (V : Submodule F (Matrix ι ι E)) [MulAction G V]
    (σ : Matrix ι ι E → Matrix ι ι E) (b : Matrix ι ι E) (n : ℕ)
    (hb : IsUnit b) (hσ : Continuous σ) (h1 : σ 1 = 1)
    (hm : ∀ u v, σ (u*v) = σ v * σ u) (hi : ∀ u, σ (σ u) = u)
    (hs : σ b = b ∨ σ b = -b) (hv : ∀ x : V, σ x.val * b + b * x.val = 0)
    (hg : ∀ᶠ u : (Matrix ι ι E)ˣ in 𝓝 1, σ u.val * b * u.val = b → u ∈ G)
    (act : ∀ (g : G) (x : V), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (hd : Fintype.card ι ≤ n+2) (hp : ∀ x : V, IsNilpotent x.val → x.val ^ (n+1) = 0) :
    ∃ (r : ℕ) (χ : V → Fin r → F), Continuous χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧
      χ ⁻¹' {χ 0} = {x : V | IsNilpotent x.val} ∧
      ∀ x : V, IsNilpotent x.val → x.val ^ n ≠ 0 →
        IsClosed ({y : V | IsNilpotent y.val} \ orbit G x) := by
  obtain ⟨r,χ,hc,ha,he⟩ := nilpotentFiber F G V act
  refine ⟨r,χ,hc,ha,he,?_⟩
  intro x _ hx
  have hn : IsClosed {y : V | IsNilpotent y.val} := by
    rw [← he]
    exact isClosed_singleton.preimage hc
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases h : IsNilpotent z.val
  · obtain ⟨g,rfl⟩ := show z ∈ orbit G x by by_contra h'; exact hz ⟨h,h'⟩
    have hne : (g • x).val ^ n ≠ 0 := by
      rw [act, Units.conj_pow]
      intro e
      apply hx
      apply g.val.mul_right_inj.mp
      apply (g.val⁻¹).mul_left_inj.mp
      rw [e, mul_zero, zero_mul]
    obtain ⟨u,hu,hu'⟩ := isometrySection σ hb.unit n (g • x).val hσ h1 hm hi hs
      (hv _) hd (hp _ h) hne
    filter_upwards [(continuous_subtype_val.tendsto (g • x)).eventually
      (hu'.and (hu.eventually hg))] with y hy
    rintro ⟨hyN,hyO⟩
    obtain ⟨hb',he'⟩ := hy.1 (hp y hyN) (hv y)
    let t : G := ⟨u y.val,hy.2 hb'⟩
    apply hyO
    refine ⟨t*g,?_⟩
    change (t*g) • x = y
    rw [mul_smul]
    apply Subtype.ext
    rw [act]
    change (u y.val).val * (g • x).val * ((u y.val)⁻¹).val = y.val
    rw [← he', mul_assoc, Units.mul_inv, mul_one]
  · filter_upwards [hn.isOpen_compl.mem_nhds h] with y hy
    exact fun hy' => hy hy'.1

end Langlands.Endoscopy.Generic
