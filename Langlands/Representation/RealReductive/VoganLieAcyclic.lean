import Langlands.Representation.RealReductive.VoganLieResolution
import Langlands.Representation.RealReductive.VoganLieStep

/-! # Acyclicity of character covariants along a Lie algebra flag -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open VoganLieFree
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} {I : Type i} (C : VoganLieResolution π I)
local notation "P" => (I →₀ UniversalEnvelopingAlgebra ℂ L)
local notation "ρ" => action L I

/-- Every cocycle in the scalar covariants of the free resolution is a boundary.
The degree zero condition uses `d 0 = 0`. -/
def Acyclic (A : LieSubalgebra ℂ L) (χ : Module.Dual ℂ L) : Prop :=
  ∀ (n : ℕ) (f : Module.Dual ℂ P), f ∈ lieCovariants (ρ) A χ → f.comp (C.d (n+1)) = 0 →
    ∃ g ∈ lieCovariants (ρ) A χ, g.comp (C.d n) = f

variable {A B : LieSubalgebra ℂ L} {χ : Module.Dual ℂ L}

theorem not_acyclic_of_covariant {f : Module.Dual ℂ V}
    (hf : f ∈ lieCovariants π A χ) (hn : f ≠ 0) : ¬ C.Acyclic A χ := by
  intro h
  have hcov : f.comp C.p ∈ lieCovariants (ρ) A χ := by
    intro x hx v
    rw [LinearMap.comp_apply,C.intertwines,hf x hx,LinearMap.comp_apply]
  have hz : (f.comp C.p).comp (C.d 1) = 0 := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,C.p_d,map_zero,LinearMap.zero_apply]
  obtain ⟨g,_,hg⟩ := h 0 _ hcov hz
  rw [C.d_zero,LinearMap.comp_zero] at hg
  apply hn
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := C.surj v
  exact DFunLike.congr_fun hg.symm u

theorem d_covariant {f : Module.Dual ℂ P} (hf : f ∈ lieCovariants (ρ) A χ) (n : ℕ) :
    f.comp (C.d n) ∈ lieCovariants (ρ) A χ := by
  intro x hx v
  rw [LinearMap.comp_apply,C.d_intertwines,hf x hx,LinearMap.comp_apply]

theorem comp_d_d (f : Module.Dual ℂ P) (n : ℕ) : (f.comp (C.d n)).comp (C.d (n+1)) = 0 := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,C.d_d,map_zero,LinearMap.zero_apply]

variable (D : VoganLieStep A B) (χ : Module.Dual ℂ L)
local notation "T" => D.operator (ρ) χ

theorem comp_d_operator (f : Module.Dual ℂ P) (n : ℕ) :
    (f.comp (C.d n)).comp (T) = (f.comp (T)).comp (C.d n) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,D.operator_apply,map_sub,map_smul,C.d_intertwines]

variable [FiniteDimensional ℂ L] (hχ : ∀ x ∈ B, ∀ z ∈ B, χ ⁅x,z⁆ = 0)
include hχ

/-- Acyclicity of both smaller-algebra complexes implies acyclicity after
adjoining the direction. -/
theorem acyclic_step (h₀ : C.Acyclic A χ) (h₁ : C.Acyclic A (χ + D.α)) :
    C.Acyclic B (χ + D.α) := by
  intro n f hf hz
  obtain ⟨hf',hT⟩ := (D.kernel (ρ) χ).mp hf
  obtain ⟨g,hg,he⟩ := h₁ n f hf' hz
  cases n with
  | zero =>
    rw [C.d_zero,LinearMap.comp_zero] at he
    exact ⟨0,Submodule.zero_mem _,by rw [LinearMap.zero_comp,he]⟩
  | succ n =>
    have hgT : (g.comp (T)).comp (C.d (n+1)) = 0 := by
      rw [← C.comp_d_operator,he,hT]
    obtain ⟨k,hk,he'⟩ := h₀ n _ (D.derivative (ρ) χ hχ hg) hgT
    obtain ⟨l,hl,he''⟩ := D.derivative_surjective χ hχ hk
    refine ⟨g - l.comp (C.d n),(D.kernel (ρ) χ).mpr ⟨Submodule.sub_mem _ hg (C.d_covariant hl n),?_⟩,?_⟩
    · rw [LinearMap.sub_comp,C.comp_d_operator,he'',he',sub_self]
    · rw [LinearMap.sub_comp,he,C.comp_d_d,sub_zero]

/-- If the extra shifted character was absent, a nonzero class forces a
nonzero class for the larger subalgebra with the shifted character. -/
theorem not_acyclic_step (h₀ : ¬ C.Acyclic A χ) (h₁ : C.Acyclic A (χ + D.α)) :
    ¬ C.Acyclic B (χ + D.α) := by
  intro hB
  apply h₀
  intro n f hf hz
  obtain ⟨g,hg,he⟩ := D.derivative_surjective χ hχ hf
  have hc : g.comp (C.d (n+1)) ∈ lieCovariants (ρ) B (χ + D.α) := by
    refine (D.kernel (ρ) χ).mpr ⟨C.d_covariant hg _,?_⟩
    rw [C.comp_d_operator,he,hz]
  obtain ⟨k,hk,hk'⟩ := hB (n+1) _ hc (C.comp_d_d g (n+1))
  obtain ⟨hkA,hkT⟩ := (D.kernel (ρ) χ).mp hk
  obtain ⟨l,hl,hl'⟩ := h₁ n (g-k) (Submodule.sub_mem _ hg hkA) (by rw [LinearMap.sub_comp,hk',sub_self])
  refine ⟨_,D.derivative (ρ) χ hχ hl,?_⟩
  rw [← C.comp_d_operator,hl',LinearMap.sub_comp,he,hkT,sub_zero]

omit hχ

/-- A sequence of codimension-one extensions. The list retains repetitions
of characters of the quotient lines. -/
inductive Flag : LieSubalgebra ℂ L → LieSubalgebra ℂ L → List (Module.Dual ℂ L) → Prop where
  | nil (A : LieSubalgebra ℂ L) : Flag A A []
  | cons {A B E : LieSubalgebra ℂ L} {l : List (Module.Dual ℂ L)} (D : VoganLieStep A B) (tail : Flag B E l) : Flag A E (D.α :: l)

variable {l : List (Module.Dual ℂ L)}

omit [FiniteDimensional ℂ L] in
theorem Flag.le (h : Flag A B l) : A ≤ B := by
  induction h with
  | nil => exact le_rfl
  | cons D _ ih => exact D.le.trans ih

/-- All sums of sublists are tested on the smallest subalgebra. Nonvanishing
at the unshifted character propagates when every nonempty shift is absent. -/
theorem flag_transfer (h : Flag A B l) (hχ : ∀ x ∈ B, ∀ z ∈ B, χ ⁅x,z⁆ = 0)
    (hl : ∀ α ∈ l, ∀ x ∈ B, ∀ z ∈ B, α ⁅x,z⁆ = 0)
    (ha : ∀ s : List (Module.Dual ℂ L), s.Sublist l → s ≠ [] → C.Acyclic A (χ + s.sum)) :
    C.Acyclic B (χ + l.sum) ↔ C.Acyclic A χ := by
  induction h generalizing χ with
  | nil => simp
  | @cons A B E l D h ih =>
    have hα := hl D.α List.mem_cons_self
    have htail := ih (χ + D.α)
      (by intro x hx z hz; rw [LinearMap.add_apply,hχ x hx z hz,hα x hx z hz,zero_add])
      (fun β hb => hl β (List.mem_cons_of_mem _ hb))
    have hshift (s : List (Module.Dual ℂ L)) (hs : s.Sublist l) :
        C.Acyclic A (χ + s.sum + D.α) := by
      have hh := ha (D.α :: s) (hs.cons_cons _) (List.cons_ne_nil _ _)
      rw [List.sum_cons,← add_assoc,add_right_comm] at hh
      exact hh
    have hres (x : L) (hx : x ∈ B) (z : L) (hz : z ∈ B) := hχ x (h.le hx) z (h.le hz)
    have h₁ : C.Acyclic A (χ + D.α) := by
      simpa only [List.sum_nil,add_zero] using hshift [] (List.nil_sublist _)
    rw [List.sum_cons,← add_assoc,htail]
    · exact ⟨fun hb => Classical.byContradiction fun h₀ => C.not_acyclic_step D χ hres h₀ h₁ hb,
        fun h₀ => C.acyclic_step D χ hres h₀ h₁⟩
    · intro s hs hn
      rw [add_right_comm]
      apply C.acyclic_step D _ _ (ha s (hs.cons _) hn) (hshift s hs)
      intro x hx z hz
      rw [LinearMap.add_apply,hres x hx z hz,zero_add]
      clear hn
      induction s with
      | nil => exact LinearMap.zero_apply _
      | cons a s is =>
        rw [List.sum_cons,LinearMap.add_apply,hl a (List.mem_cons_of_mem _
          (hs.subset List.mem_cons_self)) _ (h.le hx) _ (h.le hz),zero_add]
        exact is (((List.Sublist.refl s).cons a).trans hs)

end Langlands.RealReductive.VoganLieResolution
