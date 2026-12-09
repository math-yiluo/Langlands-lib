import Langlands.Algebra.EnvelopingModuleFiltration
import Langlands.Algebra.FilteredModuleSymbols
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # The symmetric algebra action on a filtered enveloping module -/

open Function Langlands.Algebra
open scoped DirectSum IsMulCommutative

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

variable {k L V : Type*} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (ρ : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k V) (W : Submodule k V)

local notation "F" => moduleFiltration L ρ W
local notation "P" => FilteredModule.Graded F
local notation "ι" => UniversalEnvelopingAlgebra.ι k (L := L)
local notation "S" => SymmetricAlgebra k L

private theorem generator_raises (x : L) (n : ℕ) (v : V) (hv : v ∈ F n) :
    ρ (ι x) v ∈ F (n + 1) := by
  have hx : ι x ∈ degreeFiltration k L 1 := by
    rw [degreeFiltration_one]
    exact generator_mem_degreeOne k L x
  have h := action_moduleFiltration_le (L := L) ρ W hx hv
  exact (Nat.add_comm 1 n) ▸ h

/-- A Lie generator acts on the associated graded module by its degree-one symbol. -/
def moduleLieSymbol :
    L →ₗ[k] Module.End k P where
  toFun x := FilteredModule.succSymbol F (moduleFiltration_mono (L := L) ρ W)
    (ρ (ι x)) (generator_raises ρ W x)
  map_add' x y := by
    apply FilteredModule.linearMap_ext F (N := P)
    intro n v
    simp only [LinearMap.add_apply, FilteredModule.succSymbol_of]
    rw [← map_add (FilteredModule.of F (n + 1))]
    congr 1
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply FilteredModule.linearMap_ext F (N := P)
    intro n v
    simp only [RingHom.id_apply, LinearMap.smul_apply, FilteredModule.succSymbol_of]
    rw [← map_smul (FilteredModule.of F (n + 1))]
    congr 1
    apply Subtype.ext
    simp

@[simp]
theorem moduleLieSymbol_of (x : L) (n : ℕ) (v : F n) :
    moduleLieSymbol (L := L) ρ W x (FilteredModule.of F n v) =
      FilteredModule.of F (n + 1) ⟨ρ (ι x) v, generator_raises ρ W x n v v.property⟩ :=
  FilteredModule.succSymbol_of F (moduleFiltration_mono (L := L) ρ W) (ρ (ι x))
    (generator_raises ρ W x) n v

theorem moduleLieSymbol_commute (x y : L) :
    Commute (moduleLieSymbol (L := L) ρ W x) (moduleLieSymbol (L := L) ρ W y) := by
  refine FilteredModule.commute_succ_symbols F (moduleFiltration_mono (L := L) ρ W)
    (ρ (ι x)) (ρ (ι y)) (generator_raises ρ W x) (generator_raises ρ W y) ?_
  intro n v hv
  have h := generator_raises ρ W ⁅x, y⁆ n v hv
  simpa only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul,
    LinearMap.sub_apply, Module.End.mul_apply] using h

private def symbolAlgebra : Subalgebra k (Module.End k P) :=
  Algebra.adjoin k (Set.range (moduleLieSymbol (L := L) ρ W))

private instance symbolAlgebra_commutative : IsMulCommutative (symbolAlgebra ρ W) :=
  Algebra.isMulCommutative_adjoin k <| by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact moduleLieSymbol_commute ρ W x y

/-- The commuting symbols induce a symmetric algebra action on the associated graded. -/
def moduleSymmetricAction : S →ₐ[k] Module.End k P :=
  (symbolAlgebra ρ W).val.comp (SymmetricAlgebra.lift
    ((moduleLieSymbol (L := L) ρ W).codRestrict (symbolAlgebra ρ W).toSubmodule
      fun x ↦ Algebra.subset_adjoin ⟨x, rfl⟩))

@[simp]
theorem moduleSymmetricAction_ι (x : L) :
    moduleSymmetricAction (L := L) ρ W (SymmetricAlgebra.ι k L x) =
      moduleLieSymbol (L := L) ρ W x := by
  unfold moduleSymmetricAction
  rw [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

/-- The module structure induced by the symmetric algebra action. -/
abbrev moduleSymmetricModule : Module S P :=
  Module.compHom P (moduleSymmetricAction (L := L) ρ W).toRingHom

theorem isScalarTower_moduleSymmetricModule :
    letI : Module S P := moduleSymmetricModule (L := L) ρ W
    IsScalarTower k S P :=
  letI : Module S P := moduleSymmetricModule (L := L) ρ W
  ⟨fun c a v ↦ by
    change moduleSymmetricAction (L := L) ρ W (c • a) v =
      c • moduleSymmetricAction (L := L) ρ W a v
    rw [map_smul, LinearMap.smul_apply]⟩

private theorem moduleFiltration_succ_le (n : ℕ) {D : Submodule k V}
    (hprev : F n ≤ D) (hgen : ∀ (x : L) (v : V), v ∈ F n → ρ (ι x) v ∈ D) :
    F (n + 1) ≤ D := by
  rw [moduleFiltration_eq_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, w, hw, rfl⟩
  have ha' : a ∈ degreeOne k L * degreeFiltration k L n := by
    rwa [← degreeFiltration_one, degreeFiltration_mul, Nat.add_comm 1 n]
  refine Submodule.mul_induction_on (C := fun a ↦ ρ a w ∈ D) ha' ?_ ?_
  · intro a ha b hb
    have hv : ρ b w ∈ F n := action_mem_moduleFiltration (L := L) ρ W hb hw
    obtain ⟨q, hq, l, hl, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    obtain ⟨x, hx⟩ := hl
    change ι x = l at hx
    subst l
    change ρ ((algebraMap k _ c + ι x) * b) w ∈ D
    rw [add_mul, map_add, LinearMap.add_apply, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, ρ.commutes]
    exact D.add_mem (D.smul_mem c (hprev hv)) (hgen x _ hv)
  · intro a b ha hb
    simpa only [map_add, LinearMap.add_apply] using D.add_mem ha hb

/-- The associated graded is generated over the symmetric algebra by its degree-zero piece. -/
theorem span_degreeZero :
    letI : Module S P := moduleSymmetricModule (L := L) ρ W
    Submodule.span S (Set.range (FilteredModule.of F 0)) = ⊤ := by
  let : Module S P := moduleSymmetricModule (L := L) ρ W
  let : IsScalarTower k S P := isScalarTower_moduleSymmetricModule (L := L) ρ W
  let U := Submodule.span S (Set.range (FilteredModule.of F 0))
  have h (n : ℕ) (v : F n) : FilteredModule.of F n v ∈ U := by
    induction n with
    | zero => exact Submodule.subset_span (Set.mem_range_self v)
    | succ n ih =>
      let D := ((U.restrictScalars k).comap (FilteredModule.of F (n + 1))).map
        (F (n + 1)).subtype
      have hprev : F n ≤ D := by
        intro v hv
        let w : F (n + 1) := ⟨v, moduleFiltration_mono (L := L) ρ W (Nat.le_succ n) hv⟩
        refine ⟨w, ?_, rfl⟩
        change FilteredModule.of F (n + 1) w ∈ U
        rw [(FilteredModule.of_eq_zero F w).mpr hv]
        exact U.zero_mem
      have hgen (x : L) (w : V) (hw : w ∈ F n) : ρ (ι x) w ∈ D := by
        let y : F n := ⟨w, hw⟩
        refine ⟨⟨ρ (ι x) w, generator_raises ρ W x n w hw⟩, ?_, rfl⟩
        have hs := U.smul_mem (SymmetricAlgebra.ι k L x) (ih y)
        change moduleSymmetricAction (L := L) ρ W (SymmetricAlgebra.ι k L x)
          (FilteredModule.of F n y) ∈ U at hs
        rw [moduleSymmetricAction_ι, moduleLieSymbol_of] at hs
        exact hs
      obtain ⟨w, hw, he⟩ := moduleFiltration_succ_le ρ W n hprev hgen v.property
      have hwv : w = v := Subtype.ext he
      change FilteredModule.of F (n + 1) w ∈ U at hw
      simpa only [hwv] using hw
  have hU (x : P) : x ∈ U := by
    induction x using DirectSum.induction_on with
    | zero => exact U.zero_mem
    | of n q =>
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective ((FilteredModule.previous F n).comap (F n).subtype) q
      exact h n v
    | add x y hx hy => exact U.add_mem hx hy
  exact top_unique fun x _ ↦ hU x

theorem finite_moduleSymmetricModule [Module.Finite k W] :
    letI : Module S P := moduleSymmetricModule (L := L) ρ W
    Module.Finite S P := by
  let : Module S P := moduleSymmetricModule (L := L) ρ W
  let : IsScalarTower k S P := isScalarTower_moduleSymmetricModule (L := L) ρ W
  let : Module.Finite k (F 0) := (moduleFiltration_zero (L := L) ρ W).symm ▸
    (inferInstance : Module.Finite k W)
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := k) (M := F 0)
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr
    ⟨Set.range (FilteredModule.of F 0 ∘ b), Set.finite_range _, ?_⟩)
  rw [← span_degreeZero (L := L) ρ W]
  apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  have hv : v ∈ Submodule.span k (Set.range b) := by rw [hb]; trivial
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact ((Submodule.span S (Set.range (FilteredModule.of F 0 ∘ b))).restrictScalars k).smul_mem c hx

end Langlands.Algebra.UniversalEnveloping
