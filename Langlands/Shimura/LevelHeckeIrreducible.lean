import Langlands.Shimura.LevelHeckeAlgebra
import Langlands.Representation.Compact.CharZeroAverage
import Mathlib.RepresentationTheory.Irreducible

/-! # Simple modules of algebraic level Hecke operators -/

noncomputable section

set_option autoImplicit false

universe v w

open Langlands.Compact.CharZero
open scoped MonoidAlgebra

namespace Langlands.Shimura.LevelHecke

variable {k G : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (K : CompactOpenLevel G)

local notation "ℋ" => LevelHeckeAlgebra k K.subgroup

/-- The normalized double coset acts as translation followed by compact averaging. -/
theorem inv_card_smul_doubleCoset_apply {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hρ : IsSmooth ρ) (g : G) (v : fixedVectors ρ K.subgroup) :
    ((Fintype.card (HeckeCosets K K g) : k)⁻¹ • (doubleCoset K g : ℋ)) • v =
      fixedProjection ρ hρ K.openSubgroup K.isCompact (ρ g v) := by
  let E := fixedProjection ρ hρ K.openSubgroup K.isCompact
  have h : (doubleCoset K g : ℋ) • v = (Fintype.card (HeckeCosets K K g) : k) • E (ρ g v) := by
    rw [doubleCoset_smul]
    calc
      heckeOperator ρ K K g v = E (heckeOperator ρ K K g v : V) :=
        (fixedProjection_fixed ρ hρ K.openSubgroup K.isCompact _).symm
      _ = ∑ q : HeckeCosets K K g, E (ρ ((q.out : G) * g) v) := by
        rw [heckeOperator_apply_out, map_sum]
      _ = _ := by
        simp only [map_mul, Module.End.mul_apply, E, fixedProjection_apply_rho,
          Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hd : (Fintype.card (HeckeCosets K K g) : k) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [smul_assoc, h, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Extend the assignment to normalized double cosets linearly from group elements. -/
private def averageGroupAlgebra : k[G] →ₗ[k] ℋ :=
  (Finsupp.linearCombination k fun g : G =>
    (Fintype.card (HeckeCosets K K g) : k)⁻¹ • (doubleCoset K g : ℋ)).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem averageGroupAlgebra_smul {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hρ : IsSmooth ρ) (a : k[G]) (v : fixedVectors ρ K.subgroup) :
    averageGroupAlgebra K a • v =
      fixedProjection ρ hρ K.openSubgroup K.isCompact (ρ.asAlgebraHom a v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of]
    change (Finsupp.linearCombination k (fun h : G =>
      (Fintype.card (HeckeCosets K K h) : k)⁻¹ • (doubleCoset K h : ℋ))
      (Finsupp.single g 1)) • v = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact inv_card_smul_doubleCoset_apply K ρ hρ g v
  | add x y hx hy =>
    simp only [map_add, add_smul, LinearMap.add_apply, hx, hy]
  | smul r x hx =>
    change averageGroupAlgebra K (r • x) • v =
      fixedProjection ρ hρ K.openSubgroup K.isCompact (ρ.asAlgebraHom.toLinearMap (r • x) v)
    simp only [map_smul, smul_assoc, LinearMap.smul_apply, AlgHom.toLinearMap_apply, hx]

omit [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] K in
private theorem exists_groupAlgebra_apply_eq {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (v : V) (hv : v ≠ 0) (w : V) : ∃ a : k[G], ρ.asAlgebraHom a v = w := by
  have h : ρ.asModuleEquiv.symm v ≠ 0 := by simpa using hv
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective k[G] h
    (ρ.asModuleEquiv.symm w)
  exact ⟨a, by simpa only [LinearMap.toSpanSingleton_apply, Representation.asModuleEquiv_map_smul,
    LinearEquiv.apply_symm_apply] using congrArg ρ.asModuleEquiv ha⟩

/-- Nonzero compact open fixed vectors of an irreducible smooth representation form a simple
module over the algebraic level Hecke algebra. -/
theorem isSimpleModule_fixedVectors {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hρ : IsSmooth ρ) (hirr : Representation.IsIrreducible ρ)
    (hfix : fixedVectors ρ K.subgroup ≠ ⊥) : IsSimpleModule ℋ (fixedVectors ρ K.subgroup) := by
  have : Representation.IsIrreducible ρ := hirr
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hfix, ?_⟩
  intro v hv w
  have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨a, ha⟩ := exists_groupAlgebra_apply_eq ρ v hv' w
  refine ⟨averageGroupAlgebra K a, ?_⟩
  change averageGroupAlgebra K a • v = w
  rw [averageGroupAlgebra_smul K ρ hρ, ha, fixedProjection_fixed]

section Equivalence

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (τ : Representation k G W)
  (hρ : IsSmooth ρ) (hτ : IsSmooth τ)

local notation "P" => fixedVectors ρ K.subgroup
local notation "Q" => fixedVectors τ K.subgroup

include hρ hτ

private theorem ker_toSpanSingleton_le [Representation.IsIrreducible τ]
    (f : P →ₗ[ℋ] Q) (v : P) (hf : f v ≠ 0) :
    LinearMap.ker (LinearMap.toSpanSingleton k[G] ρ.asModule (ρ.asModuleEquiv.symm (v : V))) ≤
      LinearMap.ker (LinearMap.toSpanSingleton k[G] τ.asModule (τ.asModuleEquiv.symm (f v : W))) := by
  intro a ha
  change a • ρ.asModuleEquiv.symm (v : V) = 0 at ha
  have hzero : ρ.asAlgebraHom a v = 0 := by simpa using congrArg ρ.asModuleEquiv ha
  change a • τ.asModuleEquiv.symm (f v : W) = 0
  apply τ.asModuleEquiv.injective
  simp only [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, map_zero]
  by_contra hb
  obtain ⟨b, hb'⟩ := exists_groupAlgebra_apply_eq τ (τ.asAlgebraHom a (f v)) hb (f v)
  have h := f.map_smul (averageGroupAlgebra K (b * a)) v
  rw [averageGroupAlgebra_smul K ρ hρ, averageGroupAlgebra_smul K τ hτ] at h
  exact hf (by
    simpa only [map_mul, Module.End.mul_apply, hzero, map_zero, hb', fixedProjection_fixed]
      using h.symm)

/-- The Hecke module of nonzero compact open fixed vectors determines an irreducible
smooth representation over a characteristic-zero field. -/
theorem equiv_of_fixedVectors_equiv [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible τ] (hfix : P ≠ ⊥) (e : P ≃ₗ[ℋ] Q) :
    Nonempty (ρ.Equiv τ) := by
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hfix
  obtain ⟨v, hv⟩ := exists_ne (0 : P)
  have hev : e v ≠ 0 := fun h => hv (e.injective (h.trans e.map_zero.symm))
  let l := LinearMap.toSpanSingleton k[G] ρ.asModule (ρ.asModuleEquiv.symm (v : V))
  let r := LinearMap.toSpanSingleton k[G] τ.asModule (τ.asModuleEquiv.symm (e v : W))
  have hl : Function.Surjective l :=
    IsSimpleModule.toSpanSingleton_surjective k[G]
      (by simpa using (show (v : V) ≠ 0 from fun h => hv (Subtype.ext h)))
  have hr : Function.Surjective r :=
    IsSimpleModule.toSpanSingleton_surjective k[G]
      (by simpa using (show (e v : W) ≠ 0 from fun h => hev (Subtype.ext h)))
  have hker : LinearMap.ker l = LinearMap.ker r := by
    apply le_antisymm (ker_toSpanSingleton_le K ρ τ hρ hτ e.toLinearMap v hev)
    have hback : e.symm (e v) ≠ 0 := by simpa using hv
    simpa using ker_toSpanSingleton_le K τ ρ hτ hρ e.symm.toLinearMap (e v) hback
  let er := (l.quotKerEquivOfSurjective hl).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (r.quotKerEquivOfSurjective hr))
  let f := (Representation.IntertwiningMap.equivLinearMapAsModule ρ τ).symm er.toLinearMap
  exact ⟨f.ofBijective er.bijective⟩

end Equivalence

variable (k) in
/-- The two fixed-vector properties for irreducible smooth representations at a compact open
level over a characteristic-zero field. -/
def FixedIrreducibleLevelHeckeStatement : Prop :=
  have := ‹IsTopologicalGroup G›;
  have := ‹CharZero k›;
  (∀ {V : Type v} [AddCommGroup V] [Module k V] (ρ : Representation k G V),
    IsSmooth ρ → Representation.IsIrreducible ρ → fixedVectors ρ K.subgroup ≠ ⊥ →
      IsSimpleModule ℋ (fixedVectors ρ K.subgroup)) ∧
  ∀ {V : Type v} {W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (τ : Representation k G W),
    IsSmooth ρ → IsSmooth τ → Representation.IsIrreducible ρ → Representation.IsIrreducible τ →
    fixedVectors ρ K.subgroup ≠ ⊥ →
    (fixedVectors ρ K.subgroup ≃ₗ[ℋ] fixedVectors τ K.subgroup) → Nonempty (ρ.Equiv τ)

theorem fixedIrreducibleLevelHecke : FixedIrreducibleLevelHeckeStatement.{v, w} k K := by
  refine ⟨fun ρ => isSimpleModule_fixedVectors K ρ, ?_⟩
  intro V W _ _ _ _ ρ τ hρ hτ hρi hτi hfix e
  exact equiv_of_fixedVectors_equiv K ρ τ hρ hτ hfix e

end Langlands.Shimura.LevelHecke
