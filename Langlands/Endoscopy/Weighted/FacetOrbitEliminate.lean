import Langlands.Endoscopy.Weighted.FacetOrbitRoot
import Langlands.Endoscopy.Weighted.FacetUnipotentAbove

/-! # Elimination of positive root components over the tame field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Orbit

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalSplitCell Geometry.Building.SplitIntegralPinning
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pin" => C.p.toSplitPinning

attribute [local instance] affineBaseChange rootsFinite

local notation:max "deg" ν:max a:max => C.pairedDegree ν (D.datum.root a)

private theorem eliminate_one {X : ToralPoint D K} (hX : RegularLift P X)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) (ν : cocharacterLattice (pin).torus) (a : R) (z : R → K)
    (ha : 0 < deg ν a) (hz : ∀ b : R, deg ν b < deg ν a → z b = 0)
    (hY : ∀ σ ∈ B.tameField.fixingSubgroup, σ • C.expand (X, z) = C.expand (X, z)) :
    ∃ (g : GeometricLie.Points K C.G) (z' : R → K),
      (∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) ∧
      adjoint C.G K g (C.expand (X, z)) = C.expand (X, z') ∧
      z' a = 0 ∧ ∀ b : R, b ≠ a → deg ν b ≤ deg ν a → z' b = z b := by
  classical
  obtain ⟨w, hw, he⟩ := root_map C a
  let s := -z a / X (D.datum.root a)
  have hs : s ∈ B.tameField := by
    have h := (PositionDescent.coords_mem_of_fixed hC hY).2 a
    rw [LinearEquiv.symm_apply_apply] at h
    exact B.tameField.div_mem (B.tameField.neg_mem h) (hX.tame _)
  let g := C.atChart (fieldRootPoint w s)⁻¹
  let V := C.expand (0, z)
  have hV : V ∈ C.above (C.pairedDegree ν) (deg ν a) := by
    refine ⟨fun _ => ?_, fun b hb => ?_⟩
    · simp [V]
    · simpa only [V, LinearEquiv.symm_apply_apply] using hz b hb
  let Δ := adjoint C.G K g V - V
  have hΔ : Δ ∈ C.above (C.pairedDegree ν) (deg ν a + 1) :=
    C.adjoint_sub_mem_above ν (root_unipotent hw ν ha s) hV
  let y := (C.expand.symm Δ).2
  have hy : ∀ b : R, deg ν b ≤ deg ν a → y b = 0 := fun b hb =>
    hΔ.2 b (Int.lt_add_one_of_le hb)
  have hd : adjoint C.G K g (C.expand (X, 0)) = C.expand (X, 0) + (-z a) • C.root a := by
    unfold g
    rw [displacement hw he s X]
    rw [show s * X (D.datum.root a) = -z a from div_mul_cancel₀ _ (hX.nonzero a)]
  refine ⟨g, z + (-z a) • Pi.single a 1 + y, root_fixed hX hp hr hC hw he hs, ?_, ?_, ?_⟩
  · have hsum : C.expand (X, z) = C.expand (X, 0) + V := by
      simp [V, ← map_add, Prod.mk_add_mk]
    have hdV : adjoint C.G K g V = V + Δ := by unfold Δ; abel
    have h0 := hΔ.1 (Int.lt_add_one_of_le ha.le)
    apply C.expand.symm.injective
    rw [hsum, map_add, hd, hdV]
    simp only [map_add, map_smul, V, LinearEquiv.symm_apply_apply, Denominator.expand_symm_root]
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, h0, smul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, zero_add, y, add_assoc]
      abel
  · simp [hy a le_rfl]
  · intro b hne hb
    simp [hy b hb, Pi.single_eq_of_ne hne]

/-- Remove the support in order of increasing degree. -/
theorem eliminate {X : ToralPoint D K} (hX : RegularLift P X)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.Realizes t) (ν : cocharacterLattice (pin).torus) (S : Finset R) (z : R → K)
    (hpos : ∀ a ∈ S, 0 < deg ν a) (hle : ∀ a ∈ S, ∀ b ∉ S, deg ν b ≤ deg ν a)
    (hz : ∀ b ∉ S, z b = 0)
    (hY : ∀ σ ∈ B.tameField.fixingSubgroup, σ • C.expand (X, z) = C.expand (X, z)) :
    ∃ g : GeometricLie.Points K C.G, (∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) ∧
      adjoint C.G K g (C.expand (X, z)) = C.expand (X, 0) := by
  classical
  induction S using Finset.strongInductionOn generalizing z with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hz0 : z = 0 := funext fun b => hz b (by simp [hS])
      refine ⟨1, fun σ _ => smul_one σ, ?_⟩
      rw [hz0, map_one]
      rfl
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (fun b => deg ν b) hS
    obtain ⟨g, z', hg, he, hza, hzb⟩ := eliminate_one hX hp hr hC ν a z (hpos a ha)
      (fun b hb => hz b (fun h => hb.not_ge (hmin b h))) hY
    have hz' : ∀ b ∉ S.erase a, z' b = 0 := by
      intro b hb
      by_cases h : b = a
      · exact h.symm ▸ hza
      have hn : b ∉ S := fun hm => hb (Finset.mem_erase.mpr ⟨h, hm⟩)
      exact (hzb b h (hle a ha b hn)).trans (hz b hn)
    have hle' : ∀ c ∈ S.erase a, ∀ b ∉ S.erase a, deg ν b ≤ deg ν c := by
      intro c hc b hb
      have hc' := Finset.mem_of_mem_erase hc
      by_cases h : b = a
      · exact h.symm ▸ hmin c hc'
      exact hle c hc' b (fun hm => hb (Finset.mem_erase.mpr ⟨h, hm⟩))
    have hY' : ∀ σ ∈ B.tameField.fixingSubgroup, σ • C.expand (X, z') = C.expand (X, z') := by
      intro σ hσ
      rw [← he, PositionDescent.smul_adjoint, hg σ hσ, hY σ hσ]
    obtain ⟨g', hg', he'⟩ := ih _ (Finset.erase_ssubset ha) z'
      (fun c hc => hpos c (Finset.mem_of_mem_erase hc)) hle' hz' hY'
    refine ⟨g' * g, fun σ hσ => by rw [smul_mul', hg' σ hσ, hg σ hσ], ?_⟩
    rw [map_mul, Module.End.mul_apply, he, he']

end Langlands.Endoscopy.Weighted.Facet.Orbit
