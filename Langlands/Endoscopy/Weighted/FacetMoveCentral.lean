import Langlands.Endoscopy.Weighted.FacetChartHeightProof
import Langlands.Endoscopy.Weighted.FacetNormalization
import Langlands.Endoscopy.Weighted.NestedParabolicProof

/-! # Character constraints on a central change of position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Ngo.Nonstandard Langlands.LinearAlgebra.RationalSpan
open scoped ValuativeRel CategoryTheory.MonObj TensorProduct

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 100000

namespace OriginMove

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k}

local notation "K" => SeparableClosure F

/-- A transport-invariant central displacement is detected by the rational
characters of any realizing chart. -/
theorem central_eq_zero (ht : C.Realizes t) (v : ToralPoint D ℚ)
    (hi : ∀ τ χ, v (t.weight τ χ) = v χ)
    (hr : ∀ a : R, v (D.datum.root a) = 0)
    (hc : ∀ χ, v (LeviHeight.restrict C.p C.L χ) = 0) : v = 0 := by
  let φ : D.XQ →ₗ[ℚ] ℝ :=
    LinearMap.liftBaseChange ℚ ((Rat.castHom ℝ).toAddMonoidHom.toIntLinearMap ∘ₗ v)
  have hφ (χ : D.X) : φ (ratMap D.X χ) = (v χ : ℝ) := by
    simp [φ, ratMap]
  have hroot (a : D.I) (ha : a ∈ R) : φ (ratMap D.X (D.datum.root a)) = 0 := by
    rw [hφ, hr ⟨a, ha⟩, Rat.cast_zero]
  have hchar (χ : rationalCharacters C.G) :
      φ (ratMap D.X (LeviHeight.restrict C.p C.L χ)) = 0 := by
    rw [hφ, hc, Rat.cast_zero]
  have hinv := ChartHeight.pinned_invariant C ht φ hroot (by
    intro τ z
    induction z using TensorProduct.inductionOn with
    | tmul a x => simp [φ, hi τ]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add])
  have hT : IsTorus C.p.torus.toGrp := LeviHeightProof.isTorus_torus C.p
  have : IsAffine C.p.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  have : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  have : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hinc : IsClosedSubgroup C.p.inclusion :=
    IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) C.p.isMaximalTorus.2.1
  have : LocallyOfFiniteType C.p.torus.toGrp.X.hom := by
    have : IsClosedImmersion C.p.inclusion.hom.hom.left := hinc
    rw [← Over.w C.p.inclusion.hom.hom]
    infer_instance
  obtain ⟨S₀, i, hi₀⟩ := exists_largestSplitSubtorus C.p.torus
  have hz := ChartHeight.functional_eq_zero C (Additive.ofMul i) hi₀ φ hroot hchar
    (ChartHeight.eq_zero_of_pinnedInvariant C (Additive.ofMul i) hi₀ φ hinv)
  apply LinearMap.ext
  intro χ
  have e := hφ χ
  rw [hz, LinearMap.zero_apply] at e
  exact_mod_cast e.symm

/-- A central displacement vanishing on rational characters also vanishes on
every transport-fixed weight. The displacement itself need not be fixed. -/
theorem central_apply_fixed (ht : C.Realizes t) (v : ToralPoint D ℚ)
    (hr : ∀ a : R, v (D.datum.root a) = 0)
    (hc : ∀ χ, v (LeviHeight.restrict C.p C.L χ) = 0)
    (χ : D.X) (hχ : ∀ τ, t.weight τ χ = χ) : v χ = 0 := by
  classical
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let _ := Fintype.ofFinite H
  let m : ToralPoint D ℚ := ∑ g : H, v.comp g.val.toLinearMap
  have hm (x : D.X) : m x = ∑ g : H, v (g.val x) := by
    simp [m, LinearMap.sum_apply]
  have hpre (g : H) : g.val ∈ Set.range t.weight := hH ▸ g.property
  have he (x : D.X) (hx : ∀ τ, t.weight τ x = x) :
      m x = (Fintype.card H : ℚ) * v x := by
    have h (g : H) : g.val x = x := by
      obtain ⟨τ, hτ⟩ := hpre g
      rw [← hτ, hx]
    rw [hm]
    simp [h, nsmul_eq_mul]
  have hm0 : m = 0 := by
    apply central_eq_zero ht
    · intro τ x
      let g : H := ⟨t.weight τ, show t.weight τ ∈ (H : Set _) by rw [hH]; exact ⟨τ, rfl⟩⟩
      rw [hm, hm]
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
    · intro a
      rw [hm]
      apply Finset.sum_eq_zero
      intro g _
      obtain ⟨τ, hτ⟩ := hpre g
      rw [← hτ, t.root, hr]
    · intro ψ
      rw [he _ (Chart.Restricts.weight_restrict ht (Chart.Restricts.refl C) ψ), hc, mul_zero]
  have e := he χ hχ
  rw [hm0, LinearMap.zero_apply] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

/-- Paired charts impose the same rational-character constraints on changes
of position that preserve every root value. -/
theorem central_transfer {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
    {Q : TameGrading B'} {E : Chart R Q} (ht : C.Realizes t) (ht' : E.Realizes t)
    {v w : ToralPoint D ℚ} (hr : ∀ a : R, v (D.datum.root a) = w (D.datum.root a))
    (hc : ∀ χ, v (LeviHeight.restrict C.p C.L χ) = w (LeviHeight.restrict C.p C.L χ))
    (χ : rationalCharacters E.G) :
    v (LeviHeight.restrict E.p E.L χ) = w (LeviHeight.restrict E.p E.L χ) := by
  apply sub_eq_zero.mp
  exact central_apply_fixed ht (v - w) (fun a => sub_eq_zero.mpr (hr a))
    (fun ψ => sub_eq_zero.mpr (hc ψ)) _ (Chart.Restricts.weight_restrict ht' (Chart.Restricts.refl E) χ)

end OriginMove
end Langlands.Endoscopy.Weighted.Facet
