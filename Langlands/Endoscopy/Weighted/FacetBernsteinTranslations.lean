import Langlands.Endoscopy.Weighted.FacetBernsteinUniformizer
import Langlands.Endoscopy.Weighted.FacetApartmentParabolic
import Langlands.Endoscopy.Weighted.FacetIwahoriFactors
import Langlands.Endoscopy.Weighted.FacetIwahoriTranslation
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetLeviInclusion

/-! # Translation lifts and the contracting cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.Restricts

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v₀ : ToralPoint D ℚ} {M : Chart t.minimalRoots P}
  {j : M.G ⟶ C.G} {h : t.minimalRoots ⊆ R}
  (hj : C.Restricts M h j) (ht : C.Realizes t)

include hj ht in
/-- The minimal Levi heights separate invariant directions: every minimal root vanishes
on their difference, and the restricted transport has the same character action. -/
theorem minimal_height_injective {d l : ToralPoint D ℚ} (hd : t.RationalDirection d)
    (hl : t.RationalDirection l)
    (he : ∀ χ, (d (LeviHeight.restrict M.p M.L χ) : ℝ) = (l (LeviHeight.restrict M.p M.L χ) : ℝ)) :
    d = l := by
  obtain ⟨s, hs, hm⟩ := subsystemTransportStatement ht hj
  have hdl := hd.sub hl
  apply sub_eq_zero.mp
  refine SubsystemMotion.eq_zero_of_invariant M hm _ (fun a => a.property.2 _ hdl) ?_ ?_
  · intro τ χ
    rw [hs.weight, hdl]
  · intro χ
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact_mod_cast he χ

include hj ht in
/-- A normalizer lift of a minimal Levi element acts by the translation
given by its character heights. Restrict the moved filtration to the minimal
Lie algebra, where the displacement vanishes on all roots, then apply the
subsystem bounds with the direction prescribed by the heights. -/
theorem minimal_motion {I : Set D.I} {W : Words I} {N : ℕ}
    (hB : SubsystemBoundsStatement.{i,x,y,r,u}) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (h₀ : t.Position v₀)
    (m : rationalPoints M.G) {n : t.iwahoriWeyl v₀} (hn : C.Lifts t n (rationalPoints.map j m)) :
    ∃ l, t.IsTranslation n l ∧ t.RationalDirection l ∧
      ∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ) := by
  obtain ⟨l, hl, he⟩ := hj.exists_height_direction ht m
  refine ⟨l, ?_, hl, he⟩
  intro v hv
  have hd := ht.iwahoriWeyl_displacement h₀ n.property v hv
  have hb (d X) : M.splitBound v d (M.geometricAdjoint m X) ↔ M.splitBound v d X := by
    have hz : ∀ a : t.minimalRoots, (n.val v - v) (D.datum.root a) = 0 :=
      fun a => a.property.2 _ hd
    have h := SubsystemMotion.splitBound_add_iff M (w := v) hz d (M.geometricAdjoint m X)
    rw [add_comm v, sub_add_cancel] at h
    rw [← h, ← hj.splitBound_map_iff, ← hj.splitBound_map_iff,
      Chart.targetMapLinear_geometricAdjoint]
    exact (hn v hv).bounds _ _
  apply (hn v hv).target_eq (hj.carries_add_of_height hB hp hr hw ht hl he hv hb) ht
  simpa only [sub_add_eq_sub_sub] using hd.sub hl

variable (hM : ∀ m : rationalPoints M.G, ∃ (n : t.iwahoriWeyl v₀) (l : ToralPoint D ℚ),
    C.Lifts t n (rationalPoints.map j m) ∧ t.IsTranslation n l ∧ t.RationalDirection l ∧
    ∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ))

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "π₀" => MulEquiv.symm (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F))))
  (SplitTorusValuation.uniformizerUnit F)

include hj ht hM in
/-- The inverse of the contracting element lifts the positive translation. -/
theorem uniformizer_inverse_lift {ψ : (GmF).toGrp ⟶ C.G}
    {w : D.X →ₗ[ℤ] ℤ} (hψ : C.InApartment ψ w) {d : ToralPoint D ℚ}
    (hd : t.RationalDirection d) (he : ∀ χ, d χ = (w χ : ℚ)) :
    ∃ b : t.iwahoriWeyl v₀, t.IsTranslation b d ∧ C.Lifts t b (rationalPoints.map ψ π₀)⁻¹ := by
  let m := rationalPoints.map (hj.apartmentLift hψ) π₀
  have hm : rationalPoints.map j m = rationalPoints.map ψ π₀ := by
    unfold m
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
      hj.apartmentLift_comp hψ]
  obtain ⟨b, l, ha, hb, hl, hv⟩ := hM m⁻¹
  have hld : l = d := by
    apply hj.minimal_height_injective ht hl hd
    intro χ
    rw [← hv, valuationHeight_inv, AddMonoidHom.neg_apply, he]
    unfold m
    rw [(hj.inApartment_lift hψ).valuationHeight_uniformizer, neg_neg, Rat.cast_intCast]
  subst l
  refine ⟨b, hb, ?_⟩
  rwa [map_inv, hm] at ha

variable {H : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.toGrp.X.hom]
  {a : H.toGrp ⟶ C.G}

include ht hM in
/-- A lift of a translation may be chosen in the minimal Levi. Factor the inverse
of a normalizer lift at the special point. The fixer factor does not affect the
image of that point, which already determines the translation vector. -/
theorem exists_minimal_translation (h₀ : t.Position v₀) (ha : IsMaximalSplitTorus a)
    (hs : ∀ s : Points (SeparableClosure F) H.toGrp, ∃ b, s ≫ a.hom.hom = C.point b)
    (hnorm : ∀ n : rationalPoints C.G,
      n ∈ Subgroup.normalizer ((rationalPoints.map a).range : Set (rationalPoints C.G)) →
      ∃ f ∈ C.reflectionGroup v₀, C.Fixes v₀ f ∧ ∀ s : rationalPoints H.toGrp,
        n * rationalPoints.map a s * n⁻¹ = f * rationalPoints.map a s * f⁻¹)
    (hZ : (rationalPoints.map j).range = Subgroup.centralizer
      ((rationalPoints.map a).range : Set (rationalPoints C.G)))
    (hL : ∀ n : t.iwahoriWeyl v₀, ∃ g, C.NormalizesSplitTorus g ∧ C.Lifts t n g)
    {n : t.iwahoriWeyl v₀} {l : ToralPoint D ℚ} (hn : t.IsTranslation n l) :
    ∃ m : rationalPoints M.G, t.RationalDirection l ∧
      (∀ χ, valuationHeight M.G m χ = (l (LeviHeight.restrict M.p M.L χ) : ℝ)) ∧
      C.Lifts t n (rationalPoints.map j m) := by
  obtain ⟨g, hg, hg'⟩ := hL n
  obtain ⟨f, -, hf, hz⟩ := Chart.exists_fixing_factor hnorm
    (Subgroup.inv_mem _ ((Chart.normalizesSplitTorus_iff ha hs).mp hg))
  have hgf : g * f ∈ (rationalPoints.map j).range := by
    rw [hZ, ← inv_inv (g * f), mul_inv_rev]
    exact Subgroup.inv_mem _ hz
  obtain ⟨m, hm⟩ := hgf
  obtain ⟨a', d, hm', ha', hd, hv⟩ := hM m
  have hact (v) (h : t.Position v) : C.Carries v (v + d) (rationalPoints.map j m) := by
    rw [← ha' _ h]
    exact hm' v h
  have he : C.Carries v₀ (n.val v₀) (rationalPoints.map j m) := by
    rw [hm]
    exact (Chart.carries_self_iff.mpr hf).trans (hg' v₀ h₀)
  have he' : n.val v₀ = v₀ + d := by
    apply he.target_eq (hact _ h₀) ht
    simpa only [sub_add_eq_sub_sub] using
      (ht.iwahoriWeyl_displacement h₀ n.property v₀ h₀).sub hd
  rw [hn v₀ h₀] at he'
  have hld := add_left_cancel he'
  subst d
  refine ⟨m, hd, hv, fun v h => ?_⟩
  rw [hn v h]
  exact hact v h

end Langlands.Endoscopy.Weighted.Facet.Chart.Restricts
