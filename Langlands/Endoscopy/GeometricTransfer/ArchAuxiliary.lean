import Langlands.Endoscopy.GeometricTransfer.ArchQuotients

/-! # Smooth test functions under a change of auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
open Langlands.Analysis Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer Transfer.Archimedean Weighted.OrbitalGerm
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {H J K L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine L.X.left]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType L.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {κ : K ≅ K} {ψ : L ≅ L} {E : Auxiliary θ φ} {B : Auxiliary κ ψ}
  (S : StableData E) (D : StableData B)
  (W V : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints L)]

/-- A multiplier on the fibre product, with smooth local lifts in both directions.
Only the values of `weight` on pairs with matching projections are used. -/
structure Glue where
  base : rationalPoints H ≃ₜ rationalPoints K
  weight : rationalPoints J → rationalPoints L → ℂˣ
  first : ∀ p q, base (E.project p) = B.project q → ∀ c,
    weight (E.includeCenter c * p) q = S.χ c * weight p q
  second : ∀ p q, base (E.project p) = B.project q → ∀ c,
    weight p (B.includeCenter c * q) = (D.χ c)⁻¹ * weight p q
  forward : ∀ q, ∃ s : rationalPoints L → rationalPoints J,
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ s q ∧
    (∀ᶠ y in 𝓝 q, base (E.project (s y)) = B.project y) ∧
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (fun y => (weight (s y) y : ℂ)) q
  backward : ∀ p, ∃ t : rationalPoints J → rationalPoints L,
    ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, V) ∞ t p ∧
    (∀ᶠ x in 𝓝 p, base (E.project x) = B.project (t x)) ∧
    ContMDiffAt 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun x => ((weight x (t x))⁻¹ : ℂˣ).val) p

namespace Glue
variable {S D W V} (A : Glue S D W V)

def symm : Glue D S V W where
  base := A.base.symm
  weight q p := (A.weight p q)⁻¹
  first q p h c := by
    rw [A.second p q (A.base.symm_apply_eq.mp h).symm c, mul_inv, inv_inv]
  second q p h c := by
    rw [A.first p q (A.base.symm_apply_eq.mp h).symm c, mul_inv]
  forward p := by
    obtain ⟨t, ht, he, hw⟩ := A.backward p
    exact ⟨t, ht, he.mono fun x hx => A.base.symm_apply_eq.mpr hx.symm, hw⟩
  backward q := by
    obtain ⟨s, hs, he, hw⟩ := A.forward q
    refine ⟨s, hs, he.mono fun y hy => A.base.symm_apply_eq.mpr hy.symm, ?_⟩
    simpa only [inv_inv] using hw

private def lift (q : rationalPoints L) : rationalPoints J := E.lift (A.base.symm (B.project q))

private theorem lift_eq (q : rationalPoints L) : A.base (E.project (A.lift q)) = B.project q := by
  rw [lift, E.project_lift, Homeomorph.apply_symm_apply]

/-- Pointwise construction by a set-theoretic lift. -/
def value (f : (aux S W).tests) (q : rationalPoints L) : ℂ :=
  (A.weight (A.lift q) q : ℂ) * f.val (A.lift q)

theorem value_eq (f : (aux S W).tests) {p : rationalPoints J} {q : rationalPoints L}
    (h : A.base (E.project p) = B.project q) :
    A.value f q = (A.weight p q : ℂ) * f.val p := by
  have hm : A.lift q * p⁻¹ ∈ E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, A.base.injective ((A.lift_eq q).trans h.symm),
      mul_inv_cancel]
  rw [E.project_ker] at hm
  obtain ⟨c, hc⟩ := hm
  have he : A.lift q = E.includeCenter c * p := by rw [hc, inv_mul_cancel_right]
  rw [value, he, A.first p q h c, Units.val_mul, f.property.2.2, mul_mul_mul_comm,
    mul_inv_cancel₀ (S.χ c).ne_zero, one_mul]

theorem smooth (f : (aux S W).tests) : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (A.value f) := by
  intro q
  obtain ⟨s, hs, he, hw⟩ := A.forward q
  have hm : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ × ℂ => z.1 * z.2) :=
    contDiff_mul.contMDiff
  apply ((hm _).comp q (hw.prodMk_space (((aux S W).smooth f (s q)).comp q hs))).congr_of_eventuallyEq
  exact he.mono fun y hy => A.value_eq f hy

variable [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]

omit [LocallyOfFiniteType K.X.hom] in
theorem support_subset (f : (aux S W).tests) :
    B.project '' tsupport (A.value f) ⊆ A.base '' (E.project '' tsupport f.val) := by
  let : T2Space (rationalPoints K) := rationalPoint_t2Space F K
  apply Set.image_subset_iff.mpr
  refine closure_minimal ?_ (((aux_compactImage S W f).image A.base.continuous).isClosed.preimage
    B.continuous_project)
  intro q hq
  have hf : f.val (A.lift q) ≠ 0 := fun hz => hq (by rw [value, hz, mul_zero])
  exact ⟨_, ⟨A.lift q, subset_tsupport _ hf, rfl⟩, A.lift_eq q⟩

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom] in
theorem central (f : (aux S W).tests) (c : rationalPoints B.C.toGrp) (q : rationalPoints L) :
    A.value f (B.includeCenter c * q) = (D.χ c : ℂ)⁻¹ * A.value f q := by
  have he : B.project (B.includeCenter c) = 1 := by
    rw [← MonoidHom.mem_ker, B.project_ker]
    exact ⟨c, rfl⟩
  have hq : A.base (E.project (A.lift q)) = B.project (B.includeCenter c * q) := by
    rw [map_mul, he, one_mul, A.lift_eq]
  rw [A.value_eq f hq, A.second _ _ (A.lift_eq q), Units.val_mul, Units.val_inv_eq_inv_val,
    mul_assoc, value]

def map : (aux S W).tests →ₗ[ℂ] (aux D V).tests where
  toFun f := ⟨A.value f, A.smooth f,
    ⟨⟨_, (aux_compactImage S W f).image A.base.continuous⟩,
      Set.image_subset_iff.mp (A.support_subset f)⟩, A.central f⟩
  map_add' f g := by
    apply Subtype.ext
    funext q
    exact mul_add _ _ _
  map_smul' a f := by
    apply Subtype.ext
    funext q
    exact mul_left_comm _ a _

omit [LocallyOfFiniteType K.X.hom] in
theorem map_apply (f : (aux S W).tests) {p : rationalPoints J} {q : rationalPoints L}
    (h : A.base (E.project p) = B.project q) :
    (A.map f).val q = (A.weight p q : ℂ) * f.val p := A.value_eq f h

theorem left (f : (aux S W).tests) : A.symm.map (A.map f) = f := by
  apply Subtype.ext
  funext p
  have h := A.symm.lift_eq p
  rw [A.symm.map_apply _ h, A.map_apply f (A.base.symm_apply_eq.mp h).symm]
  change ((A.weight p (A.symm.lift p))⁻¹ : ℂˣ).val * (_ * _) = _
  rw [← mul_assoc, Units.inv_mul, one_mul]

theorem right (g : (aux D V).tests) : A.map (A.symm.map g) = g := by
  apply Subtype.ext
  funext q
  have h := A.lift_eq q
  rw [A.map_apply _ h, A.symm.map_apply g (A.base.symm_apply_eq.mpr h.symm)]
  change (A.weight (A.lift q) q : ℂ) * (((A.weight (A.lift q) q)⁻¹ : ℂˣ).val * _) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Weighted change of smooth tests, compactly supported modulo the two kernels. -/
def tests : (aux S W).tests ≃ₗ[ℂ] (aux D V).tests where
  __ := A.map
  invFun := A.symm.map
  left_inv := A.left
  right_inv := A.right

theorem tests_apply (f : (aux S W).tests) {p : rationalPoints J} {q : rationalPoints L}
    (h : A.base (E.project p) = B.project q) :
    (A.tests f).val q = (A.weight p q : ℂ) * f.val p := A.map_apply f h

theorem support (f : (aux S W).tests) :
    B.project '' tsupport (A.tests f).val = A.base '' (E.project '' tsupport f.val) := by
  refine Set.Subset.antisymm (A.support_subset f) ?_
  have h : E.project '' tsupport (A.symm.map (A.map f)).val ⊆
      A.base.symm '' (B.project '' tsupport (A.map f).val) := A.symm.support_subset (A.map f)
  rw [A.left] at h
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := h hp
  rw [Homeomorph.apply_symm_apply]
  exact hq

/-- The pointwise cocycle law on the triple fibre product gives composition on tests. -/
theorem tests_comp {M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [IsAffine N.X.left] [LocallyOfFiniteType M.X.hom]
    [LocallyOfFiniteType N.X.hom] {tm : M ≅ M} {tn : N ≅ N} {C : Auxiliary tm tn}
    {Z : StableData C} {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [ChartedSpace U (rationalPoints N)] (A' : Glue D Z V U) (A'' : Glue S Z W U)
    (hb : ∀ x, A''.base x = A'.base (A.base x))
    (hw : ∀ p q r, A.base (E.project p) = B.project q → A'.base (B.project q) = C.project r →
      A''.weight p r = A'.weight q r * A.weight p q) (f : (aux S W).tests) :
    A''.tests f = A'.tests (A.tests f) := by
  apply Subtype.ext
  funext r
  have hq := A'.lift_eq r
  have hp := A.lift_eq (A'.lift r)
  have he : A''.base (E.project (A.lift (A'.lift r))) = C.project r := by rw [hb, hp, hq]
  rw [A''.tests_apply f he, A'.tests_apply _ hq, A.tests_apply _ hp, hw _ _ _ hp hq,
    Units.val_mul, mul_assoc]

theorem tests_scalar (A' : Glue S D W V) (z : ℂˣ) (hb : A'.base = A.base)
    (hw : ∀ p q, A.base (E.project p) = B.project q → A'.weight p q = z * A.weight p q)
    (f : (aux S W).tests) : A'.tests f = (z : ℂ) • A.tests f := by
  apply Subtype.ext
  funext q
  have he := A.lift_eq q
  have he' : A'.base (E.project (A.lift q)) = B.project q := by rw [hb, he]
  change (A'.tests f).val q = (z : ℂ) * (A.tests f).val q
  rw [A'.tests_apply f he', A.tests_apply f he, hw _ _ he, Units.val_mul, mul_assoc]

end Glue
end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals
