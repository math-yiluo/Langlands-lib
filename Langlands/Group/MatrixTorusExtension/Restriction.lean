import Langlands.Group.MatrixTorusExtension.Chart
import Langlands.GroupScheme.Torus.WeylImageFinite

/-! # Character restriction and actions of normalizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Parameter Langlands.GroupScheme
open Langlands.Stabilization.Elliptic.DualRealization
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Group.MatrixTorusExtension

open DiagonalTorusLie

variable {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y}

theorem Compatible.normalizes (hj : IsChart H j) {w : ComplexGL n} {w₁ : ComplexGL n₁}
    (hw : w ∈ H) (hc : Compatible j j₁ f w w₁) : w ∈ Subgroup.normalizer (j.range : Set _) := by
  have hfw (x) (hx : x ∈ j.range) : w * x * w⁻¹ ∈ j.range := by
    obtain ⟨z,rfl⟩ := hx
    obtain ⟨z',h,_⟩ := hc z
    exact ⟨z',h.symm⟩
  refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨hfw x, fun hx => ?_⟩
  rw [← hj.2.2.2.2.2.2]
  refine ⟨?_,Subgroup.mem_centralizer_iff.mpr fun t ht => ?_⟩
  · have h := H.mul_mem (H.mul_mem (H.inv_mem hw) (hj.2.2.2.2.1 hx)) hw
    rw [show w⁻¹ * (w * x * w⁻¹) * w = x by group] at h
    exact h
  · have h := (show w * x * w⁻¹ ∈ Subgroup.centralizer (j.range : Set _) by
      exact (show w * x * w⁻¹ ∈ H ⊓ Subgroup.centralizer (j.range : Set _) by
        rw [hj.2.2.2.2.2.2]; exact hx).2)
    apply (MulAut.conj w).injective
    rw [map_mul,map_mul]
    exact Subgroup.mem_centralizer_iff.mp h _ (hfw _ ht)

namespace Model

variable (A : Model H j) (B : Model H₁ j₁)

instance affine : IsAffineHom A.G.X.hom := A.hG.isAffineHom
instance torusClosed : IsClosedImmersion A.i.hom.hom.left := A.hi.2.1
instance repClosed : IsClosedImmersion A.ρ.hom.hom.left := A.hρ
instance repMono : Mono A.ρ.hom.hom := Over.mono_of_mono_left _

def restrict (f : Y₁ →ₗ[ℤ] Y) : characterLattice B.S →ₗ[ℤ] characterLattice A.S :=
  A.X.toLinearMap.comp (f.comp B.X.symm.toLinearMap)

theorem restrict_surjective (hf : Function.Surjective f) : Function.Surjective (A.restrict B f) :=
  A.X.surjective.comp (hf.comp B.X.symm.surjective)

theorem restrict_roots (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y}) :
    Set.BijOn (A.restrict B f) (GroupScheme.roots B.i) (GroupScheme.roots A.i) := by
  have h1 : Set.BijOn B.X.symm (GroupScheme.roots B.i) {y | IsCurveRoot H₁ j₁ y} := by
    refine ⟨fun x hx => (B.hroot _).mpr ?_,B.X.symm.injective.injOn,fun y hy => ?_⟩
    · rwa [LinearEquiv.apply_symm_apply]
    · exact ⟨_,(B.hroot y).mp hy,B.X.symm_apply_apply y⟩
  have h2 : Set.BijOn A.X {y | IsCurveRoot H j y} (GroupScheme.roots A.i) := by
    refine ⟨fun y hy => (A.hroot y).mp hy,A.X.injective.injOn,fun y hy => ?_⟩
    obtain ⟨x,rfl⟩ := A.X.surjective y
    exact ⟨_,(A.hroot _).mpr hy,rfl⟩
  exact h2.comp (hr.comp h1)

theorem intertwine (hj : IsChart H j)
    (hn : ∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) (u : normalizerPoints B.i) :
    ∃ v : normalizerPoints A.i, ∀ x, A.restrict B f (weylAction B.i u x) =
      weylAction A.i v (A.restrict B f x) := by
  have hu : B.ρ.rationalMatrix (u⁻¹).val ∈ H₁ := B.hrange.le ⟨_,rfl⟩
  obtain ⟨w,hw,hc⟩ := hn _ hu ((B.hn _).mp (u⁻¹).property)
  have hw' := hc.normalizes hj hw
  rw [← A.hrange] at hw
  obtain ⟨a,rfl⟩ := hw
  let v : normalizerPoints A.i := ⟨a,(A.hn _).mpr hw'⟩
  refine ⟨v⁻¹,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := B.X.surjective x
  apply A.X.symm.injective
  change A.X.symm (A.X (f (B.X.symm (weylAction B.i u (B.X y))))) =
    A.X.symm (weylAction A.i v⁻¹ (A.X (f (B.X.symm (B.X y)))))
  rw [A.X.symm_apply_apply,B.X.symm_apply_apply]
  apply eq_of_forall_char
  intro z
  obtain ⟨z',h,h'⟩ := hc z
  let k := fun t : Dual Y => t.comp f.toAddMonoidHom.toMultiplicative
  have h₁ : B.ρ.rationalMatrix u.val * j₁ (k z') = j₁ (k z) * B.ρ.rationalMatrix u.val := by
    change B.ρ.rationalMatrix (u.val⁻¹) * j₁ (k z) * (B.ρ.rationalMatrix (u.val⁻¹))⁻¹ = j₁ (k z') at h'
    rw [map_inv,inv_inv] at h'
    rw [← h',← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  have h₂ : A.ρ.rationalMatrix (v⁻¹).val * j z' = j z * A.ρ.rationalMatrix (v⁻¹).val := by
    change A.ρ.rationalMatrix a⁻¹ * j z' = j z * A.ρ.rationalMatrix a⁻¹
    rw [map_inv,← h,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
  exact (B.action u y (k z) (k z') h₁).trans (A.action v⁻¹ (f y) z z' h₂).symm


instance free [Module.Free ℤ Y] : Module.Free ℤ (characterLattice A.S) := Module.Free.of_equiv A.X
instance finite [Module.Finite ℤ Y] : Module.Finite ℤ (characterLattice A.S) := Module.Finite.equiv A.X
instance smooth : Smooth A.G.X.hom := A.hG.smooth

end Model

/-- An integral sum of conjugates of a projection onto a pointwise fixed kernel. -/
theorem average {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    (p : M →ₗ[ℤ] N) (hp : Function.Surjective p) (W : Subgroup (M ≃ₗ[ℤ] M)) [Fintype W]
    (hfix : ∀ w ∈ W, ∀ x ∈ LinearMap.ker p, w x = x) :
    ∃ (r : M →ₗ[ℤ] LinearMap.ker p) (d : ℤ), d ≠ 0 ∧
      (∀ x : LinearMap.ker p, r x = d • x) ∧ ∀ w ∈ W, ∀ x, r (w x) = r x := by
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let q : M →ₗ[ℤ] LinearMap.ker p := (LinearMap.id - s.comp p).codRestrict _ fun x => by
    change p (x - s (p x)) = 0
    rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self]
  have hq (x : LinearMap.ker p) : q x = x := by
    apply Subtype.ext
    change x.val - s (p x) = x.val
    rw [show p x = 0 from x.property,map_zero,sub_zero]
  let r := ∑ w : W, q.comp w.val.toLinearMap
  have hr (x) : r x = ∑ w : W, q (w.val x) := by unfold r; rw [LinearMap.sum_apply]; rfl
  refine ⟨r,Fintype.card W,Int.natCast_ne_zero.mpr Fintype.card_ne_zero,fun x => ?_,fun w hw x => ?_⟩
  · rw [hr]
    have h (w : W) := hfix _ w.property _ x.property
    simp only [h,hq,Finset.sum_const,Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  · rw [hr,hr]
    exact Equiv.sum_comp (Equiv.mulRight (⟨w,hw⟩ : W)) (fun a : W => q (a.val x))

namespace Model

variable (A : Model H j) (B : Model H₁ j₁) [Module.Free ℤ Y] [Module.Free ℤ Y₁]

theorem projection (hj : IsChart H j) (hf : Function.Surjective f)
    (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y})
    (hn : ∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) :
    ∃ (r : characterLattice B.S →ₗ[ℤ] LinearMap.ker (A.restrict B f)) (d : ℤ), d ≠ 0 ∧
      (∀ x : LinearMap.ker (A.restrict B f), r x = d • x) ∧
      (∀ u : normalizerPoints B.i, ∀ x, r (weylAction B.i u x) = r x) ∧
      ∀ α ∈ GroupScheme.roots B.i, r α = 0 := by
  obtain ⟨J,hJ,P,hP,_⟩ := rootDatumExistenceIndependent ℂ _ B.hG _ B.hS _ B.hi
  have hw := (GroupScheme.weylGroup ℂ _ B.hG _ B.hS _ B.hi J P hP).1
  let p := A.restrict B f
  have href (a : J) : P.reflection a ∈ weylImage B.i := by
    rw [hw]
    exact ⟨_,P.reflection_mem_weylGroup a,RootPairing.Equiv.reflection_weightEquiv P a⟩
  have hfix : ∀ w ∈ weylImage B.i, ∀ x ∈ LinearMap.ker p, w x = x := by
    rw [hw]
    rintro _ ⟨w,hw',rfl⟩ x hx
    refine RootPairing.weylGroup.induction P
      (pred := fun g _ => (RootPairing.Equiv.weightHom P g) x = x) ?_ rfl ?_ hw'
    · intro a
      change (RootPairing.Equiv.reflection P a).weightEquiv x = x
      rw [RootPairing.Equiv.reflection_weightEquiv]
      obtain ⟨u,hu⟩ := href a
      obtain ⟨v,hv⟩ := A.intertwine B hj hn u
      have hz : p (P.reflection a x) = 0 := by
        rw [← hu,show p = A.restrict B f by rfl,hv,show A.restrict B f x = 0 from hx]
        exact (weylAction A.i v).map_zero
      rw [RootPairing.reflection_apply,map_sub,map_smul,show p x = 0 from hx,zero_sub,neg_eq_zero] at hz
      have hα : p (P.root a) ≠ 0 := (GroupScheme.mem_roots.mp ((A.restrict_roots B hr).mapsTo
        (show P.root a ∈ GroupScheme.roots B.i by rw [← hP.2.1]; exact ⟨a,rfl⟩))).1
      rw [RootPairing.reflection_apply,(smul_eq_zero.mp hz).resolve_right hα,zero_smul,sub_zero]
    · intro g h _ _ hg hh
      rw [map_mul,LinearEquiv.mul_apply,hh,hg]
  let := weylImageFintypeOfClosedSplitTorus _ _ B.hS _ B.hi.2.1
  obtain ⟨r,d,hd,hker,hinv⟩ := average p (A.restrict_surjective B hf) (weylImage B.i) hfix
  refine ⟨r,d,hd,hker,fun u => hinv _ ⟨u,rfl⟩,?_⟩
  rw [← hP.2.1]
  rintro _ ⟨a,rfl⟩
  have h := hinv _ (href a) (P.root a)
  rw [RootPairing.reflection_apply_self,map_neg] at h
  exact (smul_eq_zero.mp (show (2 : ℤ) • r (P.root a) = 0 by
    rw [two_smul,← neg_eq_iff_add_eq_zero]; exact h)).resolve_left (by decide)

end Model
end Langlands.Group.MatrixTorusExtension
