import Langlands.Endoscopy.Weighted.FacetHeckeRayGrade
import Langlands.Endoscopy.Weighted.FacetHeckeRayClosure
import Langlands.Endoscopy.Weighted.FacetHeckeTranslationRays
import Langlands.Endoscopy.Weighted.FacetGradeKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetAlcoveTopology

/-! # Factorization through the grade kernel and the fixer of a ray -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 15000

variable {D : BasedDatum.{i,x,y}} {I R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {t : Transport R k} {v z v₀ c₀ p l : ToralPoint D ℚ} {w : D.X →ₗ[ℤ] ℤ}
  {W : Words I} {N : ℕ}

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

/-- Conjugation by a carrying element transfers the full point fixer. -/
theorem Carries.conjugate_fixer {x g : rationalPoints C.G} (hx : C.Carries v z x)
    (hg : g ∈ C.fixer v) : x * g * x⁻¹ ∈ C.fixer z := by
  rw [mul_assoc]
  exact carries_self_iff.mp ((hx.symm.trans (carries_self_iff.mpr hg)).trans hx)

/-- An incident alcove fixer decomposes modulo the grade kernel in any
compatible direction given by an apartment cocharacter. The remaining
factor is in every forward translate of the same alcove fixer. -/
theorem factor_grade_ray (hN : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (ht : C.Realizes t) (f : C.Coordinates)
    (hc : t.Regular c₀) (hLift : ∀ m : t.iwahoriWeyl v₀, ∃ y, C.Lifts t m y)
    (hind : ∀ (m : t.iwahoriWeyl v₀) y, C.Lifts t m y →
      (((C.alcoveFixer t c₀).map (MulAut.conj y).toMonoidHom).relIndex
        (C.alcoveFixer t c₀) : ℝ) = t.param c₀ m)
    (hv : t.Position v) (hp : t.Regular p) (hvp : t.InClosure v p)
    {b : t.iwahoriWeyl v₀} (hbp : t.SameAlcove (b.val c₀) p)
    {ν : (GmF).toGrp ⟶ C.G} (hν : C.InApartment ν w) (hl : ∀ χ, l χ = (w χ : ℚ))
    {a : t.iwahoriWeyl v₀} (ha : t.IsTranslation a l) {s : rationalPoints (GmF).toGrp}
    (hx : C.Lifts t a (rationalPoints.map ν s))
    (hneg : ∀ j : R, t.Occurs v 0 j → l (D.datum.root j) < 0 → (p - v) (D.datum.root j) < 0)
    {g : rationalPoints C.G} (hg : g ∈ C.alcoveFixer t p) :
    let x := rationalPoints.map ν s
    ∃ k ∈ f.gradeKernel (fun d => ht.leading_range d hv f), ∃ y : rationalPoints C.G,
      (∀ m : ℕ, (x ^ m)⁻¹ * y * x ^ m ∈ C.alcoveFixer t p) ∧ g = k * y := by
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  let x := rationalPoints.map ν s
  let L := C.alcoveFixer t p
  have ho := isOpen_alcoveFixer hN hr hW ht hc.1 f
  have hk := isCompact_alcoveFixer hN hr hW ht hc f
  have hpo := isOpen_alcoveFixer hN hr hW ht hp.1 f
  have hpk := isCompact_alcoveFixer hN hr hW ht hp f
  have hA := gradeKernelOpen hN hr hW ht f hv
  obtain ⟨y, hy⟩ := hLift b
  have hfac := factor_translation_at ht hc hLift ho hk hind hy hp.1 hbp ha hx hg
  refine HeckeRays.move_to_ray L _ hpk (L.isClosed_of_isOpen hpo)
    (Subgroup.isClosed_of_isOpen _ hA) x ?_ hfac
  have hv' : t.Position (v + l) := by
    rw [← ha v hv]
    exact Transport.position_iwahoriWeyl a hv
  obtain ⟨ε, hε, he, he'⟩ := ht.ray_inClosure hN hr hW hv hp hvp hv' hneg
  have hvL := C.alcoveFixer_le_fixer hv hp hvp
  have heL := C.alcoveFixer_le_fixer he hp he'
  have hv'' : t.Position (v - l) := by
    simpa [sub_eq_add_neg] using hv.affine hv' (-1)
  have hx' : C.Carries (v - l) v x := by
    have h := hx _ hv''
    rwa [ha _ hv'', sub_add_cancel] at h
  have hm (z : rationalPoints C.G) (hz : x * z * x⁻¹ ∈ L) : z ∈ C.fixer (v - l) := by
    simpa [mul_assoc] using hx'.symm.conjugate_fixer (hvL hz)
  intro z hz hz' hz''
  refine hν.conjugate_mem_gradeKernel hl f _ s hε rfl (hvL hz) (heL hz) (hm _ hz')
    (hvL hz') (heL hz') (hm _ ?_)
  simpa only [pow_two, mul_inv_rev, mul_assoc] using hz''

end Langlands.Endoscopy.Weighted.Facet.Chart
