import Langlands.Cohomology.ModuleComplex.LowDegreeCochainSplitting
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Module.Projective

/-! # Split differential images on a cochain retract -/

noncomputable section

universe v u

open CategoryTheory HomologicalComplex

namespace Langlands.Cohomology.ModuleComplex

section LinearMap

variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}

/-- For a map into a projective module, a split image supplies a reverse map. -/
theorem exists_reverseMap_of_splitRange [Module.Projective R N] (d : M ⟶ N)
    (hs : ∃ r : N →ₗ[R] d.hom.range, r.comp d.hom.range.subtype = .id) :
    ∃ r : N ⟶ M, d ≫ r ≫ d = d := by
  obtain ⟨p, hp⟩ := hs
  have : Module.Projective R d.hom.range := Module.Projective.of_split _ _ hp
  obtain ⟨s, hsp⟩ := d.hom.rangeRestrict.exists_rightInverse_of_surjective
    d.hom.range_rangeRestrict
  refine ⟨ModuleCat.ofHom (s.comp p), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := d.hom.rangeRestrict x
  have hpy : p (d.hom x) = y := LinearMap.congr_fun hp y
  change d.hom (s (p (d.hom x))) = d.hom x
  rw [hpy]
  exact congrArg Subtype.val (LinearMap.congr_fun hsp y)

end LinearMap

/-- Transport a reverse map along isomorphisms in a commutative square. -/
theorem exists_reverseMap_of_iso_square {C : Type u} [Category.{v} C] {A B A' B' : C}
    (e : A ≅ A') (f : B ≅ B') {d : A ⟶ B} {d' : A' ⟶ B'}
    (hd : e.hom ≫ d' = d ≫ f.hom) (hr : ∃ r : B' ⟶ A', d' ≫ r ≫ d' = d') :
    ∃ r : B ⟶ A, d ≫ r ≫ d = d := by
  obtain ⟨r, hr⟩ := hr
  have hd' : e.inv ≫ d = d' ≫ f.inv := by
    rw [← cancel_mono f.hom, Category.assoc, ← hd, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨f.hom ≫ r ≫ e.inv, ?_⟩
  simp only [Category.assoc]
  rw [← reassoc_of% hd, hd', reassoc_of% hr, reassoc_of% hd, Iso.hom_inv_id, Category.comp_id]

section Retract

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℕ} (i : L ⟶ K) (p : K ⟶ L) (hip : i ≫ p = 𝟙 L)

include hip in
/-- A generalized inverse restricts along a retraction of cochain complexes. -/
theorem differential_reverseMap_retract (m n : ℕ) (r : K.X n ⟶ K.X m)
    (hr : K.d m n ≫ r ≫ K.d m n = K.d m n) :
    L.d m n ≫ (i.f n ≫ r ≫ p.f m) ≫ L.d m n = L.d m n := by
  have hp : i.f n ≫ p.f n = 𝟙 _ := congrArg (fun f => f.f n) hip
  simp only [Category.assoc, ← i.comm_assoc]
  rw [p.comm]
  rw [reassoc_of% hr, i.comm_assoc, hp, Category.comp_id]

/-- The low-degree splitting on a cochain retract uses generalized inverses on
the ambient complex and a monic first differential on the retract. -/
def LowDegreeCochainSplitting.ofRetract [Mono (L.d 0 1)]
    (r₀ : K.X 1 ⟶ K.X 0) (r₁ : K.X 2 ⟶ K.X 1)
    (hr₀ : K.d 0 1 ≫ r₀ ≫ K.d 0 1 = K.d 0 1)
    (hr₁ : K.d 1 2 ≫ r₁ ≫ K.d 1 2 = K.d 1 2) :
    LowDegreeCochainSplitting L := by
  let t := i.f 1 ≫ r₀ ≫ p.f 0
  let s := i.f 2 ≫ r₁ ≫ p.f 1
  let d := L.d 1 2
  have ht : L.d 0 1 ≫ t ≫ L.d 0 1 = L.d 0 1 :=
    differential_reverseMap_retract i p hip _ _ _ hr₀
  have hs : d ≫ s ≫ d = d := differential_reverseMap_retract i p hip _ _ _ hr₁
  refine .ofReverseMaps t (s ≫ d ≫ s) ?_ ?_ ?_
  · apply (cancel_mono (L.d 0 1)).mp
    simpa only [Category.assoc, Category.id_comp] using ht
  · change d ≫ (s ≫ d ≫ s) ≫ d = d
    simp only [Category.assoc, hs]
  · change (s ≫ d ≫ s) ≫ d ≫ (s ≫ d ≫ s) = s ≫ d ≫ s
    simp only [Category.assoc, reassoc_of% hs]

end Retract

end Langlands.Cohomology.ModuleComplex
