import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersionCompStatement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.CategoryTheory.Types.Basic

/-! # Proof: isomorphisms and composites of closed immersions and immersions on affine tests -/

universe u v

open CategoryTheory

namespace Langlands

namespace AffineImmersionComp

variable {k : CommRingCat.{u}}

/-- The quotient map `A → A ⧸ I` in commutative `k`-algebras. -/
noncomputable abbrev quot (A : CommAlgCat.{u} k) (I : Ideal A) :
    A ⟶ CommAlgCat.of k (A ⧸ I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)

/-- The map `A ⧸ I → B` induced by a map `f : A → B` killing `I`. -/
noncomputable abbrev desc {A B : CommAlgCat.{u} k} (I : Ideal A) (f : A ⟶ B)
    (h : I ≤ RingHom.ker f.hom) : CommAlgCat.of k (A ⧸ I) ⟶ B :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ I f.hom (fun _ ha => h ha))

theorem quot_desc {A B : CommAlgCat.{u} k} (I : Ideal A) (f : A ⟶ B)
    (h : I ≤ RingHom.ker f.hom) : quot A I ≫ desc I f h = f := by
  ext a
  rfl

theorem desc_mk {A B : CommAlgCat.{u} k} (I : Ideal A) (f : A ⟶ B)
    (h : I ≤ RingHom.ker f.hom) (a : A) :
    (desc I f h).hom (Ideal.Quotient.mk I a) = f.hom a :=
  rfl

theorem le_ker_quot (A : CommAlgCat.{u} k) (I : Ideal A) : I ≤ RingHom.ker (quot A I).hom := by
  intro a ha
  exact (Ideal.Quotient.eq_zero_iff_mem).2 ha

/-- An ideal of `A ⧸ I` is killed by the map induced by `f` exactly when its preimage in `A`
is killed by `f`. -/
theorem le_ker_desc_iff {A B : CommAlgCat.{u} k} (I : Ideal A) (f : A ⟶ B)
    (h : I ≤ RingHom.ker f.hom) (I' : Ideal (A ⧸ I)) :
    I' ≤ RingHom.ker (desc I f h).hom ↔
      I'.comap (Ideal.Quotient.mk I) ≤ RingHom.ker f.hom := by
  constructor
  · intro hI' a ha
    have := hI' ha
    rw [RingHom.mem_ker] at this ⊢
    exact this
  · intro hJ z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have := hJ (show a ∈ I'.comap (Ideal.Quotient.mk I) from hz)
    rw [RingHom.mem_ker] at this ⊢
    exact this

theorem le_comap_mk (A : CommAlgCat.{u} k) (I : Ideal A) (I' : Ideal (A ⧸ I)) :
    I ≤ I'.comap (Ideal.Quotient.mk I) := by
  intro a ha
  show Ideal.Quotient.mk I a ∈ I'
  rw [(Ideal.Quotient.eq_zero_iff_mem).2 ha]
  exact I'.zero_mem

theorem image_desc {A B : CommAlgCat.{u} k} (I : Ideal A) (f : A ⟶ B)
    (h : I ≤ RingHom.ker f.hom) (s' : Set (A ⧸ I)) :
    (desc I f h).hom '' s' = f.hom '' (Ideal.Quotient.mk I ⁻¹' s') := by
  conv_lhs => rw [← Set.image_preimage_eq s' Ideal.Quotient.mk_surjective]
  rw [Set.image_image]
  rfl

/-- The common core of the composite statements: if `β` is a closed immersion on affine tests
at the point `x` with ideal `I`, then whether the image of `x` under `f` comes from `F''`
through `α ≫ β` is decided by a fixed point `x'` of `F'` over `A ⧸ I`. -/
theorem core {F F' F'' : CommAlgCat.{u} k ⥤ Type v} (α : F'' ⟶ F') (β : F' ⟶ F)
    (hβ : ∀ A, Function.Injective (β.app A)) {A : CommAlgCat.{u} k} (x : F.obj A)
    (I : Ideal A) (hI : ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      F.map f x ∈ Set.range (β.app B) ↔ I ≤ RingHom.ker f.hom) :
    ∃ x' : F'.obj (CommAlgCat.of k (A ⧸ I)), ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      F.map f x ∈ Set.range ((α ≫ β).app B) ↔
        ∃ h : I ≤ RingHom.ker f.hom, F'.map (desc I f h) x' ∈ Set.range (α.app B) := by
  obtain ⟨x', hx'⟩ := (hI _ (quot A I)).2 (le_ker_quot A I)
  refine ⟨x', fun B f => ?_⟩
  have key : ∀ h : I ≤ RingHom.ker f.hom,
      F.map f x = β.app B (F'.map (desc I f h) x') := by
    intro h
    calc F.map f x = F.map (quot A I ≫ desc I f h) x := by rw [quot_desc]
      _ = F.map (desc I f h) (F.map (quot A I) x) := by rw [Functor.map_comp_apply]
      _ = F.map (desc I f h) (β.app _ x') := by rw [hx']
      _ = β.app B (F'.map (desc I f h) x') := by rw [NatTrans.naturality_apply]
  constructor
  · rintro ⟨y, hy⟩
    have h : I ≤ RingHom.ker f.hom := (hI B f).1 ⟨α.app B y, hy⟩
    refine ⟨h, y, hβ B ?_⟩
    rw [← key h]
    exact hy
  · rintro ⟨h, y, hy⟩
    refine ⟨y, ?_⟩
    show β.app B (α.app B y) = F.map f x
    rw [hy, key h]

end AffineImmersionComp

open AffineImmersionComp in
/-- Isomorphisms are closed immersions on affine tests; closed immersions on affine tests are
stable under composition; an immersion followed by a closed immersion on affine tests is an
immersion on affine tests. -/
theorem affineImmersionComp : AffineImmersionCompStatement.{u, v} := by
  intro k F F' F''
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    have hbij : ∀ A, Function.Bijective (α.app A) := fun A =>
      (isIso_iff_bijective (α.app A)).mp inferInstance
    refine ⟨fun A => (hbij A).1, fun A x => ⟨⊥, fun B f => ?_⟩⟩
    simp only [bot_le, iff_true]
    exact (hbij B).2 _
  · intro α β hα hβ
    refine ⟨fun A => (hβ.1 A).comp (hα.1 A), fun A x => ?_⟩
    obtain ⟨I, hI⟩ := hβ.2 A x
    obtain ⟨x', hx'⟩ := core α β hβ.1 x I hI
    obtain ⟨I', hI'⟩ := hα.2 _ x'
    refine ⟨I'.comap (Ideal.Quotient.mk I), fun B f => ?_⟩
    rw [hx']
    constructor
    · rintro ⟨h, hy⟩
      exact (le_ker_desc_iff I f h I').1 ((hI' B _).1 hy)
    · intro hJ
      have h : I ≤ RingHom.ker f.hom := (le_comap_mk A I I').trans hJ
      exact ⟨h, (hI' B _).2 ((le_ker_desc_iff I f h I').2 hJ)⟩
  · intro α β hα hβ
    refine ⟨fun A => (hβ.1 A).comp (hα.1 A), fun A x => ?_⟩
    obtain ⟨I, hI⟩ := hβ.2 A x
    obtain ⟨x', hx'⟩ := core α β hβ.1 x I hI
    obtain ⟨I', s', hI'⟩ := hα.2 _ x'
    refine ⟨I'.comap (Ideal.Quotient.mk I), Ideal.Quotient.mk I ⁻¹' s', fun B f => ?_⟩
    rw [hx']
    constructor
    · rintro ⟨h, hy⟩
      obtain ⟨h1, h2⟩ := (hI' B _).1 hy
      exact ⟨(le_ker_desc_iff I f h I').1 h1, by rwa [← image_desc I f h]⟩
    · rintro ⟨hJ, hs⟩
      have h : I ≤ RingHom.ker f.hom := (le_comap_mk A I I').trans hJ
      exact ⟨h, (hI' B _).2 ⟨(le_ker_desc_iff I f h I').2 hJ, by rwa [image_desc I f h]⟩⟩

end Langlands
