import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.Fiber

/-! # Étaleness of finite flat algebras from their closed fibres -/

noncomputable section

open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem subsingleton_of_closedFibres {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : ∀ (m : Ideal A), m.IsMaximal → Subsingleton ((A ⧸ m) ⊗[A] M)) : Subsingleton M := by
  by_contra hM
  let I := Module.annihilator A M
  have hI : I ≠ ⊤ := mt Module.annihilator_eq_top_iff.mp hM
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have : Subsingleton ((A ⧸ m) ⊗[A] M) := h m hm
  have hq : Subsingleton (M ⧸ (m • (⊤ : Submodule A M))) :=
    (TensorProduct.quotTensorEquivQuotSMul M m).surjective.subsingleton
  have htop : (⊤ : Submodule A M) = m • ⊤ :=
    (Submodule.Quotient.subsingleton_iff.mp hq).symm
  obtain ⟨a, ha, hann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    m ⊤ Module.Finite.fg_top htop.le
  have haI : a ∈ I := Module.mem_annihilator.mpr fun x => hann x (Submodule.mem_top)
  have hneg : (-1 : A) ∈ m := by simpa using m.sub_mem (hIm haI) ha
  exact hm.ne_top (m.eq_top_of_isUnit_mem hneg (by simp))

/-- A finite flat algebra over a noetherian ring is étale if its fibres at all maximal ideals
are formally unramified. -/
theorem etale_of_finiteFlat_of_formallyUnramified_closedFibres {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Module.Finite A B] [Module.Flat A B]
    (h : ∀ (m : Ideal A) [m.IsMaximal],
      Algebra.FormallyUnramified (A ⧸ m) ((A ⧸ m) ⊗[A] B)) : Algebra.Etale A B := by
  have : Module.Finite A (KaehlerDifferential A B) :=
    Module.Finite.trans B (KaehlerDifferential A B)
  have hΩ : Subsingleton (KaehlerDifferential A B) := by
    apply subsingleton_of_closedFibres (A := A)
    intro m hm
    have : Subsingleton (KaehlerDifferential (A ⧸ m) ((A ⧸ m) ⊗[A] B)) :=
      (Algebra.formallyUnramified_iff (A ⧸ m) ((A ⧸ m) ⊗[A] B)).mp (h m)
    exact (KaehlerDifferential.tensorKaehlerEquivBase A (A ⧸ m) B
      ((A ⧸ m) ⊗[A] B)).injective.subsingleton
  have : Algebra.FormallyUnramified A B := (Algebra.formallyUnramified_iff A B).mpr hΩ
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- Over a finite type algebra over an algebraically closed field, it suffices to check
formal unramifiedness on rational fibres. -/
theorem etale_of_finiteFlat_of_formallyUnramified_rationalFibres {k A B : Type*}
    [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B]
    (h : ∀ x : A →ₐ[k] k, letI := x.toRingHom.toAlgebra
      Algebra.FormallyUnramified k (k ⊗[A] B)) : Algebra.Etale A B := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  apply etale_of_finiteFlat_of_formallyUnramified_closedFibres
  intro m hm
  let := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let e : k ≃ₐ[k] (A ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral
  let x : A →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  let := x.toRingHom.toAlgebra
  have : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq fun a => (x.commutes a).symm
  have : IsScalarTower A k (A ⧸ m) := IsScalarTower.of_algebraMap_eq fun a =>
    (e.apply_symm_apply (Ideal.Quotient.mk m a)).symm
  have : Algebra.FormallyUnramified k (k ⊗[A] B) := h x
  have : Algebra.FormallyUnramified k ((A ⧸ m) ⊗[A] B) :=
    Algebra.FormallyUnramified.of_equiv
      (Algebra.TensorProduct.congr (R := A) e.symm AlgEquiv.refl).symm
  exact Algebra.FormallyUnramified.of_restrictScalars k (A ⧸ m) _

/-- Each fibre at a `k`-valued point of `A` is a finite product of copies of `k`. -/
def HasSplitRationalFibres (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra A B] : Prop :=
  ∀ x : A →ₐ[k] k, letI := x.toRingHom.toAlgebra
    ∃ n : ℕ, Nonempty ((k ⊗[A] B) ≃ₐ[k] (Fin n → k))

/-- In particular, split rational fibres detect étaleness of finite flat algebras. -/
theorem etale_of_finiteFlat_of_splitRationalFibres {k A B : Type*}
    [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra.FiniteType k A] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B]
    (h : HasSplitRationalFibres k A B) : Algebra.Etale A B := by
  apply etale_of_finiteFlat_of_formallyUnramified_rationalFibres (k := k)
  intro x
  let := x.toRingHom.toAlgebra
  obtain ⟨_, ⟨e⟩⟩ := h x
  exact Algebra.FormallyUnramified.of_equiv e.symm

open _root_.AlgebraicGeometry CategoryTheory

/-- A finite flat morphism to a locally finite type scheme over an algebraically closed
field is étale if all the rational fibres of its affine section algebras are split. -/
theorem etale_of_finiteFlat_of_splitRationalFibres_app {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsFinite f] [Flat f]
    (h : ∀ (U : Y.Opens), IsAffineOpen U →
      letI := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U le_top).hom.toAlgebra
      letI := (f.app U).hom.toAlgebra
      HasSplitRationalFibres k Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) :
    Etale f := by
  rw [etale_iff, ← affineLocally_iff_forall_isAffineOpen]
  apply ((targetAffineLocally_affineAnd_iff_affineLocally RingHom.Etale.propertyIsLocal f).mp
    ?_).2
  rw [targetAffineLocally_affineAnd_iff' RingHom.Etale.respectsIso]
  refine ⟨inferInstance, fun U hU => ?_⟩
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U le_top
  let := g.hom.toAlgebra
  have hg : g.hom.FiniteType := RingHom.FiniteType.comp
    (p.finiteType_appLE (isAffineOpen_top _) hU (by simp))
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have : Algebra.FiniteType k Γ(Y, U) := hg
  let := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.finite_app U hU
  have : Module.Flat Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by
    change (f.app U).hom.Flat
    rw [f.app_eq_appLE]
    exact f.flat_appLE hU (IsAffineHom.isAffine_preimage (f := f) U hU) le_rfl
  exact etale_of_finiteFlat_of_splitRationalFibres (k := k) (h U hU)

end Langlands.AlgebraicGeometry
