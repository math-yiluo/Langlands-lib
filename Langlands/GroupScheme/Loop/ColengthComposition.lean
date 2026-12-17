import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential

/-! # Additivity of Lie colength along changes of model -/

noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Loop

section

variable {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)

/-- The first arrow of the sequence of cokernels of successive differentials. -/
def mapToCompositeCokernel :
    V ⧸ LinearMap.range f →ₗ[R] W ⧸ LinearMap.range (g.comp f) :=
  (LinearMap.range f).mapQ (LinearMap.range (g.comp f)) g (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)

/-- The second arrow forgets the intermediate lattice. -/
def mapFromCompositeCokernel :
    W ⧸ LinearMap.range (g.comp f) →ₗ[R] W ⧸ LinearMap.range g :=
  (LinearMap.range (g.comp f)).mapQ (LinearMap.range g) LinearMap.id (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩)

theorem length_coker_comp (hg : Function.Injective g) :
    Module.length R (W ⧸ LinearMap.range (g.comp f)) =
      Module.length R (V ⧸ LinearMap.range f) + Module.length R (W ⧸ LinearMap.range g) := by
  refine Module.length_eq_add_of_exact (mapToCompositeCokernel f g)
    (mapFromCompositeCokernel f g) ?_ ?_ ?_
  · rintro ⟨x⟩ ⟨y⟩ h
    change (Submodule.Quotient.mk (g x) : W ⧸ LinearMap.range (g.comp f)) =
      Submodule.Quotient.mk (g y) at h
    rw [Submodule.Quotient.eq, ← map_sub] at h
    obtain ⟨z, hz⟩ := h
    exact (Submodule.Quotient.eq (LinearMap.range f)).mpr ⟨z, hg hz⟩
  · rintro ⟨w⟩
    exact ⟨Submodule.Quotient.mk w, rfl⟩
  · rintro ⟨w⟩
    constructor
    · intro h
      change (Submodule.Quotient.mk w : W ⧸ LinearMap.range g) = 0 at h
      obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    · rintro ⟨⟨v⟩, hv⟩
      rw [← hv]
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range g)).mpr ⟨v, rfl⟩

end

section

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {H J : GroupScheme (Spec (CommRingCat.of R))}

private theorem injective_extension_target (g : H ⟶ J)
    (hg : IsIso ((baseChange (algebraBaseMap R S)).map g)) (x y : lieKernel H R)
    (hxy : Lie.targetMap g R x = Lie.targetMap g R y) :
    Lie.kernelFieldExtension (K := S) H x = Lie.kernelFieldExtension (K := S) H y := by
  have hm : Mono ((baseChange (algebraBaseMap R S)).map g).hom.hom := by infer_instance
  apply lieKernelTarget_injective _ S hm
  exact (Lie.kernelFieldExtension_target (K := S) g x).symm.trans
    ((congrArg (Lie.kernelFieldExtension (K := S) J) hxy).trans
      (Lie.kernelFieldExtension_target (K := S) g y))

variable [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]

/-- An isomorphism after an injective extension of scalars induces an
injective differential over the original ring. -/
theorem differential_injective_of_isIso (h : Function.Injective (algebraMap R S))
    (g : H ⟶ J) (hg : IsIso ((baseChange (Spec.algebraMap R S)).map g)) :
    Function.Injective (Lie.targetMapLinear g R) := by
  intro x y hxy
  apply Lie.lieKernelMapLinear_injective_of_injective H (Algebra.ofId R S) h
  apply Additive.toMul.injective
  apply (Lie.kernelBaseChangeEquiv R S H S).symm.injective
  exact injective_extension_target S g hg x.toMul y.toMul (congrArg Additive.toMul hxy)

end

variable {K : Type u} [Field K]
  {G H J : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]

/-- For two successive changes of model, the Lie colengths add as soon
as the second map is a generic isomorphism. -/
theorem lieColength_comp (f : G ⟶ H) (g : H ⟶ J)
    (hg : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map g)) :
    lieColength (f ≫ g) = lieColength f + lieColength g := by
  have hi := differential_injective_of_isIso (LaurentSeries K)
    (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) g hg
  have eq : Lie.targetMapLinear (f ≫ g) (PowerSeries K) =
      (Lie.targetMapLinear g (PowerSeries K)).comp (Lie.targetMapLinear f (PowerSeries K)) := by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm
  unfold lieColength
  rw [eq]
  exact length_coker_comp _ _ hi

end Langlands.GroupScheme.Loop
