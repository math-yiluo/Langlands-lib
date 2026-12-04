import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Degreewise surjections of module complexes with acyclic kernel

Let `f : C ⟶ D` be a morphism of complexes of modules that is surjective in each degree. Its
degreewise kernels form a complex `kernelComplex f`, and `0 ⟶ kernelComplex f ⟶ C ⟶ D ⟶ 0` is a
short exact sequence of complexes. If the kernel complex is exact, the long exact homology
sequence shows that `f` is a quasi-isomorphism (`quasiIso_of_surjective`).

The exactness of the kernel complex is phrased elementwise: every element `x` of `C.X j` with
`f x = 0` and `d x = 0` is the differential of some `y` with `f y = 0`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace Langlands.Cohomology.AcyclicKernel

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat.{v} R) c} (f : C ⟶ D)

lemma map_d_apply_eq_zero {i : ι} (j : ι) {x : C.X i} (hx : f.f i x = 0) :
    f.f j (C.d i j x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← f.comm, ConcreteCategory.comp_apply, hx, map_zero]

/-- The complex of degreewise kernels of a morphism of complexes of modules. -/
@[simps]
def kernelComplex : HomologicalComplex (ModuleCat.{v} R) c where
  X i := ModuleCat.of R (LinearMap.ker (f.f i).hom)
  d i j := ModuleCat.ofHom ((C.d i j).hom.restrict fun _ hx => map_d_apply_eq_zero f j hx)
  shape i j h := by
    ext x
    simp [C.shape i j h]
  d_comp_d' i j k _ _ := by
    ext x
    change C.d j k (C.d i j x.1) = 0
    rw [← ConcreteCategory.comp_apply, C.d_comp_d]
    rfl

/-- The inclusion of the kernel complex. -/
@[simps]
def kernelComplexι : kernelComplex f ⟶ C where
  f i := ModuleCat.ofHom (LinearMap.ker (f.f i).hom).subtype
  comm' _ _ _ := rfl

/-- The short complex `kernelComplex f ⟶ C ⟶ D`. -/
@[simps]
def kernelShortComplex : ShortComplex (HomologicalComplex (ModuleCat.{v} R) c) where
  f := kernelComplexι f
  g := f
  zero := by
    ext i x
    exact x.2

lemma kernelShortComplex_shortExact (hsurj : ∀ i, Function.Surjective (f.f i)) :
    (kernelShortComplex f).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ Subtype.val_injective (hsurj i)
  intro x
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

lemma kernelComplex_exactAt {j : ι}
    (hker : ∀ x : C.X j, f.f j x = 0 → C.d j (c.next j) x = 0 →
      ∃ y : C.X (c.prev j), f.f (c.prev j) y = 0 ∧ C.d (c.prev j) j y = x) :
    (kernelComplex f).ExactAt j := by
  rw [HomologicalComplex.exactAt_iff' _ (c.prev j) j (c.next j) rfl rfl,
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hker x.1 x.2 (congrArg Subtype.val hx)
  exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- A morphism of complexes of modules that is surjective in each degree and whose degreewise
kernels form an exact complex is a quasi-isomorphism. -/
theorem quasiIso_of_surjective (hsurj : ∀ i, Function.Surjective (f.f i))
    (hker : ∀ j (x : C.X j), f.f j x = 0 → C.d j (c.next j) x = 0 →
      ∃ y : C.X (c.prev j), f.f (c.prev j) y = 0 ∧ C.d (c.prev j) j y = x) :
    QuasiIso f := by
  have hS := kernelShortComplex_shortExact f hsurj
  have hZ : ∀ j, IsZero ((kernelComplex f).homology j) := fun j =>
    ((kernelComplex f).exactAt_iff_isZero_homology j).1 (kernelComplex_exactAt f (hker j))
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap f i) :=
    (hS.homology_exact₂ i).mono_g ((hZ i).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap f i) := by
    by_cases hi : ∃ j, c.Rel i j
    · obtain ⟨j, hij⟩ := hi
      exact (hS.homology_exact₃ i j hij).epi_f ((hZ j).eq_of_tgt _ _)
    · have : Epi (f.f i) := (ModuleCat.epi_iff_surjective _).2 (hsurj i)
      exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel f i (by simpa using hi)
  exact isIso_of_mono_of_epi _

end Langlands.Cohomology.AcyclicKernel
