import Langlands.Ngo.Nonstandard.ResidueColumns
import Langlands.Ngo.Counting.LisseFactors
import Langlands.Geometry.Perverse.SimpleLisseRealizationProof
import Langlands.Representation.Category.SubrepresentationRange
import Langlands.Representation.SemisimpleIntertwining

/-! # Semisimplicity at a regular generic point -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open LisseMonodromy
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Langlands.AlgebraicGeometry

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}} [TopologicalSpace.NoetherianSpace U]

/-- The stalk comparison intertwines lisse monodromy restricted to residue Galois with
transport of geometric germs on ordinary cohomology. -/
def genericResidueEquiv (b : U) (K : Heart ℓ U) (d : ℕ) (hl : LisseCohomology ℓ K.obj)
    (M : LisseMonodromy ℓ U (U.residueField b)) :
    Representation.Equiv
      ((M.rep (geometricPoint U b) (lisseOfPerverse d K hl)).comp (genericGaloisPath b))
      (residueRepresentation b ((ordinary ℓ U (-(d : ℤ))).obj K.obj)) := by
  refine Representation.Equiv.mk (genericStalkEquiv K d hl b) (fun σ => LinearMap.ext fun z => ?_)
  exact (genericStalkEquiv_rep b K d hl M σ z).trans
    (residueRepresentation_apply b _ σ _).symm

section Generic
variable [IsLocallyNoetherian U] [IrreducibleSpace U] [IsRegular U]

/-- At a generic point no invariant subspaces are lost by restricting lisse monodromy. -/
theorem residueRepresentation_semisimple_iff (b : U) (hb : IsGenericPoint b Set.univ)
    (K : Heart ℓ U) (d : ℕ) (hl : LisseCohomology ℓ K.obj)
    (M : LisseMonodromy ℓ U (U.residueField b)) :
    Representation.IsSemisimpleRepresentation
      (residueRepresentation b ((ordinary ℓ U (-(d : ℤ))).obj K.obj)) ↔
    Representation.IsSemisimpleRepresentation (M.rep (geometricPoint U b) (lisseOfPerverse d K hl)) := by
  let r := M.rep (geometricPoint U b) (lisseOfPerverse d K hl)
  have hr : Set.range (r.comp (genericGaloisPath b)) = Set.range r := by
    ext v
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨genericGaloisPath b σ, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨σ, rfl⟩ := genericGaloisPath_surjective b hb g
      exact ⟨σ, rfl⟩
  refine Iff.trans ?_ (Weil.FiniteIndexRestrictionSemisimplicity.isSemisimpleRepresentation_iff_of_range_eq
    (r.comp (genericGaloisPath b)) r hr)
  let e := genericResidueEquiv b K d hl M
  exact ⟨fun h => Langlands.Representation.isSemisimpleRepresentation_of_equiv h e.symm,
    fun h => Langlands.Representation.isSemisimpleRepresentation_of_equiv h e⟩

end Generic

section Smooth
variable {k : Type u} [Field k] [IsAffine U] [IrreducibleSpace U]

omit [TopologicalSpace.NoetherianSpace U] in
/-- The ordinary module itself is irreducible in the simple case. -/
theorem irreducible_ordinary_of_simple (hk : IsFiniteOrGeometric k) (hne : ringChar k ≠ ℓ)
    (a : U ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a]
    (K : Heart ℓ U) [Simple K] (hl : LisseCohomology ℓ K.obj) :
    IrreducibleLisse ℓ ((ordinary ℓ U (-(d : ℤ))).obj K.obj) := by
  obtain ⟨N, hN, ⟨e⟩, hir⟩ := (lisseHeart k hk ℓ hne U a d).2 K hl
  have h := hir inferInstance
  let i : (ordinary ℓ U (-(d : ℤ))).obj K.obj ≅ N :=
    (ordinary ℓ U (-(d : ℤ))).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-(d : ℤ))).app N
  refine ⟨hl _, fun hz => h.2.1 (hz.of_iso i.symm), ?_⟩
  intro P hP f hf hne'
  have : IsIso (f ≫ i.hom) := h.2.2 P hP _ (fun he => hne' ((cancel_mono i.hom).mp
    (by rw [he, zero_comp])))
  exact IsIso.of_isIso_comp_right f i.hom

/-- The residue action of a simple lisse perverse sheaf on a smooth irreducible affine
is semisimple at its generic point. -/
theorem residueRepresentation_semisimple_of_simple [IsLocallyNoetherian U] [IsRegular U]
    (hk : IsFiniteOrGeometric k) (hne : ringChar k ≠ ℓ) (a : U ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (d : ℕ) [SmoothOfRelativeDimension d a]
    (b : U) (hb : IsGenericPoint b Set.univ) (K : Heart ℓ U) [Simple K]
    (hl : LisseCohomology ℓ K.obj) :
    Representation.IsSemisimpleRepresentation
      (residueRepresentation b ((ordinary ℓ U (-(d : ℤ))).obj K.obj)) := by
  let M := regularMonodromy ℓ U (U.residueField b)
  apply (residueRepresentation_semisimple_iff b hb K d hl M).mpr
  have hM : M.IsEquivalenceAt (geometricPoint U b) := regularMonodromy_equivalence _
  have hir := (irreducible_ordinary_of_simple hk hne a d K hl).adic
  have := (hM.isIrreducibleAdicLocalSystem_iff (lisseOfPerverse d K hl)).mp hir
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  infer_instance

end Smooth

end Langlands.Ngo.Nonstandard
