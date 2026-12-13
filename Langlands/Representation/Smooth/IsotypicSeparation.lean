import Langlands.Representation.Smooth.SeparatingIntertwiners
import Langlands.Representation.IsotypicRestriction

/-! # Isotypy detected by separating maps to an admissible representation -/

noncomputable section
namespace Langlands

open Representation FiniteVectors TwoFactorExistence CompactSplitting
open scoped MonoidAlgebra

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} [σ.IsIrreducible]

/-- The projections from a direct sum of simple representations separate vectors. -/
theorem hasSeparatingIntertwiners_of_isotypicPart_eq_top
    (h : isotypicPart σ ρ = ⊤) : HasSeparatingIntertwiners ρ σ := by
  let P := isotypicComponent ℂ[G] ρ.asModule σ.asModule
  have hP (x : ρ.asModule) : x ∈ P := by
    apply (mem_isotypicPart_iff_modulePart σ ρ (ρ.asModuleEquiv x)).mp
    rw [h]
    exact Submodule.mem_top
  let j := (LinearMap.id : ρ.asModule →ₗ[ℂ[G]] ρ.asModule).codRestrict P hP
  obtain ⟨ι, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent ℂ[G] ρ.asModule σ.asModule).linearEquiv_finsupp
  intro x hx
  have hz : e (j (ρ.asModuleEquiv.symm x)) = 0 := by
    ext i
    let f : ρ.asModule →ₗ[ℂ[G]] σ.asModule := (Finsupp.lapply i).comp (e.toLinearMap.comp j)
    exact hx ((IntertwiningMap.equivLinearMapAsModule ρ σ).symm f)
  exact congrArg Subtype.val (e.injective (hz.trans (map_zero e).symm))

private theorem isotypic_of_finite_embedding {R M S ι : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    [Fintype ι] (j : M →ₗ[R] (ι → S)) (hj : Function.Injective j) (x : M) :
    x ∈ isotypicComponent R M S := by
  classical
  rw [← isotypicComponent_comap_of_injective R S j hj, Submodule.mem_comap,
    isotypicComponent_eq_iSup_range, ← Finset.univ_sum_single (j x)]
  refine Submodule.sum_mem _ fun i _ => ?_
  let f := LinearMap.single R (fun _ : ι => S) i
  exact (le_iSup (fun g : S →ₗ[R] (ι → S) => LinearMap.range g) f)
    (LinearMap.mem_range_self f (j x i))

variable [TopologicalSpace G]

/-- A smooth representation separated by maps to an admissible irreducible is a sum
of copies of that irreducible. -/
theorem HasSeparatingIntertwiners.isotypicPart_eq_top (hsep : HasSeparatingIntertwiners ρ σ)
    (hρ : IsSmooth ρ) (hσ : IsAdmissible σ) : isotypicPart σ ρ = ⊤ := by
  classical
  apply top_unique
  intro x _
  let C := orbitSubrepresentation ρ x
  let π := C.toRepresentation
  let y : C.toSubmodule := ⟨x, self_mem_orbitSpan ρ x⟩
  let : FiniteDimensional ℂ (π.IntertwiningMap σ) :=
    finiteDimensional_intertwiningMap_orbit hσ (hρ x)
  let b := Module.finBasis ℂ (π.IntertwiningMap σ)
  let j := LinearMap.pi fun i => IntertwiningMap.equivLinearMapAsModule π σ (b i)
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    let z := π.asModuleEquiv v
    let ev : π.IntertwiningMap σ →ₗ[ℂ] W :=
      { toFun := fun f => f z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have he (f : π.IntertwiningMap σ) : f z = 0 := by
      change ev f = 0
      rw [← b.sum_repr f, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ev (b i) = 0 := congrFun hv i
      rw [map_smul, hi, smul_zero]
    exact Subtype.ext (hsep z.val fun f => he (f.comp (subtypeHom C)))
  have hy : y ∈ isotypicPart σ π :=
    (mem_isotypicPart_iff_modulePart σ π y).mpr
      (isotypic_of_finite_embedding j hj (π.asModuleEquiv.symm y))
  rw [← isotypicPart_comap_of_injective σ π ρ (subtypeHom C) C.toSubmodule.injective_subtype] at hy
  exact hy

/-- The separating-map criterion at an irreducible admissible type. -/
def SmoothIsotypicSeparation (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [σ.IsIrreducible] : Prop :=
  IsSmooth ρ → IsAdmissible σ → (isotypicPart σ ρ = ⊤ ↔ HasSeparatingIntertwiners ρ σ)

theorem smoothIsotypicSeparation (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [σ.IsIrreducible] : SmoothIsotypicSeparation ρ σ :=
  fun hρ hσ => ⟨hasSeparatingIntertwiners_of_isotypicPart_eq_top,
    fun h => h.isotypicPart_eq_top hρ hσ⟩

end Langlands
