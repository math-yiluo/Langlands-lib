import Langlands.Endoscopy.Weighted.RootNormSequence
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneFixedProof
import Mathlib.FieldTheory.Galois.Infinite

/-! # Geometric units on the orbit of a root -/

noncomputable section
open Filter
open scoped Topology
namespace Langlands.Endoscopy.Weighted
open Langlands.Algebra.SeparableTensor

/-- Geometric points of the restriction of scalars of the multiplicative group,
indexed by the embeddings of the root field. -/
def RootOrbitUnits (F L Ω : Type) [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω] :=
  (L →ₐ[F] Ω) → Ωˣ

namespace RootOrbitUnits
variable {F L Ω : Type} [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]

instance : CommGroup (RootOrbitUnits F L Ω) := inferInstanceAs (CommGroup ((L →ₐ[F] Ω) → Ωˣ))

/-- The coordinate isomorphism without the Galois action. -/
def coord : RootOrbitUnits F L Ω ≃* ((L →ₐ[F] Ω) → Ωˣ) := MulEquiv.refl _

@[ext] theorem ext {x y : RootOrbitUnits F L Ω}
    (h : ∀ i, (coord x i : Ω) = coord y i) : x = y :=
  coord.injective (funext fun i => Units.ext (h i))

instance : MulDistribMulAction Gal(Ω/F) (RootOrbitUnits F L Ω) where
  smul σ x := coord.symm fun i => Units.map σ.toMonoidHom (coord x (σ.symm.toAlgHom.comp i))
  one_smul x := rfl
  mul_smul σ τ x := rfl
  smul_one σ := by
    apply ext
    intro i
    exact map_one σ
  smul_mul σ x y := by
    apply ext
    intro i
    exact map_mul σ _ _

theorem coord_smul (σ : Gal(Ω/F)) (x : RootOrbitUnits F L Ω) (i : L →ₐ[F] Ω) :
    (coord (σ • x) i : Ω) = σ (coord x (σ.symm.toAlgHom.comp i)) := rfl

theorem coord_smul_comp (σ : Gal(Ω/F)) (x : RootOrbitUnits F L Ω) (i : L →ₐ[F] Ω) :
    (coord (σ • x) (σ.toAlgHom.comp i) : Ω) = σ (coord x i) := by
  rw [coord_smul, show σ.symm.toAlgHom.comp (σ.toAlgHom.comp i) = i from
    AlgHom.ext fun y => σ.symm_apply_apply (i y)]

/-- Embeddings of the field into the coordinate product on units. -/
def diagonal (F Ω : Type) [Field F] [Field Ω] [Algebra F L] [Algebra F Ω] :
    Lˣ →* RootOrbitUnits F L Ω where
  toFun x := coord.symm fun i => Units.map i.toMonoidHom x
  map_one' := ext fun i => map_one i
  map_mul' _ _ := ext fun i => map_mul i _ _

theorem coord_diagonal (x : Lˣ) (i : L →ₐ[F] Ω) : (coord (diagonal F Ω x) i : Ω) = i x := rfl

theorem smul_diagonal (x : Lˣ) (σ : Gal(Ω/F)) : σ • diagonal F Ω x = diagonal F Ω x := by
  apply ext
  intro i
  exact σ.apply_symm_apply (i x)

section Fixed
variable [Algebra L Ω] [IsScalarTower F L Ω]

/-- The embedding singled out by the field tower. -/
abbrev base (F L Ω : Type) [Field F] [Field L] [Field Ω] [Algebra F L] [Algebra F Ω]
    [Algebra L Ω] [IsScalarTower F L Ω] : L →ₐ[F] Ω := IsScalarTower.toAlgHom F L Ω

theorem diagonal_injective : Function.Injective (diagonal (L := L) F Ω) := by
  intro x y h
  apply Units.ext
  apply (base F L Ω).injective
  exact congrArg (fun z => (coord z (base F L Ω) : Ω)) h

theorem exists_move [Normal F Ω] (i : L →ₐ[F] Ω) :
    ∃ σ : Gal(Ω/F), σ.toAlgHom.comp (base F L Ω) = i :=
  GroupScheme.WeilGm.embeddingActionTransitive F L Ω _ i

/-- Fixed points recover precisely the original field units. -/
theorem exists_diagonal [Normal F Ω] [IsGalois L Ω] (x : RootOrbitUnits F L Ω)
    (h : ∀ σ : Gal(Ω/F), σ • x = x) : ∃ y : Lˣ, diagonal F Ω y = x := by
  let i := base F L Ω
  have hf : (coord x i : Ω) ∈ Set.range (algebraMap L Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    let σ := τ.restrictScalars F
    have hi : σ.toAlgHom.comp i = i := AlgHom.ext fun a => τ.commutes a
    have he := coord_smul_comp σ x i
    rw [h, hi] at he
    exact he.symm
  obtain ⟨y, hy⟩ := hf
  have h0 : y ≠ 0 := fun e => (coord x i).ne_zero (hy.symm.trans (by rw [e, map_zero]))
  refine ⟨Units.mk0 y h0, ext fun j => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_move j
  have he := coord_smul_comp σ x i
  rw [h] at he
  exact (congrArg σ hy).trans he.symm
end Fixed

section Topology
variable [FiniteDimensional F L] [Algebra.IsAlgebraic F Ω]

omit [Algebra.IsAlgebraic F Ω] in
private theorem precompose_lc (i : L →ₐ[F] Ω) :
    IsLocallyConstant (fun σ : Gal(Ω/F) => σ.symm.toAlgHom.comp i) := by
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := i.fieldRange.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ : Gal(Ω/F) => σ * τ⁻¹) from continuous_const.mul continuous_inv)
  have hσ : σ ∈ (fun τ : Gal(Ω/F) => σ * τ⁻¹) ⁻¹'
      (i.fieldRange.fixingSubgroup : Set Gal(Ω/F)) := by simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  exact AlgHom.ext fun x => σ.eq_symm_apply.mpr
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht (i x) ⟨x, rfl⟩)

omit [FiniteDimensional F L] in
private theorem value_lc (x : Ω) : IsLocallyConstant (fun σ : Gal(Ω/F) => σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := (stabilizer_isOpen_of_isIntegral (K := F) x).preimage
    (show Continuous (fun τ : Gal(Ω/F) => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hσ : σ ∈ (fun τ : Gal(Ω/F) => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer Gal(Ω/F) x : Set Gal(Ω/F)) := by
    simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  exact σ.symm_apply_eq.mp ht

theorem action_lc (x : RootOrbitUnits F L Ω) : IsLocallyConstant (fun σ : Gal(Ω/F) => σ • x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have h : ∀ᶠ τ in 𝓝 σ, ∀ i : L →ₐ[F] Ω, (coord (τ • x) i : Ω) = coord (σ • x) i := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(precompose_lc i).eventually_eq σ,
      (value_lc (F := F) (coord x (σ.symm.toAlgHom.comp i) : Ω)).eventually_eq σ] with τ ht he
    rw [coord_smul, coord_smul, ht]
    exact he
  exact h.mono fun _ ht => ext ht
end Topology

end RootOrbitUnits
end Langlands.Endoscopy.Weighted
