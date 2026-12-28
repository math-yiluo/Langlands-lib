import Langlands.Endoscopy.Weighted.HyperspecialDiscriminant
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Lie centralizers and unit discriminant under reduction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false

section Linear

variable {R K k V : Type*} [CommRing R] [Field K] [Field k] [Algebra R K] [Algebra R k]
  [AddCommGroup V] [Module R V]

private theorem range_baseChange_eq (A : Module.End R V) (S : Type*) [Field S] [Algebra R S] :
    (A.baseChange S).range = (A.range.subtype.baseChange S).range := by
  have hs : Function.Surjective (A.rangeRestrict.baseChange S) :=
    LinearMap.lTensor_surjective S (LinearMap.range_eq_top.mp A.range_rangeRestrict)
  rw [← LinearMap.range_comp_of_range_eq_top (A.range.subtype.baseChange S)
    (LinearMap.range_eq_top.mpr hs), ← LinearMap.baseChange_comp,
    LinearMap.subtype_comp_rangeRestrict]

/-- Over a PID the image is free. Its inclusion stays injective after flat
extension, while its rank may drop over the other field. -/
theorem finrank_ker_baseChange_le_of_flat [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Free R V] [Module.Finite R V] [Module.Flat R K] (A : Module.End R V) :
    Module.finrank K (A.baseChange K).ker ≤ Module.finrank k (A.baseChange k).ker := by
  have : Module.Free R A.range := Module.free_of_finite_type_torsion_free'
  have hi : Function.Injective (A.range.subtype.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) _ (Submodule.subtype_injective _)
  have hK := (A.baseChange K).finrank_range_add_finrank_ker
  have hk := (A.baseChange k).finrank_range_add_finrank_ker
  have hle := (A.range.subtype.baseChange k).finrank_range_le
  rw [range_baseChange_eq, LinearMap.finrank_range_of_inj hi, Module.finrank_baseChange,
    Module.finrank_baseChange] at hK
  rw [range_baseChange_eq, Module.finrank_baseChange] at hk
  rw [Module.finrank_baseChange] at hle
  omega

private theorem finrank_ker_conj {U W : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (e : U ≃ₗ[K] W) (A : Module.End K U) :
    Module.finrank K (e.conj A).ker = Module.finrank K A.ker := by
  have he : (e.conj A).ker = A.ker.map e.toLinearMap := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
      map_eq_zero_iff e e.injective, Submodule.mem_map_equiv, e.symm_apply_apply,
      LinearMap.mem_ker]
  rw [he, e.finrank_map_eq]

theorem finrank_ker_le_of_conj_baseChange [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Free R V] [Module.Finite R V] [Module.Flat R K]
    {U W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module k W]
    {B : Module.End K U} {C : Module.End k W}
    (A : Module.End R V) (e : K ⊗[R] V ≃ₗ[K] U) (e₀ : k ⊗[R] V ≃ₗ[k] W)
    (h : e.conj (A.baseChange K) = B) (h₀ : e₀.conj (A.baseChange k) = C) :
    Module.finrank K B.ker ≤ Module.finrank k C.ker := by
  rw [← h, ← h₀, finrank_ker_conj, finrank_ker_conj]
  exact finrank_ker_baseChange_le_of_flat A

theorem finrank_ker_le_of_charpoly_coeff_ne_zero {W : Type*} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (A : Module.End K W) {n : ℕ}
    (h : A.charpoly.coeff n ≠ 0) : Module.finrank K A.ker ≤ n := by
  have hi : A.ker ≤ A.ker.comap A := by
    intro y hy
    change A y ∈ A.ker
    rw [LinearMap.mem_ker.mp hy]
    exact A.ker.zero_mem
  have hz : (A.restrict hi : A.ker →ₗ[K] A.ker) = 0 :=
    LinearMap.ext fun v => Subtype.ext (LinearMap.mem_ker.mp v.property)
  by_contra hn
  apply h
  rw [FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ A.ker A hi, hz,
    LinearMap.charpoly_zero, Polynomial.coeff_X_pow_mul', ite_eq_right hn]

end Linear

section Discriminant

variable (F : Type*) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]

/-- Dimension of the Lie centralizer, computed as the nullity of the adjoint. -/
def lieCentralizerDimension (x : L) : ℕ :=
  Module.finrank F (LinearMap.ker (LieAlgebra.ad F L x))

variable {F} [FiniteDimensional F L] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L₀ : Type*} [LieRing L₀] [LieAlgebra (IsLocalRing.ResidueField ↥𝒪[F]) L₀]
  [FiniteDimensional (IsLocalRing.ResidueField ↥𝒪[F]) L₀]

theorem AdjointCharpolyReduction.factor_eq_one_iff_dimension {x : L} {y : L₀}
    (h : AdjointCharpolyReduction F x y)
    (hle : lieCentralizerDimension F x ≤ lieCentralizerDimension (IsLocalRing.ResidueField ↥𝒪[F]) y) :
    lieDiscriminantFactor F x = 1 ↔
      lieCentralizerDimension F x = lieCentralizerDimension (IsLocalRing.ResidueField ↥𝒪[F]) y ∧
        lieDiscriminant (IsLocalRing.ResidueField ↥𝒪[F]) y ≠ 0 := by
  rw [h.factor_eq_one_iff, lieDiscriminant_eq_signed_coeff, mul_ne_zero_iff]
  unfold lieCentralizerDimension at *
  constructor
  · intro hc
    have he := hle.antisymm (finrank_ker_le_of_charpoly_coeff_ne_zero _ hc)
    exact ⟨he, pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), he ▸ hc⟩
  · rintro ⟨he, _, hc⟩
    rw [he]
    exact hc

end Discriminant

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] (M : IntegralModel ↥𝒪[F] F G) [Smooth M.group.X.hom]

attribute [local instance] Lie.kernelRingLie Lie.kernelRingAlgebra

theorem model_lieCentralizerDimension_le (X : M.LieModule) :
    lieCentralizerDimension F (GenericLie.equiv ↥𝒪[F] G (M.lieMap X)) ≤
      lieCentralizerDimension (IsLocalRing.ResidueField ↥𝒪[F])
        (GenericLie.equiv ↥𝒪[F] M.specialFibre (M.lieReduction X)) := by
  have : Module.Finite ↥𝒪[F] M.LieModule := Lie.finite_lieKernel_of_smooth M.group
  have : Module.Projective ↥𝒪[F] M.LieModule := Lie.projective_lieKernel_of_smooth M.group
  have : Module.Flat ↥𝒪[F] M.LieModule := Module.Flat.of_projective
  have : Module.Free ↥𝒪[F] M.LieModule := Module.free_of_flat_of_isLocalRing
  let e : (GroupScheme.baseChange (algebraBaseMap ↥𝒪[F] F)).obj M.group ≅ G := M.genericIso
  let e₀ := M.specialFibreAlgebraBaseIso
  unfold lieCentralizerDimension
  exact finrank_ker_le_of_conj_baseChange (LieAlgebra.ad ↥𝒪[F] M.LieModule X)
    (Lie.smoothFibreEquiv e) (Lie.smoothFibreEquiv e₀)
    (Lie.smoothFibreEquiv_conj_ad e X) (Lie.smoothFibreEquiv_conj_ad e₀ X)

theorem hyperspecial_lieCentralizerDimension_le (x : Additive (lieKernel G F))
    (hx : x ∈ hyperspecialLattice M) :
    lieCentralizerDimension F x ≤ lieCentralizerDimension (IsLocalRing.ResidueField ↥𝒪[F])
      (hyperspecialReduction M x hx) := by
  let v : M.lieLattice := ⟨(GenericLie.equiv ↥𝒪[F] G).symm x, hx⟩
  have hv : M.lieMap (M.lieLatticeEquiv.symm v) = (GenericLie.equiv ↥𝒪[F] G).symm x :=
    congrArg Subtype.val (M.lieLatticeEquiv.apply_symm_apply v)
  have h := model_lieCentralizerDimension_le M (M.lieLatticeEquiv.symm v)
  rw [hv, LinearEquiv.apply_symm_apply] at h
  exact h

variable [LocallyOfFiniteType G.X.hom]

private local instance : LocallyOfFiniteType M.specialFibre.X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd M.group.X.hom
    (IntegralModel.residueBaseMap ↥𝒪[F]))
  infer_instance

/-- Unit discriminant means that the Lie centralizer dimension is unchanged
and the discriminant computed over the residue field is nonzero. -/
theorem hyperspecial_factor_eq_one_iff_dimension (x : Additive (lieKernel G F))
    (hx : x ∈ hyperspecialLattice M) :
    lieDiscriminantFactor F x = 1 ↔
      lieCentralizerDimension F x = lieCentralizerDimension (IsLocalRing.ResidueField ↥𝒪[F])
        (hyperspecialReduction M x hx) ∧
      lieDiscriminant (IsLocalRing.ResidueField ↥𝒪[F]) (hyperspecialReduction M x hx) ≠ 0 :=
  (hyperspecial_adjointCharpolyReduction M x hx).factor_eq_one_iff_dimension
    (hyperspecial_lieCentralizerDimension_le M x hx)

end Langlands.Endoscopy.Weighted
