import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Induction.StructuralProof

/-!
# Frobenius reciprocity for normalized parabolic induction of actual subgroups

For an actual semidirect decomposition `P = M ⋉ U` with `U` closed and unimodular, maps from a
smooth representation `π` of `G` to the normalized induction of a smooth representation `τ` of
`M` are the maps from the normalized Jacquet module of `π` to `τ`.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}
  (dP : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hδ : IsUnimodularModulus U hU)

section Descent

variable (π : SmoothRep.{0, u, u} ℂ G) (τ : SmoothRep.{0, u, u} ℂ M)

local notation "κ" => HaarModulus.closedInverseHalfCharacter U hU M dP.levi_le_normalizer
local notation "χM" => HaarModulus.closedHalfCharacter U hU M dP.levi_le_normalizer
local notation "χP" => HaarModulus.closedHalfCharacter U hU P dP.le_normalizer

theorem closedInverseHalf_mul_closedHalf (m : M) :
    ((κ m : ℂˣ) : ℂ) * ((χM m : ℂˣ) : ℂ) = 1 := by
  rw [← Units.val_mul]
  simp [HaarModulus.closedHalfCharacter, HaarModulus.closedInverseHalfCharacter,
    Jacquet.inverseHalfCharacter]

include hδ in
/-- In the actual `U`-coinvariants, `π(p) v` and `δ^{1/2}(p)` times the normalized Jacquet
action of the Levi part of `p` on the class of `v` agree. -/
theorem jacquetMk_parabolic (p : P) (v : π) :
    Jacquet.Localization.mk π.representation U 1 (π.representation p v) =
      ((χP p : ℂˣ) : ℂ) • ((jacquetFunctor dP hU).obj π).representation (dP.projection p)
        (Jacquet.Localization.mk π.representation U 1 v) := by
  let m := dP.projection p
  let w : U := ⟨((m : M) : G)⁻¹ * (p : G), dP.projection_inv_mul_mem p⟩
  have hpu : (p : G) = (m : G) * (w : G) := by simp [w]
  have hv : Jacquet.Localization.mk π.representation U 1 (π.representation p v) =
      Jacquet.Localization.mk π.representation U 1 (π.representation m v) := by
    rw [hpu, map_mul, Module.End.mul_apply]
    have hrel := Jacquet.Localization.relations_stable π.representation U 1 M
      dP.levi_le_normalizer (Jacquet.Localization.isInvariant_one U M dP.levi_le_normalizer) m
      (Jacquet.Localization.sub_mem_relations π.representation U 1 w v)
    rw [Jacquet.Localization.mk_eq_iff, ← map_sub]
    simpa using hrel
  rw [hv]
  change _ = ((χP p : ℂˣ) : ℂ) • (((κ m : ℂˣ) : ℂ) •
    Jacquet.Localization.mk π.representation U 1 (π.representation (m : G) v))
  rw [smul_smul, closedHalfCharacter_eq_comp_projection dP hU hδ, MonoidHom.comp_apply,
    mul_comm, closedInverseHalf_mul_closedHalf dP hU, one_smul]

include hδ in
/-- A `P`-intertwiner into the inducing representation kills the `U`-relations. -/
theorem inducing_unipotent_apply
    (φ : Representation.IntertwiningMap (π.representation.comp P.subtype)
      (inducingRepresentation dP hU τ))
    (u : U) (v : π) :
    φ (π.representation u v) = ((1 : U →* ℂˣ) u : ℂ) • φ v := by
  have h := Representation.IntertwiningMap.isIntertwining _ _ φ ⟨u, dP.unipotent_le u.2⟩ v
  change φ (π.representation u v) = _ at h
  rw [h]
  change ((χP ⟨u, dP.unipotent_le u.2⟩ : ℂˣ) : ℂ) •
      τ.representation (dP.projection ⟨u, dP.unipotent_le u.2⟩) (φ v) = _
  rw [closedHalfCharacter_unipotent dP hU hδ u, dP.projection_unipotent]
  simp

include hδ in
/-- Descent of a `P`-intertwiner into the inducing representation to the normalized Jacquet
module. -/
def frobeniusDescend
    (φ : Representation.IntertwiningMap (π.representation.comp P.subtype)
      (inducingRepresentation dP hU τ)) :
    ((jacquetFunctor dP hU).obj π).representation.IntertwiningMap τ.representation where
  toLinearMap := Jacquet.Localization.lift π.representation U 1 φ.toLinearMap
    (inducing_unipotent_apply dP hU hδ π τ φ)
  isIntertwining' m := by
    apply Jacquet.Localization.hom_ext
    apply LinearMap.ext
    intro v
    have hf := inducing_unipotent_apply dP hU hδ π τ φ
    change Jacquet.Localization.lift π.representation U 1 φ.toLinearMap hf
        (((κ m : ℂˣ) : ℂ) •
          Jacquet.Localization.mk π.representation U 1 (π.representation (m : G) v)) =
      τ.representation m (Jacquet.Localization.lift π.representation U 1 φ.toLinearMap hf
        (Jacquet.Localization.mk π.representation U 1 v))
    rw [map_smul, Jacquet.Localization.lift_mk, Jacquet.Localization.lift_mk]
    have h := Representation.IntertwiningMap.isIntertwining _ _ φ ⟨m, dP.levi_le m.2⟩ v
    change φ (π.representation (m : G) v) = _ at h
    change ((κ m : ℂˣ) : ℂ) • φ (π.representation (m : G) v) = τ.representation m (φ v)
    rw [h]
    change ((κ m : ℂˣ) : ℂ) • (((χP ⟨m, dP.levi_le m.2⟩ : ℂˣ) : ℂ) •
      τ.representation (dP.projection ⟨m, dP.levi_le m.2⟩) (φ v)) = _
    rw [closedHalfCharacter_levi dP hU, dP.projection_levi, smul_smul,
      closedInverseHalf_mul_closedHalf dP hU, one_smul]

include hδ in
/-- A Jacquet-module intertwiner, composed with the quotient map, is a `P`-intertwiner into the
inducing representation. -/
def frobeniusAscend
    (ψ : ((jacquetFunctor dP hU).obj π).representation.IntertwiningMap τ.representation) :
    Representation.IntertwiningMap (π.representation.comp P.subtype)
      (inducingRepresentation dP hU τ) where
  toLinearMap := ψ.toLinearMap ∘ₗ Jacquet.Localization.mk π.representation U 1
  isIntertwining' p := by
    apply LinearMap.ext
    intro v
    change ψ (Jacquet.Localization.mk π.representation U 1 (π.representation p v)) =
      ((χP p : ℂˣ) : ℂ) • τ.representation (dP.projection p)
        (ψ (Jacquet.Localization.mk π.representation U 1 v))
    rw [jacquetMk_parabolic dP hU hδ π p v, map_smul]
    congr 1
    exact Representation.IntertwiningMap.isIntertwining _ _ ψ (dP.projection p)
      (Jacquet.Localization.mk π.representation U 1 v)

include hδ in
/-- Descent along the `U`-coinvariants, as a linear equivalence. -/
def frobeniusDescentEquiv :
    Representation.IntertwiningMap (π.representation.comp P.subtype)
      (inducingRepresentation dP hU τ) ≃ₗ[ℂ]
      ((jacquetFunctor dP hU).obj π).representation.IntertwiningMap τ.representation where
  toFun := frobeniusDescend dP hU hδ π τ
  invFun := frobeniusAscend dP hU hδ π τ
  map_add' _ _ := by
    apply Representation.IntertwiningMap.ext
    apply Jacquet.Localization.hom_ext
    rfl
  map_smul' _ _ := by
    apply Representation.IntertwiningMap.ext
    apply Jacquet.Localization.hom_ext
    rfl
  left_inv _ := rfl
  right_inv ψ := by
    apply Representation.IntertwiningMap.ext
    apply Jacquet.Localization.hom_ext
    rfl

end Descent

/-- Morphisms of smooth representations are the equivariant linear maps, as a linear
equivalence. -/
def homIntertwiningEquiv {H : Type u} [Group H] [TopologicalSpace H]
    (A B : SmoothRep.{0, u, u} ℂ H) :
    (A ⟶ B) ≃ₗ[ℂ] A.representation.IntertwiningMap B.representation where
  toFun f := SmoothRep.hom f
  invFun f := SmoothRep.ofHom f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

include hδ in
/-- Frobenius reciprocity for normalized parabolic induction of actual subgroups:
`Hom_G(π, i τ) ≃ Hom_M(r π, τ)`, by evaluation at `1` descended to the `U`-coinvariants. -/
def normalizedFrobeniusEquiv (π : SmoothRep.{0, u, u} ℂ G) (τ : SmoothRep.{0, u, u} ℂ M) :
    (π ⟶ (normalizedInductionFunctor.{u, u} dP hU).obj τ) ≃ₗ[ℂ]
      ((jacquetFunctor.{u, u} dP hU).obj π ⟶ τ) :=
  let e₁ : (π ⟶ (normalizedInductionFunctor.{u, u} dP hU).obj τ) ≃ₗ[ℂ]
      π.representation.IntertwiningMap
        (Induction.smoothInduced P (inducingRepresentation dP hU τ)) :=
    homIntertwiningEquiv π ((normalizedInductionFunctor.{u, u} dP hU).obj τ)
  let e₂ : π.representation.IntertwiningMap
        (Induction.smoothInduced P (inducingRepresentation dP hU τ)) ≃ₗ[ℂ]
      Representation.IntertwiningMap (π.representation.comp P.subtype)
        (inducingRepresentation dP hU τ) :=
    Induction.smoothFrobeniusEquiv P π.representation (inducingRepresentation dP hU τ)
      π.isSmooth
  let e₃ : Representation.IntertwiningMap (π.representation.comp P.subtype)
        (inducingRepresentation dP hU τ) ≃ₗ[ℂ]
      ((jacquetFunctor dP hU).obj π).representation.IntertwiningMap τ.representation :=
    frobeniusDescentEquiv dP hU hδ π τ
  let e₄ : ((jacquetFunctor dP hU).obj π).representation.IntertwiningMap τ.representation
      ≃ₗ[ℂ] ((jacquetFunctor.{u, u} dP hU).obj π ⟶ τ) :=
    (homIntertwiningEquiv ((jacquetFunctor.{u, u} dP hU).obj π) τ).symm
  e₁.trans (e₂.trans (e₃.trans e₄))

include hδ in
/-- The rank of the intertwiners into a normalized induced representation is the rank of the
intertwiners out of the normalized Jacquet module. -/
theorem rank_hom_normalizedInduction (π : SmoothRep.{0, u, u} ℂ G)
    (τ : SmoothRep.{0, u, u} ℂ M) :
    Module.rank ℂ (π ⟶ (normalizedInductionFunctor.{u, u} dP hU).obj τ) =
      Module.rank ℂ ((jacquetFunctor.{u, u} dP hU).obj π ⟶ τ) :=
  (normalizedFrobeniusEquiv dP hU hδ π τ).rank_eq

end Langlands.Aubert.General
