import Langlands.BaseChange.RelativeInductionAutomorphism
import Langlands.Representation.Geometric.FlattenedIntersectionTransport

/-! # The σ-intertwiner on a flattened geometric coefficient -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (B.Levi D.Carrier) V)

local notation "E" => D.Carrier
local notation "C" => B.flatten S
local notation "eS" => flattenedLeviEquiv E B S
set_option quotPrecheck false in
local notation "J" => (T.normalizedRefinedJacquet B S ρ).comp (eS).toMonoidHom

/-- The entrywise intertwiner descends on the normalized refined Jacquet
module viewed as a representation of the flattened Levi. -/
def flattenedJacquetSigmaEquiv :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (_A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)),
      Representation.Equiv (J) ((J).comp (leviAut σ C).toMonoidHom) := by
  let := T.topology
  intro _ σ A
  let N := refinedUnipotent E B S
  let a := Jacquet.twistedCoinvariantsEquiv ρ N (leviAut σ B)
    (leviAut_mem_refinedUnipotent_iff σ B S) A.toLinearEquiv
    (fun g x => LinearMap.congr_fun (A.isIntertwining' g) x)
  refine Representation.Equiv.mk a ?_
  intro m
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective ρ N q
  have hm :
      (T.refinedLeviInverseHalfModulus B S (eS (leviAut σ C m)) : ℂ) =
        (T.refinedLeviInverseHalfModulus B S (eS m) : ℂ) := by
    have h := congrArg (fun a : ℂˣ => (a : ℂ)⁻¹)
      (relativeLeviHalfModulus_entrywise T B S σ m)
    change (T.refinedLeviHalfModulus B S (eS (leviAut σ C m)) : ℂ)⁻¹ =
      (T.refinedLeviHalfModulus B S (eS m) : ℂ)⁻¹ at h
    simpa only [T.refinedLeviInverseHalfModulus_apply,
      T.refinedLeviHalfModulus_apply] using h
  change a (T.normalizedRefinedJacquet B S ρ (eS m) (refinedJacquetMk B S ρ x)) =
    T.normalizedRefinedJacquet B S ρ (eS (leviAut σ C m)) (refinedJacquetMk B S ρ (A x))
  rw [T.normalizedRefinedJacquet_mk, T.normalizedRefinedJacquet_mk, map_smul,
    hm, flattenedLeviEquiv_entrywise_val]
  change (T.refinedLeviInverseHalfModulus B S (eS m) : ℂ) •
    refinedJacquetMk B S ρ (A (ρ (eS m).val x)) = _
  rw [show A (ρ (eS m).val x) = ρ (leviAut σ B (eS m).val) (A x) from
    LinearMap.congr_fun (A.isIntertwining' (eS m).val) x]

/-- The equivalence has the same underlying action as the Jacquet map
on the geometric filtration pieces. -/
theorem flattenedJacquetSigmaEquiv_apply :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) (q : RefinedJacquetModule B S ρ),
      flattenedJacquetSigmaEquiv T B S ρ σ A q =
        refinedJacquetEntrywiseMap σ B S A.toIntertwiningMap q := by
  let := T.topology
  intro _ σ A q
  obtain ⟨x, rfl⟩ := Jacquet.mk_surjective ρ (refinedUnipotent E B S) q
  rfl

section Intersection

variable (K : BlockShape n) (R : BlockRefinement K) (w : Equiv.Perm (Fin n))
  (hS : sourceLevi D.Carrier B K w = refinedLevi D.Carrier B S)
  (hR : sourceLevi D.Carrier K B w⁻¹ = refinedLevi D.Carrier K R)

local notation "D'" => K.flatten R
local notation "eR" => flattenedLeviEquiv E K R
local notation "wL" => flattenedIntersectionConjugation E B K w S R hS hR
local notation "ω" => refinedIntersectionTransport E B K w S R hS hR
  (T.normalizedRefinedJacquet B S ρ)

omit [TopologicalSpace F] in
private theorem flattenedIntersectionConjugation_entrywise
    (σ : E ≃ₐ[F] E) (m : (C).Levi E) :
    wL (leviAut σ C m) = leviAut σ D' (wL m) := by
  apply (K.flatten R).leviEmbedding_injective E
  rw [← entrywiseAut_leviEmbedding]
  simp only [flattenedIntersectionConjugation_embedding, ← entrywiseAut_leviEmbedding,
    map_mul, map_inv, entrywiseAut_permutation]

/-- The transported geometric coefficient on the flattened target Levi
has the same σ-intertwiner as the source normalized Jacquet quotient. -/
def geometricCoefficientSigmaEquiv :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (_A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)),
      Representation.Equiv ((ω).comp (eR).toMonoidHom)
        (((ω).comp (eR).toMonoidHom).comp (leviAut σ D').toMonoidHom) := by
  let := T.topology
  intro _ σ A
  let a := flattenedJacquetSigmaEquiv T B S ρ σ A
  refine Representation.Equiv.mk a.toLinearEquiv ?_
  intro m
  have he : (wL).symm (leviAut σ D' m) = leviAut σ C ((wL).symm m) := by
    apply (wL).injective
    rw [flattenedIntersectionConjugation_entrywise, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  have hcoord (x : (D').Levi E) :
      MulEquiv.subgroupCongr hS
          ((intersectionLeviConjugation E B K w).symm
            (MulEquiv.subgroupCongr hR.symm (eR x))) =
        eS ((wL).symm x) := by
    apply Subtype.ext
    change _ = ((eS) ((eS).symm
      ((MulEquiv.subgroupCongr hS.symm).symm
        ((intersectionLeviConjugation E B K w).symm
          ((MulEquiv.subgroupCongr hR).symm (eR x)))))).val
    rw [MulEquiv.apply_symm_apply]
    rfl
  change a.toLinearMap ∘ₗ T.normalizedRefinedJacquet B S ρ
      (MulEquiv.subgroupCongr hS ((intersectionLeviConjugation E B K w).symm
        (MulEquiv.subgroupCongr hR.symm (eR m)))) =
    T.normalizedRefinedJacquet B S ρ
      (MulEquiv.subgroupCongr hS ((intersectionLeviConjugation E B K w).symm
        (MulEquiv.subgroupCongr hR.symm (eR (leviAut σ D' m))))) ∘ₗ a.toLinearMap
  rw [hcoord, hcoord, he]
  exact a.isIntertwining' ((wL).symm m)

theorem geometricCoefficientSigmaEquiv_apply :
    letI := T.topology
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) (q : RefinedJacquetModule B S ρ),
      geometricCoefficientSigmaEquiv T B S ρ K R w hS hR σ A q =
        refinedJacquetEntrywiseMap σ B S A.toIntertwiningMap q := by
  let := T.topology
  intro _ σ A q
  exact flattenedJacquetSigmaEquiv_apply T B S ρ σ A q

end Intersection

end Langlands.BaseChange.TwistedLeviPaleyWiener
