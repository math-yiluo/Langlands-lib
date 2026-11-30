import Langlands.BaseChange.TwistedCharacter.BruhatSupport
import Langlands.BaseChange.TwistedCharacter.StableLanglandsData
import Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily
import Langlands.BaseChange.TwistedPseudoCoefficientInterpolation
import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.Representation.Geometric.ParabolicOrbitCoefficientComparison
import Langlands.Representation.Geometric.SupportAutomorphism
import Langlands.Representation.Induction.CompactAutomorphism

/-! # Entrywise automorphisms of the parabolic orbit data -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange

open GeneralLinear Geometric Induction QuotientIntegration

universe u v z z'

section Algebraic

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

/-- Conjugation by the selected permutation commutes with the entrywise action. -/
theorem conjugatedLeviMap_leviAut (m : B.Levi E) :
    conjugatedLeviMap E B w (leviAut σ B m) =
      entrywiseAut σ n (conjugatedLeviMap E B w m) := by
  change permutation n E w * B.leviEmbedding E (leviAut σ B m) * (permutation n E w)⁻¹ =
    entrywiseAut σ n (permutation n E w * B.leviEmbedding E m * (permutation n E w)⁻¹)
  rw [map_mul, map_mul, map_inv, entrywiseAut_permutation, entrywiseAut_leviEmbedding]

theorem leviAut_mem_sourceParabolic_iff (m : B.Levi E) :
    leviAut σ B m ∈ sourceParabolic E B C w ↔ m ∈ sourceParabolic E B C w := by
  change conjugatedLeviMap E B w (leviAut σ B m) ∈ C.parabolic E ↔
    conjugatedLeviMap E B w m ∈ C.parabolic E
  rw [conjugatedLeviMap_leviAut, entrywiseAut_mem_parabolic_iff]

end Algebraic

section Fields

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

theorem leviAut_mem_sourceUnipotent_iff (m : B.Levi E) :
    leviAut σ B m ∈ sourceUnipotent E B C w ↔ m ∈ sourceUnipotent E B C w := by
  change conjugatedLeviMap E B w (leviAut σ B m) ∈ C.unipotentSubgroup E ↔
    conjugatedLeviMap E B w m ∈ C.unipotentSubgroup E
  rw [conjugatedLeviMap_leviAut, TwistedVanDijk.entrywiseAut_mem_unipotentSubgroup_iff]

end Fields

section Continuous

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [TopologicalSpace E] [Algebra F E] [IsModuleTopology F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

local notation "α" => entrywiseContinuousAut σ n
local notation "hpar" => entrywiseAut_mem_parabolic_iff σ

/-- The restriction of the continuous entrywise action to the standard parabolic. -/
abbrev entrywiseParabolicAut : C.parabolic E ≃ₜ* C.parabolic E :=
  subgroupAutomorphism (C.parabolic E) α (hpar C)

local notation "αC" => entrywiseParabolicAut σ C

/-- Periodicity passes to the actual parabolic subgroup under its inclusion. -/
theorem entrywiseParabolicAut_iterate {l : ℕ} (hσ : σ ^ l = 1) (q : C.parabolic E) :
    (⇑αC)^[l] q = q := by
  have hs : Function.Semiconj ((C.parabolic E).subtype : C.parabolic E → GeneralLinear n E)
      (⇑αC) (⇑α) := fun _ => rfl
  apply Subtype.ext
  refine (hs.iterate_right l q).trans ?_
  change (⇑(entrywiseAut σ n))^[l] (q : GeneralLinear n E) = q
  rw [entrywiseAut_iterate_eq_pow, hσ, entrywiseAut_one_apply]

theorem leviProjection_entrywiseParabolicAut (q : C.parabolic E) :
    C.leviProjection E (αC q) = leviAut σ C (C.leviProjection E q) :=
  leviProjection_parabolicAut σ C q

theorem leviInParabolic_leviAut (m : C.Levi E) :
    C.leviInParabolic E (leviAut σ C m) = αC (C.leviInParabolic E m) :=
  Subtype.ext (entrywiseAut_leviEmbedding σ C m).symm

theorem parabolicOrbitStages_mem_entrywiseParabolicAut_iff (q : C.parabolic E) :
    αC q ∈ parabolicOrbitStages E B C w ↔ q ∈ parabolicOrbitStages E B C w := by
  change C.leviProjection E (αC q) ∈ sourceParabolic E C B w⁻¹ ↔
    C.leviProjection E q ∈ sourceParabolic E C B w⁻¹
  rw [leviProjection_entrywiseParabolicAut, leviAut_mem_sourceParabolic_iff]

theorem parabolicOrbitStabilizer_mem_entrywiseParabolicAut_iff (q : C.parabolic E) :
    αC q ∈ parabolicOrbitStabilizer E B C w ↔ q ∈ parabolicOrbitStabilizer E B C w :=
  orbitStabilizer_subgroupAutomorphism_mem_iff α (hpar B) (hpar C)
    (entrywiseAut_permutation σ w) q

local notation "H" => parabolicOrbitStabilizer E B C w
local notation "hH" => parabolicOrbitStabilizer_mem_entrywiseParabolicAut_iff σ B C w

theorem parabolicOrbitToSourceLevi_subgroupAutomorphism (q : H) :
    parabolicOrbitToSourceLevi E B C w (subgroupAutomorphism H αC hH q) =
      leviAut σ B (parabolicOrbitToSourceLevi E B C w q) := by
  change B.leviProjection E (stabilizerToInducing (B.parabolic E) (C.parabolic E)
    (permutation n E w) (orbitStabilizerAutomorphism α (hpar B) (hpar C)
      (entrywiseAut_permutation σ w) q)) =
    leviAut σ B (B.leviProjection E (stabilizerToInducing (B.parabolic E) (C.parabolic E)
      (permutation n E w) q))
  rw [stabilizerToInducing_orbitStabilizerAutomorphism]
  exact leviProjection_entrywiseParabolicAut σ B _

variable {V : Type z} [AddCommGroup V] [Module ℂ V]
  {W : Type z'} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (B.Levi E) V} {τ : Representation ℂ (B.Levi E) W}

/-- An intertwiner into the entrywise pullback restricts to the orbit coefficient,
including any invariant source character. -/
def parabolicOrbitCoefficientIntertwiner (χ : B.Levi E →* ℂˣ)
    (hχ : ∀ m, χ (leviAut σ B m) = χ m)
    (A : ρ.IntertwiningMap (τ.comp (leviAut σ B).toMonoidHom)) :
    (parabolicOrbitCoefficient E B C w χ ρ).IntertwiningMap
      (automorphismInducing H αC hH (parabolicOrbitCoefficient E B C w χ τ)) where
  toLinearMap := A.toLinearMap
  isIntertwining' q := LinearMap.ext fun x => by
    let m := parabolicOrbitToSourceLevi E B C w q
    let m' := parabolicOrbitToSourceLevi E B C w (subgroupAutomorphism H αC hH q)
    change A ((χ m : ℂ) • ρ m x) = (χ m' : ℂ) • τ m' (A x)
    rw [show m' = leviAut σ B m from parabolicOrbitToSourceLevi_subgroupAutomorphism σ B C w q,
      hχ, map_smul]
    exact congrArg ((χ m : ℂ) • ·) (LinearMap.congr_fun (A.isIntertwining' m) x)

end Continuous

end Langlands.BaseChange
