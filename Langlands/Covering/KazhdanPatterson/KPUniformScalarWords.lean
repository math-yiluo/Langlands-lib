import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Covering.KazhdanPatterson.RefinedCoveredInnerScalar
import Langlands.Covering.KazhdanPatterson.KPUniformCoarseInductionJacquet

/-! # Block scalars on representations of the uniform covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

variable {m d : ℕ} (hd : 0 < d)
  (mU : KPShapeComparison (K := K) (H := H) (c := c) (BlockShape.uniform m d hd)) (a : Fˣ)

local notation "BU" => BlockShape.uniform m d hd
local notation "IU" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)
local notation "eU" => kpShapeLeviEquiv (𝒢 (m * d)) (D (m * d))
  (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))
  (kpRootShape_leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))

variable (D) in
/-- The lifted `n`-th power of the scalar `a` in block `i` of the uniform covered Levi, read on the
standard covered Levi of its root set. -/
def kpUniformScalar (i : Fin m) : kpStandardLevi (𝒢 (m * d)) IU :=
  letI := (D (m * d)).topology
  (eU).symm (coveredLeviBlockScalarPower BU (𝒢 (m * d)) (fun i => K ((BU).size i)) H c mU n i a)

/-- The lifted block scalar of block `i` acts on `X` by the scalar `μ`. -/
def HasKPScalarAt (X : letI := (D (m * d)).topology;
      SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU)) (i : Fin m) (μ : ℂ) : Prop :=
  letI := (D (m * d)).topology
  ∀ v : X, X.representation (kpUniformScalar D hd mU a i) v = μ • v

/-- A block scalar passes along isomorphisms. -/
theorem HasKPScalarAt.of_iso
    {X X' : letI := (D (m * d)).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU)}
    (e : X ≅ X') {i : Fin m} {μ : ℂ} (h : HasKPScalarAt hd mU a X i μ) :
    HasKPScalarAt hd mU a X' i μ := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  unfold HasKPScalarAt at h ⊢
  intro v
  have hv : SmoothRep.hom e.hom (SmoothRep.hom e.inv v) = v := by
    change SmoothRep.hom (e.inv ≫ e.hom) v = v
    rw [e.inv_hom_id]
    rfl
  rw [← hv, ← (SmoothRep.hom e.hom).isIntertwining, h, map_smul]

/-- A block scalar of a representation is a block scalar of each of its subquotients. -/
theorem HasKPScalarAt.of_isSubquotient
    {X W : letI := (D (m * d)).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU)}
    (hX : letI := (D (m * d)).topology; SmoothRep.IsSubquotient X W) {i : Fin m} {μ : ℂ} (h : HasKPScalarAt hd mU a W i μ) :
    HasKPScalarAt hd mU a X i μ := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  obtain ⟨S, ι, q, hι, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp hX
  unfold HasKPScalarAt at h ⊢
  intro v
  obtain ⟨w, rfl⟩ := hq v
  have hw : S.representation (kpUniformScalar D hd mU a i) w = μ • w := by
    apply hι
    rw [(SmoothRep.hom ι).isIntertwining, h, map_smul]
  rw [← (SmoothRep.hom q).isIntertwining, hw, map_smul]

/-- On a nonzero representation a block acts by at most one scalar. -/
theorem HasKPScalarAt.eq_of_nontrivial
    {X : letI := (D (m * d)).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU)}
    [hX : Nontrivial X] {i : Fin m} {μ μ' : ℂ} (h : HasKPScalarAt hd mU a X i μ)
    (h' : HasKPScalarAt hd mU a X i μ') : μ = μ' := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  unfold HasKPScalarAt at h h'
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have := (h v).symm.trans (h' v)
  rw [← sub_eq_zero, ← sub_smul] at this
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)

include hA in
/-- On a block-permutation word, block `i` carries the scalar of block `p i`. -/
theorem HasKPScalarAt.kpUniformWord
    {X : letI := (D (m * d)).topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi (𝒢 (m * d)) IU)}
    (p : Equiv.Perm (Fin m)) {i : Fin m} {μ : ℂ} (h : HasKPScalarAt hd mU a X (p i) μ) :
    HasKPScalarAt hd mU a (kpUniformWord hd (𝒢 (m * d)) (D (m * d)) X p) i μ := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  let : IsTopologicalGroup (𝒢 (m * d)).Extension := (D (m * d)).isTopologicalGroup
  unfold HasKPScalarAt at h ⊢
  intro v
  change X.representation (Aubert.General.conjugationEquiv (kpUniformPermutationLift hd _ p)
    (kpUniformPermutationLift_normalizes_standard hd _ p) (kpUniformScalar D hd mU a i)) v = _
  have hz : Aubert.General.conjugationEquiv (kpUniformPermutationLift hd _ p)
      (kpUniformPermutationLift_normalizes_standard hd _ p) (kpUniformScalar D hd mU a i) =
      kpUniformScalar D hd mU a (p i) := by
    apply Subtype.ext
    simp only [Aubert.General.conjugationEquiv_apply, kpUniformScalar, kpShapeLeviEquiv_symm_coe]
    exact kpUniformPermutationLift_inv_conj_blockScalarPower hd (𝒢 (m * d))
      (fun i => K ((BU).size i)) H c mU hA p i a
  rw [hz]
  exact h v

/-- The reading of a metaplectic tensor product on the uniform covered Levi carries, in block `i`,
the scalar by which the lifted `n`-th power of `a` acts on its `i`-th factor. -/
theorem hasKPScalarAt_of_tensor (hm : 0 < m)
    (lam : Fin m → KPFamilyRep K H c ε D d) (ω : Subgroup.center (𝒢 (m * d)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (m * d)) (D (m * d)).topology ε BU)
    (hτ : IsGenuineMetaplecticTensorProduct BU n (𝒢 (m * d)) hn (D (m * d)) ε
      (fun i => K ((BU).size i)) H c mU hA (fun i => D ((BU).size i)) hm lam ω τ)
    (i : Fin m) (μ : ℂ)
    (hμ : letI := (D d).topology; ∀ v : (lam i).obj,
      (lam i).obj.representation (coverScalarPower (𝒢 d) n a) v = μ • v) :
    letI := (D (m * d)).topology
    HasKPScalarAt hd mU a (SmoothRep.pullback (eU) τ.obj) i μ := by
  let : TopologicalSpace (𝒢 (m * d)).Extension := (D (m * d)).topology
  unfold HasKPScalarAt
  intro v
  change τ.obj.representation ((eU) ((eU).symm _)) v = μ • v
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact hτ.blockScalarPower_action (BU) n _ hn (D (m * d)) ε (fun _ => K d) H c mU hA
    (fun _ => D d) hm i a μ hμ v

end Family

end Langlands.KazhdanPatterson
