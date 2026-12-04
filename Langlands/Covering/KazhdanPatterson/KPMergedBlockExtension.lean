import Langlands.Covering.KazhdanPatterson.KPMergedBlockInclusion
import Langlands.Representation.Induction.HomomorphismExtension
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Category.FiniteIndexRestriction

/-!
# Relative induction of a block cover into a covered Levi

Let `M̃_I ⊆ M̃_J` be covered standard Levi subgroups of `GL_N`, and suppose that the block shape of
`I` refines the block shape of `J` only inside block `j`, where it is the shape of the roots
`I₂` of `GL` of the size of block `j`. The cover of block `j` maps into `M̃_J` by a homomorphism
`ι`; this module shows that, when the covered Levi `M̃_{J₂}` of that block cover is the whole
cover, the relative induction `i^{J₂}_{I₂} Y` of an irreducible representation `Y` of `M̃_{I₂}`
maps injectively into the restriction of `i^J_I X` along `ι`, as soon as `Y` embeds into the
restriction of `X` along the block inclusion.

Write `P = P̃_I ∩ M̃_J` and `Q = P̃_{I₂} ∩ M̃_{J₂}` for the relative parabolics, `pr_M` for the
Levi projection of `P`, and `δ_P` for its modulus. The map extends an induced function `φ` on
`M̃_{J₂}` to the function with value `δ_P(p)^{1/2} X(pr_M(p)) h(φ(g))` at `p ι(g)`. It is well
defined since `M̃_J = P · ι(M̃_{J₂})`, `ι⁻¹(P) = Q`, and the Levi projections and half moduli of
`P` and `Q` correspond under `ι`. Smoothness uses the determinant-power presentation of `M̃_J`
and the irreducibility of `Y`: the tuples with trivial block `j` commute with the image of
block `j`, and `Y` is spanned by the orbit of any nonzero vector.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (IsSemidirectDecomposition subgroupOfContinuousEquiv)

attribute [local instance] trivialCoefficientAction

universe u uV uW

section Generic

/-- The positive half modulus depends only on the subgroups involved. -/
theorem closedHalfCharacter_congr {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {U U' M M' : Subgroup G}
    (hUU : U = U') (hMM : M = M') (hU : IsClosed (U : Set G)) (hU' : IsClosed (U' : Set G))
    (hMU : M ≤ Subgroup.normalizer (U : Set G)) (hMU' : M' ≤ Subgroup.normalizer (U' : Set G))
    (x : M) (x' : M') (hx : (x : G) = x') :
    HaarModulus.closedHalfCharacter U hU M hMU x =
      HaarModulus.closedHalfCharacter U' hU' M' hMU' x' := by
  subst hUU hMM
  obtain rfl : x = x' := Subtype.ext hx
  rfl

/-- The inducing representation acts by the half modulus times the action of the Levi
projection. -/
theorem inducingRepresentation_apply {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {P M U : Subgroup G}
    (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
    (A : SmoothRep.{0, _, uV} ℂ M) (p : P) (v : A) :
    Aubert.General.inducingRepresentation h hU A p v =
      ((HaarModulus.closedHalfCharacter U hU P h.le_normalizer p : ℂˣ) : ℂ) •
        A.representation (h.projection p) v :=
  rfl

end Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear N F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I J : Finset (Fin (N - 1))}
  (S : BlockRefinement (kpRootShape N J)) (hI : kpRootShape N I = (kpRootShape N J).flatten S)
  (κ : ∀ i : Fin (kpRootShape N J).length,
    CentralTwoCocycle (GeneralLinear ((kpRootShape N J).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (kpRootShape N J) κ H c) σ
    (MonoidHom.id _) ((kpRootShape N J).leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle (kpRootShape N J) κ H c i)))
  (j : Fin (kpRootShape N J).length)
  {I₂ : Finset (Fin ((kpRootShape N J).size j - 1))} (hI₂ : kpRootShape _ I₂ = S j)

set_option quotPrecheck false

local notation "Bc" => kpRootShape N J
local notation "σⱼ" => twistedBlockCocycle (kpRootShape N J) κ H c j
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Tp" => ∀ i, ↥(powerFactorPreimage (kpRootShape N J) n κ H c i)

/-- The inclusion of the cover of block `j` into `M̃_J`, restricted to a covered standard Levi
of that cover. -/
def mergedBlockInclusion (J₂ : Finset (Fin ((kpRootShape N J).size j - 1))) :
    kpStandardLevi σⱼ J₂ →* kpStandardLevi σ J :=
  (coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j).comp (kpStandardLevi σⱼ J₂).subtype

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include S hI hI₂ in
/-- The inclusion of block `j` carries `M̃_{I₂}` into `M̃_I`. -/
theorem mergedBlockInclusion_mem_kpStandardLevi (x : (σⱼ).Extension)
    (hx : x ∈ kpStandardLevi σⱼ I₂) :
    (coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j x : σ.Extension) ∈
      kpStandardLevi σ I := by
  have hx' : x ∈ leviPreimage (S j) σⱼ := by
    rw [← hI₂]
    exact hx
  have h := coveredLeviBlockInclusion_mem_refinedLevi (kpRootShape N J) S σ κ H c m j x hx'
  change _ ∈ leviPreimage (kpRootShape N I) σ
  rw [hI]
  exact h

/-- The inclusion of block `j` as a homomorphism `M̃_{I₂} →* M̃_I`. -/
def mergedBlockLeviInclusion : kpStandardLevi σⱼ I₂ →* kpStandardLevi σ I :=
  ((leviPreimage (kpRootShape N J) σ).subtype.comp
    ((coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j).comp
      (kpStandardLevi σⱼ I₂).subtype)).codRestrict _
    (fun x => mergedBlockInclusion_mem_kpStandardLevi σ S hI κ H c m j hI₂ x.val x.property)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem coe_mergedBlockLeviInclusion (x : kpStandardLevi σⱼ I₂) :
    (mergedBlockLeviInclusion σ S hI κ H c m j hI₂ x : σ.Extension) =
      coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j x :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include S hI hI₂ in
/-- An element of the cover of block `j` lies in `P̃_I` after inclusion exactly when it lies in
`P̃_{I₂}`. -/
theorem mergedBlockInclusion_mem_kpStandardParabolic_iff (x : (σⱼ).Extension) :
    (coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j x : σ.Extension) ∈
        kpStandardParabolic σ I ↔ x ∈ kpStandardParabolic σⱼ I₂ := by
  rw [mem_kpStandardParabolic, mem_kpStandardParabolic, hI, hI₂]
  exact coveredLeviBlockInclusion_mem_parabolic_iff (kpRootShape N J) S σ κ H c m j x

include S hI hI₂ in
/-- The inclusion of block `j` carries the lifted radical `Ũ_{I₂}` of the block cover into the
lifted radical `Ũ_I`. -/
theorem mergedBlockInclusion_mem_kpStandardUnipotent (x : (σⱼ).Extension)
    (hx : x ∈ kpStandardUnipotent σⱼ (Dᵢ j) hn I₂) :
    (coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j x : σ.Extension) ∈
      kpStandardUnipotent σ D hn I := by
  unfold kpStandardUnipotent at hx ⊢
  rw [hI₂] at hx
  rw [hI]
  exact coveredLeviBlockInclusion_mem_refinedCoveredRadical_of_mem (kpRootShape N J) S σ κ H c m j
    hn Dᵢ x hx

variable {J₂ : Finset (Fin ((kpRootShape N J).size j - 1))}

include S hI hI₂ in
/-- The Levi projection of `P̃_I ∩ M̃_J` at the image of an element of `P̃_{I₂} ∩ M̃_{J₂}` is the
image of its Levi projection. -/
theorem mergedBlockInclusion_projection (hIJ : I ⊆ J) (hI₂J₂ : I₂ ⊆ J₂)
    (q : (kpStandardParabolic σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂))
    (hq : mergedBlockInclusion σ κ H c m j J₂ q ∈
      (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J)) :
    (((kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ).projection ⟨_, hq⟩ :
        kpStandardLevi σ J) : σ.Extension) =
      coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j
        (((kpStandard_isSemidirectDecomposition_of_subset σⱼ (Dᵢ j) hn hI₂J₂).projection q :
          kpStandardLevi σⱼ J₂) : (σⱼ).Extension) := by
  let h₁ := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  let h₂ := kpStandard_isSemidirectDecomposition_of_subset σⱼ (Dᵢ j) hn hI₂J₂
  let p₂ := h₂.projection q
  have hmem : mergedBlockInclusion σ κ H c m j J₂ (p₂ : kpStandardLevi σⱼ J₂) ∈
      (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J) :=
    mergedBlockInclusion_mem_kpStandardLevi σ S hI κ H c m j hI₂
      ((p₂ : kpStandardLevi σⱼ J₂) : (σⱼ).Extension) p₂.property
  have hu : ((p₂ : kpStandardLevi σⱼ J₂) : (σⱼ).Extension)⁻¹ *
      ((q : kpStandardLevi σⱼ J₂) : (σⱼ).Extension) ∈ kpStandardUnipotent σⱼ (Dᵢ j) hn I₂ :=
    Subgroup.mem_subgroupOf.mp (h₂.projection_inv_mul_mem q)
  have key : h₁.projection ⟨_, hq⟩ = ⟨_, hmem⟩ := by
    rw [h₁.projection_eq_iff]
    have h3 := mergedBlockInclusion_mem_kpStandardUnipotent σ D hn S hI κ H c m Dᵢ j hI₂ _ hu
    rw [map_mul, map_inv] at h3
    exact h3
  exact congrArg (fun x : (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J) =>
    ((x : kpStandardLevi σ J) : σ.Extension)) key

include S hI hI₂ in
set_option maxHeartbeats 1200000 in
/-- The half modulus of `P̃_I ∩ M̃_J` at the image of an element of `P̃_{I₂} ∩ M̃_{J₂}` is the half
modulus of `P̃_{I₂} ∩ M̃_{J₂}`, when `M̃_{J₂}` is the whole cover of block `j`. -/
theorem mergedBlockInclusion_closedHalfCharacter (hIJ : I ⊆ J) (hI₂J₂ : I₂ ⊆ J₂)
    (hJ₂ : ∀ x, x ∈ kpStandardLevi σⱼ J₂)
    (q : (kpStandardParabolic σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂))
    (hq : mergedBlockInclusion σ κ H c m j J₂ q ∈
      (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle (kpRootShape N J) κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    letI : LocallyCompactSpace (GeneralLinear N F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F N
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear N F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F N
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : LocallyCompactSpace (kpStandardLevi σ J) :=
      (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
    letI : LocallyCompactSpace (GeneralLinear ((kpRootShape N J).size j) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F _
    letI : LocallyCompactSpace (σⱼ).Extension := (Dᵢ j).locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear ((kpRootShape N J).size j) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F _
    letI : NonarchimedeanGroup (σⱼ).Extension := (Dᵢ j).nonarchimedeanGroup
    letI : LocallyCompactSpace (kpStandardLevi σⱼ J₂) :=
      (kpStandardLevi_isClosed σⱼ (Dᵢ j) hn J₂).locallyCompactSpace
    HaarModulus.closedHalfCharacter ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J))
        ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
        ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J))
        (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ).le_normalizer ⟨_, hq⟩ =
      HaarModulus.closedHalfCharacter
        ((kpStandardUnipotent σⱼ (Dᵢ j) hn I₂).subgroupOf (kpStandardLevi σⱼ J₂))
        ((kpStandardUnipotent_isClosed σⱼ (Dᵢ j) hn I₂).preimage continuous_subtype_val)
        ((kpStandardParabolic σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂))
        (kpStandard_isSemidirectDecomposition_of_subset σⱼ (Dᵢ j) hn hI₂J₂).le_normalizer q := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle (kpRootShape N J) κ H c i).Extension :=
    fun i => (Dᵢ i).topology
  let : LocallyCompactSpace (GeneralLinear N F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F N
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear N F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F N
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ J) :=
    (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  let : LocallyCompactSpace (GeneralLinear ((kpRootShape N J).size j) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : LocallyCompactSpace (σⱼ).Extension := (Dᵢ j).locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear ((kpRootShape N J).size j) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F _
  let : NonarchimedeanGroup (σⱼ).Extension := (Dᵢ j).nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σⱼ J₂) :=
    (kpStandardLevi_isClosed σⱼ (Dᵢ j) hn J₂).locallyCompactSpace
  let h₁ := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  let h₂ := kpStandard_isSemidirectDecomposition_of_subset σⱼ (Dᵢ j) hn hI₂J₂
  have hU₁ : IsClosed (((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J) :
      Subgroup (kpStandardLevi σ J)) : Set (kpStandardLevi σ J)) :=
    (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  have hU₂ : IsClosed (((kpStandardUnipotent σⱼ (Dᵢ j) hn I₂).subgroupOf (kpStandardLevi σⱼ J₂) :
      Subgroup (kpStandardLevi σⱼ J₂)) : Set (kpStandardLevi σⱼ J₂)) :=
    (kpStandardUnipotent_isClosed σⱼ (Dᵢ j) hn I₂).preimage continuous_subtype_val
  have hδ₁ : Aubert.General.IsUnimodularModulus _ hU₁ :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU₁
      (Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ (kpStandardLevi_isClosed σ D hn J)
        (isLimitOfCompactSubgroups_kpStandardUnipotent σ D hn I))
  have hδ₂ : Aubert.General.IsUnimodularModulus _ hU₂ :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU₂
      (Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _
        (kpStandardLevi_isClosed σⱼ (Dᵢ j) hn J₂)
        (isLimitOfCompactSubgroups_kpStandardUnipotent σⱼ (Dᵢ j) hn I₂))
  -- the Levi element of the block cover
  let p₂ := h₂.projection q
  let x : (σⱼ).Extension := ((p₂ : kpStandardLevi σⱼ J₂) : (σⱼ).Extension)
  have hx : x ∈ leviPreimage (S j) σⱼ := by
    rw [← hI₂]
    exact p₂.property
  -- the left side: reduce to the Levi, then to the flattened Levi of the refinement
  have hL1 := DFunLike.congr_fun (Aubert.General.closedHalfCharacter_eq_comp_projection h₁ hU₁ hδ₁)
    ⟨_, hq⟩
  have hUR : (kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J) =
      refinedCoveredRadical (kpRootShape N J) S n hn (fun a => Subtype.ext a.property) σ := by
    unfold kpStandardUnipotent
    rw [hI]
    rfl
  have hML : (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J) =
      (leviPreimage ((kpRootShape N J).flatten S) σ).subgroupOf
        (leviPreimage (kpRootShape N J) σ) := by
    unfold kpStandardLevi
    rw [hI]
  have hval := mergedBlockInclusion_projection σ D hn S hI κ H c m Dᵢ j hI₂ hIJ hI₂J₂ q hq
  have hL2 := closedHalfCharacter_congr hUR hML hU₁
    ((kpParabolicTriple σ D hn ((kpRootShape N J).flatten S)).closed_U.preimage
      continuous_subtype_val)
    h₁.levi_le_normalizer
    (refinedCoveredDecomposition (kpRootShape N J) S σ D hn).levi_le_normalizer
    (h₁.projection ⟨_, hq⟩)
    ⟨coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j x,
      coveredLeviBlockInclusion_mem_refinedLevi (kpRootShape N J) S σ κ H c m j x hx⟩
    (Subtype.ext hval)
  have hL3 := refinedCoveredHalfCharacter_coveredLeviBlockInclusion (kpRootShape N J) S σ κ H c m
    j D hn Dᵢ x hx
  -- the right side: reduce to the Levi, then transport to the whole block cover
  have hR1 :=
    DFunLike.congr_fun (Aubert.General.closedHalfCharacter_eq_comp_projection h₂ hU₂ hδ₂) q
  let e : kpStandardLevi σⱼ J₂ ≃ₜ* (σⱼ).Extension :=
    { toFun := fun y => y.val
      invFun := fun y => ⟨y, hJ₂ y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hR2 := Aubert.General.GroupTransport.closedHalfCharacter_transport e
    (U := kpStandardUnipotent σⱼ (Dᵢ j) hn I₂) (M := kpStandardLevi σⱼ I₂)
    (U' := (kpStandardUnipotent σⱼ (Dᵢ j) hn I₂).subgroupOf (kpStandardLevi σⱼ J₂))
    (M' := (kpStandardLevi σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (kpStandardUnipotent_isClosed σⱼ (Dᵢ j) hn I₂) hU₂
    (kpStandard_isSemidirectDecomposition σⱼ (Dᵢ j) hn I₂).levi_le_normalizer
    h₂.levi_le_normalizer p₂
  have hUT : kpStandardUnipotent σⱼ (Dᵢ j) hn I₂ =
      (kpParabolicTriple σⱼ (Dᵢ j) hn (S j)).U := by
    unfold kpStandardUnipotent
    rw [hI₂]
  have hMT : kpStandardLevi σⱼ I₂ = (kpParabolicTriple σⱼ (Dᵢ j) hn (S j)).M := by
    change leviPreimage (kpRootShape _ I₂) σⱼ = _
    rw [hI₂]
    rfl
  have hR3 := closedHalfCharacter_congr hUT hMT (kpStandardUnipotent_isClosed σⱼ (Dᵢ j) hn I₂)
    (kpParabolicTriple σⱼ (Dᵢ j) hn (S j)).closed_U
    (kpStandard_isSemidirectDecomposition σⱼ (Dᵢ j) hn I₂).levi_le_normalizer
    (kpParabolicTriple σⱼ (Dᵢ j) hn (S j)).isSemidirectDecomposition.levi_le_normalizer
    (Aubert.General.GroupTransport.subgroupEquiv e (fun _ => Iff.rfl) p₂) ⟨x, hx⟩ rfl
  exact hL1.trans (hL2.trans (hL3.trans (hR3.symm.trans (hR2.symm.trans hR1.symm))))

set_option maxHeartbeats 4000000 in
/-- If the block shape of `I` refines that of `J` only inside block `j`, where it is the shape of
`I₂`, and the covered Levi `M̃_{J₂}` is the whole cover of block `j`, then an injective intertwiner
`h` from an irreducible representation `Y` of `M̃_{I₂}` to the restriction of `X` along the block
inclusion extends to an injective intertwiner from `i^{J₂}_{I₂} Y` to the restriction of
`i^J_I X` along the block inclusion. -/
theorem exists_injective_mergedBlockIntertwiner (hsingle : ∀ i, i ≠ j → (S i).length = 1)
    (hIJ : I ⊆ J) (hI₂J₂ : I₂ ⊆ J₂) (hJ₂ : ∀ x, x ∈ kpStandardLevi σⱼ J₂)
    (X : letI := D.topology; SmoothRep.{0, u, uV} ℂ (kpStandardLevi σ I))
    (Y : letI := (Dᵢ j).topology; SmoothRep.{0, u, uW} ℂ (kpStandardLevi σⱼ I₂))
    (hY : letI := (Dᵢ j).topology; Y.IsIrreducible)
    (h : Y →ₗ[ℂ] X) (hinj : Function.Injective h)
    (hh : letI := D.topology; letI := (Dᵢ j).topology;
      ∀ (g : kpStandardLevi σⱼ I₂) (w : Y), h (Y.representation g w) =
        X.representation (mergedBlockLeviInclusion σ S hI κ H c m j hI₂ g) (h w)) :
    letI := D.topology
    letI := (Dᵢ j).topology
    ∃ f : ((kpLeviInduction σⱼ (Dᵢ j) hn hI₂J₂).obj Y).representation.IntertwiningMap
        (((kpLeviInduction σ D hn hIJ).obj X).representation.comp
          (mergedBlockInclusion σ κ H c m j J₂)),
      Function.Injective f := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : ∀ i, TopologicalSpace (twistedBlockCocycle (kpRootShape N J) κ H c i).Extension :=
    fun i => (Dᵢ i).topology
  let : ∀ i, IsTopologicalGroup (twistedBlockCocycle (kpRootShape N J) κ H c i).Extension :=
    fun i => (Dᵢ i).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear N F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F N
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear N F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F N
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σ J) :=
    (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  let : LocallyCompactSpace (GeneralLinear ((kpRootShape N J).size j) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F _
  let : LocallyCompactSpace (σⱼ).Extension := (Dᵢ j).locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear ((kpRootShape N J).size j) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F _
  let : NonarchimedeanGroup (σⱼ).Extension := (Dᵢ j).nonarchimedeanGroup
  let : LocallyCompactSpace (kpStandardLevi σⱼ J₂) :=
    (kpStandardLevi_isClosed σⱼ (Dᵢ j) hn J₂).locallyCompactSpace
  let h₁ := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  let h₂ := kpStandard_isSemidirectDecomposition_of_subset σⱼ (Dᵢ j) hn hI₂J₂
  have hU₁ : IsClosed (((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J) :
      Subgroup (kpStandardLevi σ J)) : Set (kpStandardLevi σ J)) :=
    (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  have hU₂ : IsClosed (((kpStandardUnipotent σⱼ (Dᵢ j) hn I₂).subgroupOf (kpStandardLevi σⱼ J₂) :
      Subgroup (kpStandardLevi σⱼ J₂)) : Set (kpStandardLevi σⱼ J₂)) :=
    (kpStandardUnipotent_isClosed σⱼ (Dᵢ j) hn I₂).preimage continuous_subtype_val
  let e₁ := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIJ)
  let e₂ := subgroupOfContinuousEquiv (kpStandardLevi_mono σⱼ hI₂J₂)
  let ι := mergedBlockInclusion σ κ H c m j J₂
  -- the block inclusion meets the parabolic exactly in the inner parabolic
  have hQ : (kpStandardParabolic σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂) ≤
      ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J)).comap ι := fun q hq =>
    (mergedBlockInclusion_mem_kpStandardParabolic_iff σ S hI κ H c m j hI₂ q.val).mpr hq
  have hP : ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J)).comap ι ≤
      (kpStandardParabolic σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂) := fun q hq =>
    (mergedBlockInclusion_mem_kpStandardParabolic_iff σ S hI κ H c m j hI₂ q.val).mp hq
  -- compatibility of `h` with the inducing representations
  have hh' : ∀ (q : (kpStandardParabolic σⱼ I₂).subgroupOf (kpStandardLevi σⱼ J₂)) (w : Y),
      h (Aubert.General.inducingRepresentation h₂ hU₂ (SmoothRep.pullback e₂ Y) q w) =
        Aubert.General.inducingRepresentation h₁ hU₁ (SmoothRep.pullback e₁ X)
          ⟨ι q, hQ q.property⟩ (h w) := by
    intro q w
    refine (congrArg h (inducingRepresentation_apply h₂ hU₂ (SmoothRep.pullback e₂ Y) q w)).trans
      ((map_smul h _ _).trans ?_)
    refine Eq.trans ?_
      (inducingRepresentation_apply h₁ hU₁ (SmoothRep.pullback e₁ X) ⟨ι q, hQ q.property⟩
        (h w)).symm
    have hδ := mergedBlockInclusion_closedHalfCharacter σ D hn S hI κ H c m Dᵢ j hI₂ hIJ hI₂J₂ hJ₂
      q (hQ q.property)
    have hpr := mergedBlockInclusion_projection σ D hn S hI κ H c m Dᵢ j hI₂ hIJ hI₂J₂ q
      (hQ q.property)
    have hg : mergedBlockLeviInclusion σ S hI κ H c m j hI₂ (e₂ (h₂.projection q)) =
        e₁ (h₁.projection ⟨ι q, hQ q.property⟩) := Subtype.ext hpr.symm
    have hv : h ((SmoothRep.pullback e₂ Y).representation (h₂.projection q) w) =
        (SmoothRep.pullback e₁ X).representation (h₁.projection ⟨ι q, hQ q.property⟩) (h w) :=
      (hh (e₂ (h₂.projection q)) w).trans (congrArg (fun g => X.representation g (h w)) hg)
    rw [hv]
    exact congrArg (fun u : ℂˣ => (u : ℂ) • (SmoothRep.pullback e₁ X).representation
      (h₁.projection ⟨ι q, hQ q.property⟩) (h w)) hδ.symm
  -- every element of `M̃_J` is a product of an element of `P̃_I` and an image
  have hlevi_par : ∀ x : kpStandardLevi σ J,
      (x : σ.Extension) ∈ leviPreimage ((kpRootShape N J).flatten S) σ →
        x ∈ (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J) := by
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    apply (kpStandard_isSemidirectDecomposition σ D hn I).levi_le
    change _ ∈ leviPreimage (kpRootShape N I) σ
    rw [hI]
    exact hx
  have hfactor : ∀ x : kpStandardLevi σ J,
      ∃ p : (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J),
        ∃ g : kpStandardLevi σⱼ J₂, x = p * ι g := by
    intro x
    obtain ⟨y, hy, g, hxg⟩ :=
      exists_refinedLevi_mul_coveredLeviBlockInclusion (kpRootShape N J) S σ κ H c m j hsingle x
    exact ⟨⟨y, hlevi_par y (Subgroup.mem_subgroupOf.mp hy)⟩, ⟨g, hJ₂ g⟩, hxg⟩
  -- smoothness through the determinant-power presentation
  have hB : 0 < (kpRootShape N J).length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let π : Tp →* kpStandardLevi σ J := coarsePowerProjection (kpRootShape N J) n hA κ H c σ m hB
  have hπc : Continuous π :=
    continuous_coarsePowerProjection (kpRootShape N J) n hn hA κ H c σ m hB D Dᵢ
  let eP : powerLeviPreimage (kpRootShape N J) n σ ≃ₜ*
      coveredLeviPowerSubgroup (kpRootShape N J) n σ :=
    coveredLeviPowerEquivContinuous (kpRootShape N J) n σ D
  have hO : IsOpen ((coveredLeviPowerSubgroup (kpRootShape N J) n σ :
      Subgroup (leviPreimage (kpRootShape N J) σ)) : Set (leviPreimage (kpRootShape N J) σ)) :=
    OpenSubgroup.isOpen (coveredLeviPowerOpenSubgroup (kpRootShape N J) n σ hn D)
  have hπ : IsOpenMap π := by
    have h1 := (localAmbientPowerPresentation_isOpenQuotientMap (kpRootShape N J) n κ H c σ m hA
      hn D Dᵢ hB).isOpenMap
    have h2 := eP.toHomeomorph.isOpenMap
    have h3 := hO.isOpenMap_subtype_val
    exact h3.comp (h2.comp h1)
  let α : Tp →* kpStandardLevi σⱼ J₂ :=
    MonoidHom.codRestrict (((powerFactorPreimage (kpRootShape N J) n κ H c j).subtype).comp
      (Pi.evalMonoidHom (fun i => ↥(powerFactorPreimage (kpRootShape N J) n κ H c i)) j))
      _ (fun y => hJ₂ _)
  have hα : Continuous α := by
    have h0 : Continuous fun y : Tp =>
        ((y j : powerFactorPreimage (kpRootShape N J) n κ H c j) : (σⱼ).Extension) :=
      continuous_subtype_val.comp (continuous_apply j)
    exact continuous_induced_rng.2 h0
  let β₀ : Tp →* Tp := MonoidHom.pi fun i => if i = j then 1 else
    Pi.evalMonoidHom (fun i => ↥(powerFactorPreimage (kpRootShape N J) n κ H c i)) i
  have hβ₀j : ∀ y, β₀ y j = 1 := fun y => by simp [β₀]
  have hβ₀ne : ∀ y i, i ≠ j → β₀ y i = y i := fun y i hi => by simp [β₀, hi]
  have hβ₀c : Continuous β₀ := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = j
    · have hf : (fun y : Tp => β₀ y i) = fun _ => 1 := funext fun y => by
        rw [hi]
        exact hβ₀j y
      rw [hf]
      exact continuous_const
    · have hf : (fun y : Tp => β₀ y i) = fun y => y i := funext fun y => hβ₀ne y i hi
      rw [hf]
      exact continuous_apply i
  have hdec : ∀ y : Tp,
      y = Pi.mulSingle (M := fun i => ↥(powerFactorPreimage (kpRootShape N J) n κ H c i)) j (y j)
        * β₀ y := by
    intro y
    funext i
    by_cases hi : i = j
    · rw [hi, Pi.mul_apply, Pi.mulSingle_eq_same, hβ₀j, mul_one]
    · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hi, hβ₀ne y i hi, one_mul]
  have htop : ∀ i, i ≠ j → ∀ x : (twistedBlockCocycle (kpRootShape N J) κ H c i).Extension,
      x ∈ leviPreimage (S i) (twistedBlockCocycle (kpRootShape N J) κ H c i) := by
    intro i hi x
    change projection _ x ∈ (S i).leviSubgroup F
    rw [CuspidalSupport.leviSubgroup_eq_top_of_parabolic_eq_top (S i)
      ((S i).singleBlock_parabolic_eq_top (hsingle i hi) F)]
    exact Subgroup.mem_top _
  have hβlevi : ∀ y : Tp, π (β₀ y) ∈ (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J) := by
    intro y
    have hL := coarsePowerProjection_mem_refinedLevi (kpRootShape N J) S σ κ H c m hB (β₀ y)
      (fun i => by
        by_cases hi : i = j
        · rw [hi, hβ₀j]
          exact Subgroup.one_mem _
        · exact htop i hi _)
    rw [Subgroup.mem_subgroupOf] at hL ⊢
    change _ ∈ leviPreimage (kpRootShape N I) σ
    rw [hI]
    exact hL
  let βM : Tp →* (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J) :=
    (π.comp β₀).codRestrict _ hβlevi
  let β : Tp →* (kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J) :=
    (Subgroup.inclusion h₁.levi_le).comp βM
  have hβMc : Continuous βM := continuous_induced_rng.2 (hπc.comp hβ₀c)
  have hβc : Continuous β := continuous_induced_rng.2 (hπc.comp hβ₀c)
  have hfac : ∀ y : Tp, π y = ι (α y) * β y := by
    intro y
    have h1 : π (Pi.mulSingle (M := fun i => ↥(powerFactorPreimage (kpRootShape N J) n κ H c i))
        j (y j)) = ι (α y) :=
      Subtype.ext (congrArg Subtype.val (coveredLeviPowerEquiv_projection_mulSingle
        (kpRootShape N J) σ κ H c m n hA hB j (y j)))
    calc π y = π (Pi.mulSingle (M := fun i => ↥(powerFactorPreimage (kpRootShape N J) n κ H c i))
          j (y j) * β₀ y) := congrArg π (hdec y)
      _ = π (Pi.mulSingle (M := fun i => ↥(powerFactorPreimage (kpRootShape N J) n κ H c i))
          j (y j)) * π (β₀ y) := map_mul π _ _
      _ = ι (α y) * β y := by
        rw [h1]
        rfl
  have hcommJ : ∀ (y : Tp) (g : (σⱼ).Extension),
      Commute (π (β₀ y) : leviPreimage (kpRootShape N J) σ)
        (coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j g) := fun y g =>
    commute_blockCoverLift_coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j n hA
      (fun i => (β₀ y i).val) (by simp [hβ₀j y]) (fun i => (β₀ y i).property) g
  have hcomm : ∀ (y : Tp) (g : kpStandardLevi σⱼ J₂),
      ((β y : kpStandardLevi σ J)) * ι g = ι g * β y := fun y g => (hcommJ y g.val).eq
  -- the open subgroup fixing the image of `h`
  obtain ⟨w₀, hw₀⟩ := FiniteIndexRestriction.exists_ne_zero Y.representation hY
  obtain ⟨K₀, hK₀⟩ := X.isSmooth (h w₀)
  have hK₀' : ∀ k : kpStandardLevi σ I, k ∈ K₀ → X.representation k (h w₀) = h w₀ :=
    fun k hk => (Representation.mem_invariants (X.representation.comp K₀.toSubgroup.subtype)
      (h w₀)).mp hK₀ ⟨k, hk⟩
  let γ : Tp →* kpStandardLevi σ I := e₁.toMonoidHom.comp βM
  have hγc : Continuous γ := e₁.continuous.comp hβMc
  have hcommI : ∀ (y : Tp) (g : kpStandardLevi σⱼ I₂),
      γ y * mergedBlockLeviInclusion σ S hI κ H c m j hI₂ g =
        mergedBlockLeviInclusion σ S hI κ H c m j hI₂ g * γ y := by
    intro y g
    apply Subtype.ext
    have hc := congrArg Subtype.val (hcommJ y g.val).eq
    simp only [MulMemClass.coe_mul, coe_mergedBlockLeviInclusion]
    exact hc
  have hfixγ : ∀ y : Tp, γ y ∈ K₀ → ∀ w, X.representation (γ y) (h w) = h w := by
    intro y hy w
    have hw : w ∈ Submodule.span ℂ (Set.range fun g => Y.representation g w₀) := by
      rw [FiniteIndexRestriction.span_orbit_eq_top Y.representation hY hw₀]
      exact Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      calc X.representation (γ y) (h (Y.representation g w₀))
          = X.representation (γ y) (X.representation
              (mergedBlockLeviInclusion σ S hI κ H c m j hI₂ g) (h w₀)) := by rw [hh]
        _ = X.representation (mergedBlockLeviInclusion σ S hI κ H c m j hI₂ g)
              (X.representation (γ y) (h w₀)) := by
          have hc := congrArg (fun k => X.representation k (h w₀)) (hcommI y g)
          simpa only [map_mul, Module.End.mul_apply] using hc
        _ = X.representation (mergedBlockLeviInclusion σ S hI κ H c m j hI₂ g) (h w₀) := by
          rw [hK₀' _ hy]
        _ = h (Y.representation g w₀) := (hh g w₀).symm
    | zero => rw [map_zero, map_zero]
    | add x z _ _ hx hz => rw [map_add, map_add, hx, hz]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  let Kδ : OpenSubgroup ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J)) :=
    ⟨(HaarModulus.closedHalfCharacter _ hU₁ _ h₁.le_normalizer).ker,
      HaarModulus.isOpen_ker_closedHalfCharacter _ hU₁ _ h₁.le_normalizer⟩
  let O' : OpenSubgroup Tp := Kδ.comap β hβc ⊓ K₀.comap γ hγc
  have hO' : ∀ y ∈ O', ∀ w, Aubert.General.inducingRepresentation h₁ hU₁
      (SmoothRep.pullback e₁ X) (β y) (h w) = h w := by
    intro y hy w
    rw [OpenSubgroup.mem_inf] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hδ : HaarModulus.closedHalfCharacter _ hU₁ _ h₁.le_normalizer (β y) = 1 := hy1
    have hpr : h₁.projection (β y) = βM y := h₁.projection_levi (βM y)
    refine (inducingRepresentation_apply h₁ hU₁ (SmoothRep.pullback e₁ X) (β y) (h w)).trans ?_
    rw [hδ, Units.val_one, one_smul, hpr]
    exact hfixγ y hy2 w
  have hsmooth := Induction.homExtension_smooth_of_presentation
    ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ J))
    (Aubert.General.inducingRepresentation h₁ hU₁ (SmoothRep.pullback e₁ X)) ι h
    π hπ α hα β hfac hcomm O' hO'
  exact ⟨Induction.homExtensionIntertwining _ _ _
      (Aubert.General.inducingRepresentation h₂ hU₂ (SmoothRep.pullback e₂ Y)) ι hQ hP h hh'
      hfactor hsmooth,
    Induction.homExtension_injective _ _ _ _ ι hQ hP h hh' hfactor hsmooth hinj⟩

end Langlands.KazhdanPatterson
