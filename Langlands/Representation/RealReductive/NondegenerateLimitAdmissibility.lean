import Langlands.Representation.Archimedean.FiniteInternalSumProjection
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.HarishChandraAdmissibility
import Langlands.Representation.RealReductive.HarishChandraTensoring
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # The scalar commutant of a nondegenerate limit -/

noncomputable section

open Langlands.Analysis Langlands.Archimedean Matrix

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

set_option maxHeartbeats 600000 in
/-- The tensoring description of a connected limit of discrete series implies
admissibility for the maximal compact subgroup. -/
theorem isAdmissibleLC_of_isLimitOfDiscreteSeries [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
    (hlimit : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) :
    IsAdmissibleLC δ.action R.maximalCompact := by
  obtain ⟨-, -, -, -, _, -, -, -, mS, bS, m, π, hdisc, F, hfin, -, _, -,
    ρδ, dδ, ρπ, dπ, ρF, dF, hδ, hπ, hF, -, hT⟩ := hlimit
  let := mS
  let := bS
  have hunit : π.IsUnitary := fun g => hdisc.2.2.2.2.2.1.1 ⟨g, by
    rw [R.zeroGroup_eq_top_of_isCompactCartan hdisc.1]
    exact Subgroup.mem_top g⟩
  have hadm : IsAdmissibleLC π.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary π hdisc.2.2.2.2.1 hunit
  let : FiniteDimensional ℂ F.toFrechet.Space := hfin
  have : FiniteDimensional ℂ (harishChandraSpace R F.toFrechet) :=
    FiniteDimensional.of_injective (harishChandraSpace R F.toFrechet).subtype Subtype.val_injective
  have htensor : IsAdmissibleGKModule (tensorKRepresentation ρπ ρF) :=
    isAdmissibleGKModule_tensor (finiteDimensional_gkIntertwiners R π.toFrechet hadm hπ.1)
      hF.2.2.2.1
  obtain ⟨T, hTinj, hTK, -, -⟩ := hT
  let j : ρδ.IntertwiningMap (tensorKRepresentation ρπ ρF) :=
    ⟨T, fun k => LinearMap.ext (hTK k)⟩
  exact isAdmissibleLC_of_admissible_harishChandra R δ.toFrechet hδ.1
    (htensor.of_injective j hTinj)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

/-- The maximal compact subgroup of the identity component, viewed as a subgroup of `G`. -/
def identityComponentMaximalCompact : Subgroup G :=
  (S).maximalCompact.map (H).subtype

local notation "K" => R.identityComponentMaximalCompact

set_option maxHeartbeats 900000 in
/-- A nondegenerate limit is admissible on the image of the maximal compact subgroup
of the identity component. -/
theorem isAdmissibleLC_of_isNondegenerateLimit {δ : HilbertRepresentation.{v, w} G}
    (hlimit : R.IsNondegenerateLimit δ) : IsAdmissibleLC δ.action K := by
  classical
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨-, n, C, hinternal, hC⟩ := hlimit
  choose hclosed hstable 𝔱 lam Δ hlimit hnondeg using hC
  let σ (j : Fin n) := δ.subrepresentation H (C j) (hclosed j) (hstable j)
  let p := internalSumProjection C hclosed hinternal
  let e : (S).maximalCompact ≃* K :=
    (S).maximalCompact.equivMapOfInjective (H).subtype (H).subtype_injective
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  intro d τ hτ
  let τS := τ.comp e.toMonoidHom
  let E := intertwinersOf (δ.action.comp (K).subtype) d τ
  let E₁ (j : Fin n) := intertwinersOf ((σ j).action.comp (S).maximalCompact.subtype) d τS
  change FiniteDimensional ℂ E
  have (j : Fin n) : FiniteDimensional ℂ (E₁ j) :=
    (S).isAdmissibleLC_of_isLimitOfDiscreteSeries (hlimit j) d τS (hτ.comp he)
  let f : E →ₗ[ℂ] ((j : Fin n) → E₁ j) := LinearMap.pi fun j =>
    LinearMap.codRestrict (E₁ j) ((LinearMap.llcomp ℂ _ _ _ (p j).toLinearMap).comp E.subtype)
      fun T k x => by
        let g : G := ((k : H) : G)
        apply Subtype.ext
        change ((p j (T.val (τ (e k) *ᵥ x)) : C j) : δ.Space) = δ.action g (p j (T.val x))
        rw [show T.val (τ (e k) *ᵥ x) = δ.action g (T.val x) from T.2 (e k) x]
        exact DFunLike.congr_fun
          (internalSumProjection_commute C hclosed hinternal δ.action H hstable j g (k : H).2).eq
          (T.val x)
  refine FiniteDimensional.of_injective f fun T U h => Subtype.ext (LinearMap.ext fun x => ?_)
  rw [← sum_internalSumProjection C hclosed hinternal (T.val x),
    ← sum_internalSumProjection C hclosed hinternal (U.val x)]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (fun y : (i : Fin n) → E₁ i => (show C j from (y j).val x).1) h

set_option maxHeartbeats 600000 in
/-- A nondegenerate limit of discrete series has scalar continuous commutant. -/
theorem hasScalarCommutantLC_of_isNondegenerateLimit {δ : HilbertRepresentation.{v, w} G}
    (hlimit : R.IsNondegenerateLimit δ) : HasScalarCommutantLC δ.action := by
  let σ := (δ.restrict H).toFrechet
  let : Nontrivial σ.Space := hlimit.1.1
  have hne : harishChandraSpace S σ ≠ ⊥ := by
    intro hbot
    have hd := topologicalClosure_harishChandraSpace S σ
    have hz : (⊥ : Submodule ℂ σ.Space).topologicalClosure = ⊥ :=
      le_bot_iff.mp (Submodule.topologicalClosure_minimal _ le_rfl (by
        rw [Submodule.bot_coe]
        exact isClosed_singleton))
    rw [hbot, hz] at hd
    exact bot_ne_top hd
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp hne
  let e : (S).maximalCompact ≃* K :=
    (S).maximalCompact.equivMapOfInjective (H).subtype (H).subtype_injective
  have horbit : Set.range (fun k : K => δ.toFrechet.linearRepresentation (k : G) x) =
      Set.range (fun k : (S).maximalCompact => σ.linearRepresentation (k : H) x) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective k
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
  have hxK := (mem_kFiniteVectors_iff δ.toFrechet.linearRepresentation K x).mpr (by
    rw [horbit]
    exact (mem_kFiniteVectors_iff _ _ _).mp hx.1)
  exact hasScalarCommutantLC_of_admissible δ.toFrechet hlimit.1
    (R.isAdmissibleLC_of_isNondegenerateLimit hlimit) (v := ⟨x, hxK⟩)
    (fun h => hx₀ (congrArg Subtype.val h))

end Langlands.RealReductive.RealReductiveGroup
