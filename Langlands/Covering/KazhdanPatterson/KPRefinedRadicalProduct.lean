import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Mathlib.Algebra.Group.Subgroup.Finite

/-! # The product of lifted block radicals inside a covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement refinedUnipotent mem_refinedUnipotent)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (Triple)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- The canonical lifted unipotent radical is continuously isomorphic to its linear projection. -/
def kpRadicalLinearEquiv :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpParabolicTriple σ D hn B).U ≃ₜ* B.unipotentSubgroup F := by
  let : TopologicalSpace σ.Extension := D.topology
  let U := (kpParabolicTriple σ D hn B).U
  let p : U →* B.unipotentSubgroup F :=
    ((projection σ).comp U.subtype).codRestrict _ (fun x => by
      obtain ⟨u, hu⟩ : ∃ u : B.unipotentSubgroup F, kpRadicalSection σ hn B u = x.val :=
        x.property
      change projection σ x.val ∈ B.unipotentSubgroup F
      rw [← hu, projection_kpRadicalSection]
      exact u.property)
  let s : B.unipotentSubgroup F →* U := (kpRadicalSection σ hn B).codRestrict U (fun x => ⟨x, rfl⟩)
  have hs : ∀ x, p (s x) = x := fun x => Subtype.ext (projection_kpRadicalSection σ hn B x)
  have hp (x : U) : s (p x) = x := by
    obtain ⟨u, hu⟩ : ∃ u : B.unipotentSubgroup F, kpRadicalSection σ hn B u = x.val :=
      x.property
    have hx : s u = x := Subtype.ext hu
    rw [← hx]
    exact congrArg s (hs u)
  exact
    { toMulEquiv := { toFun := p, invFun := s, left_inv := hp, right_inv := hs, map_mul' := p.map_mul }
      continuous_toFun := (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_kpRadicalSection σ D hn B).subtype_mk _ }

variable (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (S : BlockRefinement B) (hB : 0 < B.length)

local notation "σᵢ" => twistedBlockCocycle B κ H c
local notation "Uᵢ" i =>
  (@Triple.U _ _ (LocalSplitData.topology (Dᵢ i)) (kpParabolicTriple (σᵢ i) (Dᵢ i) hn (S i)))
local notation "U" => kpLeviRefinedRadical σ D hn B S
local notation "P" => localAmbientPowerPresentation B n κ H c σ m
  (fun a : rootsOfUnity n F => Subtype.ext (Subtype.property a)) hB
local notation "Λ" => coveredLeviPowerSubgroup B n σ
local notation "fᵢ" => kpRefinedBlockPowerInclusion hn B κ H c Dᵢ S

include m hB in
/-- The ordered tuple of block determinant-power elements maps to the covered Levi. -/
def coveredLeviPowerTupleHom : (∀ i, powerFactorPreimage B n κ H c i) →* leviPreimage B σ :=
  (Λ).subtype.comp ((coveredLeviPowerEquiv B n σ).toMonoidHom.comp (P).projection)

local notation "q" => coveredLeviPowerTupleHom B σ κ H c m hB

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem coveredLeviPowerTupleHom_projection (x : ∀ i, powerFactorPreimage B n κ H c i) :
    projection σ ((q x : leviPreimage B σ) : σ.Extension) =
      (B.leviEmbedding F) (fun i => projection (σᵢ i) (x i).val) := rfl

private def radicalTupleToPowerTuple : (∀ i, Uᵢ i) →* (∀ i, powerFactorPreimage B n κ H c i) :=
  MonoidHom.pi (fun i => (fᵢ i).comp (Pi.evalMonoidHom (fun j => Uᵢ j) i))

local notation "p" => radicalTupleToPowerTuple hn B κ H c Dᵢ S

private theorem radicalTupleToPowerTuple_mulSingle (i : Fin B.length) (x : Uᵢ i) :
    p (Pi.mulSingle i x) = Pi.mulSingle i (fᵢ i x) := by
  funext j
  change fᵢ j ((Pi.mulSingle i x : ∀ a, Uᵢ a) j) = _
  by_cases hj : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj, map_one]

include m hB in
/-- The determinant-power presentation restricts to the product of the canonical block
radicals with values in the relative radical inside the covered Levi. -/
def kpRefinedRadicalProductHom : (∀ i, Uᵢ i) →* U :=
  ((q).comp p).codRestrict U (by
    intro x
    let T := (U).comap ((q).comp p)
    change x ∈ T
    rw [← Finset.noncommProd_mulSingle x]
    apply T.noncommProd_mem
    intro i _
    change q (p (Pi.mulSingle i (x i))) ∈ U
    rw [radicalTupleToPowerTuple_mulSingle]
    have he : q (Pi.mulSingle i (fᵢ i (x i))) = coveredLeviBlockInclusion B σ κ H c m i (x i).val :=
      coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m n (fun a => Subtype.ext a.property) hB i (fᵢ i (x i))
    rw [he]
    exact coveredLeviBlockInclusion_mem_refinedRadical hn B σ D κ H c m Dᵢ S i (x i))

local notation "qU" => kpRefinedRadicalProductHom hn B σ D κ H c m Dᵢ S hB

private theorem coveredLeviBlockProjection_mem_refinedRadical (y : U) :
    coveredLeviBlockProjection B σ y.val ∈ refinedUnipotent F B S := by
  let x := coveredLeviBlockProjection B σ y.val
  have hy : projection σ y.val.val ∈ (B.flatten S).unipotentSubgroup F ⊓ (B.leviEmbedding F).range := by
    rw [← map_projection_kpLeviRefinedRadical σ D hn B S]
    exact ⟨y.val.val, ⟨y.val, y.property, rfl⟩, rfl⟩
  have hx : (B.leviEmbedding F) x ∈ Parabolic.composedUnipotent F B S := by
    rw [leviEmbedding_coveredLeviBlockProjection, Parabolic.flattenedUnipotentComparison F r B S]
    exact hy.1
  obtain ⟨hpar, hproj⟩ := (Parabolic.mem_leviPreimage_iff F B (refinedUnipotent F B S) _).mp hx
  change (B.leviProjection F) (B.leviInParabolic F x) ∈ refinedUnipotent F B S at hproj
  rwa [BlockShape.leviProjection_section] at hproj

private theorem projection_injective_on_refinedRadical :
    Function.Injective (fun y : U => projection σ y.val.val) := by
  intro x y he
  obtain ⟨a, ha⟩ := (mem_kpLeviRefinedRadical σ D hn B S x.val).mp x.property
  obtain ⟨b, hb⟩ := (mem_kpLeviRefinedRadical σ D hn B S y.val).mp y.property
  let f := (blockUnipotentSplitting (B.flatten S) n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun t => Subtype.ext t.property))).default
  change f.val a = x.val.val at ha
  change f.val b = y.val.val at hb
  have hab : a = b := by
    apply Subtype.ext
    rw [← f.property a, ← f.property b, ha, hb]
    exact he
  exact Subtype.ext (Subtype.ext (ha.symm.trans ((congrArg f.val hab).trans hb)))

private def kpRefinedRadicalBlockCoordinates (u : U) (i : Fin B.length) : Uᵢ i :=
  let y := coveredLeviBlockProjection B σ u.val
  have hy := (mem_refinedUnipotent F B S y).mp (coveredLeviBlockProjection_mem_refinedRadical hn B σ D S u)
  ⟨kpRadicalSection (σᵢ i) hn (S i) ⟨y i, hy i⟩, ⟨⟨y i, hy i⟩, rfl⟩⟩

local notation "rc" => kpRefinedRadicalBlockCoordinates hn B σ D κ H c Dᵢ S

private theorem kpRefinedRadicalProductHom_blockCoordinates (u : U) : qU (rc u) = u := by
  apply projection_injective_on_refinedRadical hn B σ D S
  change projection σ ((q (p (rc u)) : leviPreimage B σ) : σ.Extension) = projection σ u.val.val
  rw [coveredLeviPowerTupleHom_projection, ← leviEmbedding_coveredLeviBlockProjection B σ u.val]
  apply congrArg (B.leviEmbedding F)
  funext i
  exact projection_kpRadicalSection (σᵢ i) hn (S i) _

/-- Every element of the relative lifted radical is a product of the canonical block
radical lifts. -/
theorem kpRefinedRadicalProductHom_surjective : Function.Surjective (qU) :=
  fun u => ⟨rc u, kpRefinedRadicalProductHom_blockCoordinates hn B σ D κ H c m Dᵢ S hB u⟩

private theorem kpRefinedRadicalProductHom_injective : Function.Injective (qU) := by
  intro x y he
  have h := congrArg (fun z : U => projection σ z.val.val) he
  change projection σ ((q (p x) : leviPreimage B σ) : σ.Extension) =
    projection σ ((q (p y) : leviPreimage B σ) : σ.Extension) at h
  rw [coveredLeviPowerTupleHom_projection, coveredLeviPowerTupleHom_projection] at h
  have heq := (B.leviEmbedding_injective F) h
  funext i
  obtain ⟨a, ha⟩ : ∃ a : (S i).unipotentSubgroup F,
      kpRadicalSection (σᵢ i) hn (S i) a = (x i).val := (x i).property
  obtain ⟨b, hb⟩ : ∃ b : (S i).unipotentSubgroup F,
      kpRadicalSection (σᵢ i) hn (S i) b = (y i).val := (y i).property
  have hi : projection (σᵢ i) (x i).val = projection (σᵢ i) (y i).val := congrFun heq i
  rw [← ha, ← hb, projection_kpRadicalSection, projection_kpRadicalSection] at hi
  have hab : a = b := Subtype.ext hi
  exact Subtype.ext (ha.symm.trans ((congrArg (kpRadicalSection (σᵢ i) hn (S i)) hab).trans hb))

include m hB in
/-- The product comparison of radicals respects the topologies of the actual local covers. -/
def kpRefinedRadicalProductEquiv :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i : Fin B.length, TopologicalSpace (Uᵢ i) :=
      fun i => @instTopologicalSpaceSubtype (σᵢ i).Extension _ (Dᵢ i).topology
    (∀ i, Uᵢ i) ≃ₜ* U := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i : Fin B.length, TopologicalSpace (Uᵢ i) :=
    fun i => @instTopologicalSpaceSubtype (σᵢ i).Extension _ (Dᵢ i).topology
  let E : (∀ i, Uᵢ i) ≃* U :=
    { toFun := qU
      invFun := rc
      left_inv := fun x => (kpRefinedRadicalProductHom_injective hn B σ D κ H c m Dᵢ S hB)
        (kpRefinedRadicalProductHom_blockCoordinates hn B σ D κ H c m Dᵢ S hB (qU x))
      right_inv := kpRefinedRadicalProductHom_blockCoordinates hn B σ D κ H c m Dᵢ S hB
      map_mul' := (qU).map_mul }
  refine { toMulEquiv := E, continuous_toFun := ?_, continuous_invFun := ?_ }
  · let projU (x : ∀ i, Uᵢ i) : (B.flatten S).unipotentSubgroup F := ⟨projection σ (qU x).val.val, by
      obtain ⟨u, hu⟩ : ∃ u : (B.flatten S).unipotentSubgroup F,
          kpRadicalSection σ hn (B.flatten S) u = (qU x).val.val :=
        (mem_kpLeviRefinedRadical σ D hn B S (qU x).val).mp (qU x).property
      rw [← hu, projection_kpRadicalSection]
      exact u.property⟩
    have hprojU : Continuous projU := by
      apply Continuous.subtype_mk
      change Continuous (fun x : ∀ i, Uᵢ i => (projU x).val)
      have heq (x : ∀ i, Uᵢ i) : (projU x).val = (B.leviEmbedding F) (fun i => projection (σᵢ i) (x i).val) :=
        coveredLeviPowerTupleHom_projection B σ κ H c m hB (p x)
      simp only [heq]
      apply (B.leviEmbeddingContinuous F).continuous.comp
      apply continuous_pi
      intro i
      let : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
      exact ((Dᵢ i).continuous_projection.comp continuous_subtype_val).comp (continuous_apply i)
    have hq (x : ∀ i, Uᵢ i) : kpRadicalSection σ hn (B.flatten S) (projU x) = (qU x).val.val := by
      obtain ⟨u, hu⟩ : ∃ u : (B.flatten S).unipotentSubgroup F,
          kpRadicalSection σ hn (B.flatten S) u = (qU x).val.val :=
        (mem_kpLeviRefinedRadical σ D hn B S (qU x).val).mp (qU x).property
      have he : projU x = u := Subtype.ext (by
        change projection σ (qU x).val.val = u.val
        rw [← hu, projection_kpRadicalSection])
      rw [he]
      exact hu
    have h := (continuous_kpRadicalSection σ D hn (B.flatten S)).comp hprojU
    change Continuous (fun x : ∀ i, Uᵢ i => kpRadicalSection σ hn (B.flatten S) (projU x)) at h
    simp only [hq] at h
    exact (h.subtype_mk _).subtype_mk _
  · apply continuous_pi
    intro i
    let : TopologicalSpace (σᵢ i).Extension := (Dᵢ i).topology
    have h := (continuous_apply i).comp
      ((continuous_coveredLeviBlockProjection σ D B).comp (continuous_subtype_val : Continuous fun x : U => x.val))
    exact ((continuous_kpRadicalSection (σᵢ i) (Dᵢ i) hn (S i)).comp (h.subtype_mk _)).subtype_mk _

end Langlands.KazhdanPatterson
