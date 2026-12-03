import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.KPLeviOrbitIntersections
import Langlands.AllField.Representation.Parabolic.QuotientCompactProof
import Langlands.Representation.Aubert.General.SemidirectQuotientCompactness
import Langlands.Representation.Aubert.General.RestrictedLeviTopology

/-! # Topology of standard parabolics in covered Levis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open ClosedSemidirect (Triple)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (IsSemidirectDecomposition)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The canonical section of the linear standard radical in the cover. -/
abbrev kpStandardRadicalSection (I : Finset (Fin (r - 1))) :=
  (blockUnipotentSplitting (kpRootShape r I) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center
    (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default

/-- Projection and the unipotent section identify the lifted radical with the linear radical. -/
def kpStandardRadicalEquiv (I : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpRootShape r I).unipotentSubgroup F ≃ₜ* kpStandardUnipotent σ D hn I := by
  let : TopologicalSpace σ.Extension := D.topology
  have : T2Space F := LocalFieldTopology.t2Space F
  let s := kpStandardRadicalSection σ hn I
  exact (blockParabolicTriple (kpRootShape r I)).radicalLiftContinuousEquiv
    (projection σ) s.val s.property D.continuous_projection
    (continuous_blockUnipotentSplitting n hn D (projection_surjective σ)
      σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property)) _)

@[simp]
theorem projection_kpStandardRadicalEquiv (I : Finset (Fin (r - 1)))
    (x : (kpRootShape r I).unipotentSubgroup F) :
    projection σ (kpStandardRadicalEquiv σ D hn I x).val = x.val :=
  (kpStandardRadicalSection σ hn I).property x

@[simp]
theorem kpStandardRadicalEquiv_symm_val (I : Finset (Fin (r - 1)))
    (x : kpStandardUnipotent σ D hn I) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpStandardRadicalEquiv σ D hn I).symm x).val = projection σ x.val := by
  let : TopologicalSpace σ.Extension := D.topology
  rw [← projection_kpStandardRadicalEquiv σ D hn I ((kpStandardRadicalEquiv σ D hn I).symm x),
    ContinuousMulEquiv.apply_symm_apply]

/-- The Levi projection on the covered standard parabolic is continuous. Its value is
obtained by removing the canonical lift of the linear right radical component. -/
theorem continuous_kpStandardProjection (I : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpStandard_isSemidirectDecomposition σ D hn I).projection := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let B := kpRootShape r I
  let p₀ (p : kpStandardParabolic σ I) : B.parabolic F := ⟨projection σ p.val, p.2⟩
  have hp₀ : Continuous p₀ := (D.continuous_projection.comp continuous_subtype_val).subtype_mk _
  let m₀ (p : kpStandardParabolic σ I) := B.leviInParabolic F (B.leviProjection F (p₀ p))
  have hm₀ : Continuous m₀ := (B.leviInParabolicContinuous F).continuous.comp
    ((B.leviProjectionContinuous F).continuous.comp hp₀)
  let u₀ (p : kpStandardParabolic σ I) : B.unipotentSubgroup F :=
    ⟨((m₀ p)⁻¹ * p₀ p).val, ⟨(m₀ p)⁻¹ * p₀ p, by
      change B.leviProjection F ((m₀ p)⁻¹ * p₀ p) = 1
      simp [m₀], rfl⟩⟩
  have hu₀ : Continuous u₀ :=
    (continuous_subtype_val.comp (hm₀.inv.mul hp₀)).subtype_mk _
  let e := kpStandardRadicalEquiv σ D hn I
  let m (p : kpStandardParabolic σ I) : σ.Extension := p.val * (e (u₀ p)).val⁻¹
  have hm : Continuous m := continuous_subtype_val.mul
    ((continuous_subtype_val.comp (e.continuous.comp hu₀)).inv)
  have hmM (p : kpStandardParabolic σ I) : m p ∈ kpStandardLevi σ I := by
    change projection σ (p.val * (e (u₀ p)).val⁻¹) ∈ (B.leviSubgroup F)
    rw [map_mul, map_inv, projection_kpStandardRadicalEquiv]
    have heq : projection σ p.val * (u₀ p).val⁻¹ = (m₀ p).val := by
      change projection σ p.val * ((m₀ p).val⁻¹ * projection σ p.val)⁻¹ = _
      group
    rw [heq]
    exact ⟨B.leviProjection F (p₀ p), rfl⟩
  apply (hm.subtype_mk hmM).congr
  intro p
  symm
  apply ((kpStandard_isSemidirectDecomposition σ D hn I).projection_eq_iff p ⟨m p, hmM p⟩).mpr
  change (p.val * (e (u₀ p)).val⁻¹)⁻¹ * p.val ∈ kpStandardUnipotent σ D hn I
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact (e (u₀ p)).2

/-- The Levi projection on a standard parabolic inside a covered Levi is continuous. -/
theorem continuous_kpStandardProjection_subgroupOf {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection :=
  letI : TopologicalSpace σ.Extension := D.topology
  IsSemidirectDecomposition.continuous_projection_subgroupOf
    (kpStandard_isSemidirectDecomposition σ D hn I)
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK)
    (continuous_kpStandardProjection σ D hn I)

/-- The relative radical inside a covered Levi is a limit of compact subgroups. -/
theorem kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups
    (I K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups
      ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ K)) :=
  letI : TopologicalSpace σ.Extension := D.topology
  Aubert.General.isLimitOfCompactSubgroups_subgroupOf _ _ (kpStandardLevi_isClosed σ D hn K)
    (kpStandardUnipotent_isLimitOfCompactSubgroups σ D hn I)

include hn in
/-- Pulling back the integral group gives compact representatives for the right cosets
of the covered standard parabolic. -/
theorem kpStandardParabolic_hasCompactCosetCover (I : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Induction.HasCompactCosetCover (kpStandardParabolic σ I) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := LocalFieldData.ofInstances F
  let C := GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) r
  let B := kpRootShape r I
  have hn' : n ≠ 0 := fun h => hn (h ▸ Nat.cast_zero)
  refine ⟨projection σ ⁻¹' C, D.isCompact_preimage (projection_surjective σ)
    (ker_projection_finite σ hn') (AllField.Parabolic.isCompact_integralRange T r), ?_⟩
  intro g
  have hquot : Induction.quotientMap (B.parabolic F) '' (C : Set (GeneralLinear r F)) =
      Set.univ := AllField.Parabolic.quotientMap_image_integralRange T B
  have hg : Induction.quotientMap (B.parabolic F) (projection σ g) ∈
      Induction.quotientMap (B.parabolic F) '' (C : Set (GeneralLinear r F)) := by
    rw [hquot]
    exact Set.mem_univ _
  obtain ⟨c, hc, heq⟩ := hg
  obtain ⟨b, hb⟩ := projection_surjective σ c
  refine ⟨g * b⁻¹, ?_, b, ?_, (inv_mul_cancel_right _ _).symm⟩
  · change projection σ (g * b⁻¹) ∈ B.parabolic F
    rw [map_mul, map_inv, hb]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
  · change projection σ b ∈ C
    rwa [hb]

include hn in
/-- A standard parabolic inside a covered Levi has compact quotient. -/
theorem kpStandardParabolic_subgroupOf_compactQuotient {I K : Finset (Fin (r - 1))}
    (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient ((kpStandardParabolic σ I).subgroupOf
      (kpStandardLevi σ K))) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let d := kpStandard_isSemidirectDecomposition σ D hn K
  exact Induction.compactSpace_of_hasCompactCosetCover
    (d.hasCompactCosetCover_subgroupOf_levi (kpStandardParabolic_isClosed σ D hn K)
      (continuous_kpStandardProjection σ D hn K) (kpStandardParabolic_mono σ hIK)
      ((kpStandardUnipotent_anti σ D hn hIK).trans
        (kpStandard_isSemidirectDecomposition σ D hn I).unipotent_le)
      (kpStandardParabolic_hasCompactCosetCover σ D hn I))

end Langlands.KazhdanPatterson
