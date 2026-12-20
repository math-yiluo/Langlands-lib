import Langlands.Endoscopy.Weighted.ChartTopology
import Langlands.GroupScheme.Rational.LocalFieldLinearTopologyProof
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness
import Langlands.BaseChange.Unitary.SimilitudeTorusCompact

/-! # The semidirect product as a topological overgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology ValuativeRel Filter
open scoped CategoryTheory.MonObj SemidirectProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
  Langlands.AlgebraicGeometry.PointTopology

universe u w

private theorem compact_of_power {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (y : H) (K : Subgroup H) (hK : IsCompact (K : Set H))
    (m : ℕ) (hm : 0 < m) (hy : y ^ m ∈ K) : IsCompactElement y := by
  let S (r : Fin m) := (fun g => y ^ (r : ℕ) * g) '' (K : Set H)
  have hc : IsCompact (⋃ r, S r) := isCompact_iUnion fun r =>
    hK.image (continuous_const.mul continuous_id)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  intro z hz
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have ha := Int.emod_nonneg a hm'.ne'
  have hb := Int.emod_lt_of_pos a hm'
  let r : Fin m := ⟨(a % (m : ℤ)).toNat, by omega⟩
  refine Set.mem_iUnion.mpr ⟨r, _, K.zpow_mem hy (a / (m : ℤ)), ?_⟩
  have hr : ((r : ℕ) : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg ha
  change y ^ (r : ℕ) * (y ^ m) ^ (a / (m : ℤ)) = y ^ a
  rw [← zpow_natCast, hr, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]

section Linear

variable (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

private theorem matrix_open_unipotent (n : ℕ) :
    ∃ V : OpenSubgroup (Matrix.GeneralLinearGroup (Fin n) E),
      ∀ y ∈ V, IsTopUnipotent (residueChar E) y := by
  cases n with
  | zero =>
    refine ⟨⊤, fun g _ => ?_⟩
    have he : g = 1 := by ext i; exact Fin.elim0 i
    simp only [IsTopUnipotent, he, one_pow]
    exact tendsto_const_nhds
  | succ r =>
    refine ⟨Conductor.principalLevelOpenSubgroup E r 1, fun g hg => ?_⟩
    change g ∈ Conductor.principalLevelSubgroup E r 1 at hg
    rw [Conductor.principalLevelSubgroup, pow_one] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    exact KazhdanPatterson.tendsto_residueChar_powers_of_reduction_eq_one k hk

private theorem rational_open_unipotent (G : GroupScheme (Spec (CommRingCat.of E)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology E G.X
    ∃ V : OpenSubgroup (rationalPoints G), ∀ y ∈ V, IsTopUnipotent (residueChar E) y := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology E G.X
  let := LocalFieldTopology.t2Space E
  obtain ⟨n, ρ, hρ⟩ := (localFieldLinearTopology E G).2.2.2.2.1
  have hi := ρ.isClosedEmbedding_rationalMatrix hρ
  obtain ⟨V, hV⟩ := matrix_open_unipotent E n
  refine ⟨OpenSubgroup.comap ρ.rationalMatrix hi.continuous V, fun g hg => ?_⟩
  apply hi.isEmbedding.tendsto_nhds_iff.mpr
  simpa only [IsTopUnipotent, Function.comp_def, map_pow, map_one] using hV (ρ.rationalMatrix g) hg

end Linear

section Extension

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

private theorem same_residue_char [(valuation F).HasExtension (valuation E)] :
    residueChar E = residueChar F := by
  have h : valuation E (residueChar F : E) < 1 := by
    rw [← map_natCast (algebraMap F E), Valuation.HasExtension.val_map_lt_one_iff (valuation F)
      (valuation E)]
    exact valuation_residueChar_lt_one F
  have hd : residueChar E ∣ residueChar F := by
    by_contra hn
    exact h.ne (valuation_natCast_eq_one E hn)
  exact ((residueChar_prime F).eq_one_or_self_of_dvd _ hd).resolve_left (residueChar_prime E).ne_one

private theorem extend_closed [IsModuleTopology F E]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
      rationalPointTopology E (baseChanged F E G).X
    IsClosedEmbedding (rationalExtend F E G) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
    rationalPointTopology E (baseChanged F E G).X
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of F F)) := G.affinePointsTopologicalSpace _
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of F E)) := G.affinePointsTopologicalSpace _
  let := LocalFieldTopology.t2Space F
  let := LocalFieldTopology.t2Space E
  have hf : IsClosedEmbedding (algebraMap F E) := by
    let f : F →ₗ[F] E := (Algebra.ofId F E).toLinearMap
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
    have hre : Function.LeftInverse r f := LinearMap.congr_fun hr
    exact hre.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap r)
      (IsModuleTopology.continuous_of_linearMap f)
  have hc : IsClosedEmbedding (rationalCoeffEquiv F G) := by
    convert (rationalPointsAffineHomeomorph G).isClosedEmbedding using 1
    funext p
    exact rationalCoeffEquiv_eq F G p
  have he : IsClosedEmbedding (GaloisPoint.extend F E G) :=
    BaseChange.Unitary.isClosedEmbedding_affinePointMap G (CommAlgCat.ofHom (Algebra.ofId F E)) hf
  exact (baseChangeCoeffContinuousMulEquiv F E G).symm.toHomeomorph.isClosedEmbedding.comp
    (he.comp hc)

end Extension

/-- The chart topology, the contraction subgroup, and the compactness criterion. -/
theorem chartTopology : ChartTopologyStatement.{u, w} := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ _ G _ _
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
    rationalPointTopology E (baseChanged F E G).X
  intro C _ _ _ φ hφ
  let N := rationalPoints (baseChanged F E G)
  let H := N ⋊[φ] C
  let f : N →* H := SemidirectProduct.inl
  let : LocallyOfFiniteType (baseChanged F E G).X.hom := by
    change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F E))
    infer_instance
  have hr := localFieldLinearTopology E (baseChanged F E G)
  let : IsTopologicalGroup N := hr.1
  let : T2Space N := hr.2.1
  let : IsTopologicalGroup H := SemidirectProduct.isTopologicalGroup_of_continuous φ hφ
  have ho : IsOpenEmbedding f := SemidirectProduct.isOpenEmbedding_inl φ
  have hc : IsClosedEmbedding f :=
    ⟨ho.isEmbedding, f.range.isClosed_of_isOpen ho.isOpen_range⟩
  have hi : IsClosedEmbedding (chartInclusion E G φ) := hc.comp (extend_closed F E G)
  refine ⟨inferInstance, inferInstance, hi, ?_, ?_⟩
  · obtain ⟨V, hV⟩ := rational_open_unipotent E (baseChanged F E G)
    let W : OpenSubgroup H := ⟨V.toSubgroup.map f, ho.isOpenMap _ V.isOpen⟩
    refine ⟨W, fun y hy => ?_⟩
    obtain ⟨g, hg, rfl⟩ := hy
    rw [← same_residue_char F E]
    simpa only [IsTopUnipotent, Function.comp_def, map_pow, map_one] using
      (hc.continuous.tendsto 1).comp (hV g hg)
  · intro y K hK m hm hy
    exact compact_of_power y (K.map (chartInclusion E G φ)) (hK.image hi.continuous) m hm hy

end Langlands.Endoscopy.Weighted
