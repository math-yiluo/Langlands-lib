import Langlands.Covering.KazhdanPatterson.CoverCartanLattice
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.IwahoriContractionUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.ContractionHaarIndex

/-! # Double coset indices of central fundamental elements of a local cover -/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open BruhatTits.SpecialCompact HarishChandraSchwartz

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Good lifted levels have unique Iwahori factorizations along every standard parabolic. -/
theorem IsKPGoodLevel.hasIwahoriIntersectionDecomposition {a : ℕ} (h : IsKPGoodLevel σ D hn a)
    (J : Finset (Fin (s + 1 - 1))) :
    HasIwahoriIntersectionDecomposition (kpLevelSubgroup σ D a) (kpStandardLevi σ J)
      (kpStandardUnipotent σ D hn J) (kpOppositeBlockSplitting σ hn J).range := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, hlK, hl⟩, ⟨m, hmK, hm⟩, ⟨u, huK, hu⟩⟩ ⟨⟨l', hlK', hl'⟩, ⟨m', hmK', hm'⟩, ⟨u', huK', hu'⟩⟩ he
    have he' : l * m * u = l' * m' * u' := congrArg Subtype.val he
    let B := kpRootShape (s + 1) J
    let K := Conductor.principalLevelSubgroup F s a
    have hproj : ∀ {x : σ.Extension}, x ∈ kpLevelSubgroup σ D a → projection σ x ∈ K :=
      fun hx => projection_mem_of_mem_kpLevelSubgroup σ D hx
    have hinjK : ∀ {x y : σ.Extension}, x ∈ kpLevelSubgroup σ D a → y ∈ kpLevelSubgroup σ D a →
        projection σ x = projection σ y → x = y := by
      rintro _ _ ⟨x, -, rfl⟩ ⟨y, -, rfl⟩ hxy
      rw [D.projects, D.projects] at hxy
      rw [Subtype.ext hxy]
    have hlo : ∀ {x : σ.Extension}, x ∈ (kpOppositeBlockSplitting σ hn J).range →
        projection σ x ∈ B.oppositeUnipotentSubgroup F := by
      rintro _ ⟨y, rfl⟩
      rw [projection_kpOppositeBlockSplitting]
      exact y.property
    have hup : ∀ {x : σ.Extension}, x ∈ kpStandardUnipotent σ D hn J →
        projection σ x ∈ B.unipotentSubgroup F := by
      intro x hx
      obtain ⟨y, rfl⟩ := (mem_kpStandardUnipotent_iff_exists_blockSplitting σ D hn J x).mp hx
      rw [projection_kpBlockSplitting]
      exact y.property
    have hinj := B.iwahoriProduct_injective F K
    have heq := @hinj ⟨⟨projection σ l, hproj hlK, hlo hl⟩, ⟨projection σ m, hproj hmK, hm⟩,
        ⟨projection σ u, hproj huK, hup hu⟩⟩
      ⟨⟨projection σ l', hproj hlK', hlo hl'⟩, ⟨projection σ m', hproj hmK', hm'⟩,
        ⟨projection σ u', hproj huK', hup hu'⟩⟩ (by
      apply Subtype.ext
      simp only [GeneralLinear.BlockShape.iwahoriProduct_val]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, he'])
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    have e1 := hinjK hlK hlK' (congrArg Subtype.val h1)
    have e2 := hinjK hmK hmK' (congrArg Subtype.val h2)
    have e3 := hinjK huK huK' (congrArg Subtype.val h3)
    subst e1 e2 e3
    rfl
  · intro k
    obtain ⟨l, hl, m, hm, u, hu, hk⟩ := h.factor σ D hn J k.val k.property
    exact ⟨⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨u, hu⟩⟩, Subtype.ext hk.symm⟩

variable {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

theorem kpFundamentalCentral_mem_normalizer (a : Fin s) :
    kpFundamentalCentral σ ϖ a ∈
      Subgroup.normalizer (kpStandardUnipotent σ D hn (Finset.univ.erase a) : Set σ.Extension) :=
  (kpStandard_isSemidirectDecomposition σ D hn (Finset.univ.erase a)).le_normalizer
    ((kpStandard_isSemidirectDecomposition σ D hn (Finset.univ.erase a)).levi_le
      (kpFundamentalCentral_mem σ ϖ a))

include hϖ in
/-- The double coset index of a good lifted level at the central fundamental element of `a` is
bounded by the inverse Haar modulus of its conjugation on the lifted radical of `a`. -/
theorem IsKPGoodLevel.doubleCosetIndex_kpFundamentalCentral {b : ℕ}
    (h : IsKPGoodLevel σ D hn b) (a : Fin s) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    doubleCosetIndex (kpLevelSubgroup σ D b) (kpFundamentalCentral σ ϖ a) ≠ 0 ∧
      (doubleCosetIndex (kpLevelSubgroup σ D b) (kpFundamentalCentral σ ϖ a) : ℝ) ≤
        ((HaarModulus.closedNormalizerCharacter
          (kpStandardUnipotent σ D hn (Finset.univ.erase a))
          (kpStandardUnipotent_isClosed σ D hn _)
          ⟨kpFundamentalCentral σ ϖ a, kpFundamentalCentral_mem_normalizer σ D hn a⟩ :
            ℝ≥0) : ℝ)⁻¹ := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  set J : Finset (Fin (s + 1 - 1)) := Finset.univ.erase a with hJ
  set z := kpFundamentalCentral σ ϖ a with hzdef
  have hk' := fun i j hij => (kpFundamentalCentral_exponent_strictAnti hn a i j hij).le
  have hz := projection_kpFundamentalCentral σ ϖ a
  have hup : ambientConjugate z
      (((kpLevelOpenSubgroup σ D b).toSubgroup ⊓ kpStandardUnipotent σ D hn J :
        Subgroup σ.Extension) : Set σ.Extension) ⊆
        (((kpLevelOpenSubgroup σ D b).toSubgroup ⊓ kpStandardUnipotent σ D hn J :
          Subgroup σ.Extension) : Set σ.Extension) := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.conj_mem_inf_unipotent σ D hn hϖ J _ hk' hz hx
  have hindex := contractedIntersection_relIndex (kpLevelOpenSubgroup σ D b)
    (isCompact_kpLevelSubgroup σ D b) (kpStandardUnipotent σ D hn J)
    (kpStandardUnipotent_isClosed σ D hn J) ⟨z, kpFundamentalCentral_mem_normalizer σ D hn a⟩ hup
  have hM : ambientConjugate z
      ((kpLevelSubgroup σ D b ⊓ kpStandardLevi σ J : Subgroup σ.Extension) : Set σ.Extension) =
        (kpLevelSubgroup σ D b ⊓ kpStandardLevi σ J : Subgroup σ.Extension) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hc : z * y = y * z := kpFundamentalCentral_commute_of_mem σ ϖ a hy.2
      show z * y * z⁻¹ ∈ _
      rw [hc, mul_inv_cancel_right]
      exact hy
    · intro hx
      have hc : z * x = x * z := kpFundamentalCentral_commute_of_mem σ ϖ a hx.2
      refine ⟨x, hx, ?_⟩
      show z * x * z⁻¹ = x
      rw [hc, mul_inv_cancel_right]
  have hV : ambientConjugate z⁻¹
      ((kpLevelSubgroup σ D b ⊓ (kpOppositeBlockSplitting σ hn J).range : Subgroup σ.Extension) :
        Set σ.Extension) ⊆
        (kpLevelSubgroup σ D b ⊓ (kpOppositeBlockSplitting σ hn J).range : Subgroup σ.Extension) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [inv_inv]
    exact h.inv_conj_mem_inf_opposite σ D hn hϖ J _ hk' hz hx
  have hupper := doubleCosetIndex_le_unipotent_contraction (kpLevelSubgroup σ D b)
    (kpStandardLevi σ J) (kpStandardUnipotent σ D hn J) (kpOppositeBlockSplitting σ hn J).range z
    (h.hasIwahoriIntersectionDecomposition σ D hn J) hM hV hindex.1
  exact ⟨hupper.1, (Nat.cast_le.mpr hupper.2).trans_eq hindex.2⟩

end Langlands.KazhdanPatterson
