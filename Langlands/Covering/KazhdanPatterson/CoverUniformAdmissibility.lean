import Langlands.Covering.KazhdanPatterson.CoverCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Representation.CuspidalSupport.RationalPointsUniformAdmissibilityReduction
import Langlands.Representation.Hecke.FiniteResidualSandwich

/-! # Uniform admissibility on a finite central cover of the general linear group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Hecke
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn

/-- Small lifted principal levels can be chosen normal in the integral preimage. -/
theorem exists_normalized_kpGoodLevel :
    letI := D.topology
    ∀ K : OpenSubgroup σ.Extension, ∃ a, IsKPGoodLevel σ D hn a ∧
      kpLevelSubgroup σ D a ≤ K.toSubgroup ∧
      kpIntegralSubgroup σ ≤ Subgroup.normalizer (kpLevelSubgroup σ D a : Set σ.Extension) := by
  let := D.topology
  have := D.isTopologicalGroup
  intro K
  let U := kpLevelOpenSubgroup σ D 0
  let f : σ.Extension × σ.Extension → σ.Extension := fun p => p.1 * p.2 * p.1⁻¹
  have hf : Continuous f := (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  obtain ⟨A, B, -, hB, hA, h1, hAB⟩ := generalized_tube_lemma
    (isCompact_kpIntegralSubgroup σ D hn) (isCompact_singleton (x := (1 : σ.Extension)))
    (U.isOpen.preimage hf) (by
      rintro ⟨x, y⟩ ⟨-, hy⟩
      change y = 1 at hy
      simp [f, hy])
  obtain ⟨a, ha, hsub⟩ := exists_isKPGoodLevel_subset σ D hn
    (Filter.inter_mem K.mem_nhds_one (hB.mem_nhds (h1 rfl)))
  have hconj : ∀ g ∈ kpIntegralSubgroup σ, ∀ x ∈ kpLevelSubgroup σ D a,
      g * x * g⁻¹ ∈ kpLevelSubgroup σ D a := by
    intro g hg x hx
    have hproj : projection σ (g * x * g⁻¹) ∈ Conductor.principalLevelSubgroup F s a := by
      rw [map_mul, map_mul, map_inv]
      exact GeneralLinear.conj_mem_rankPrincipalLevel (m := s + 1) (a := a)
        (show projection σ g ∈ GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F)
          (s + 1) from hg) (projection_mem_of_mem_kpLevelSubgroup σ D hx)
    have hmem : g * x * g⁻¹ ∈ kpLevelSubgroup σ D 0 := hAB (a := (g,x)) ⟨hA hg, (hsub hx).2⟩
    obtain ⟨k, -, hk⟩ := (mem_kpLevelSubgroup σ D 0 _).mp hmem
    rw [← hk, D.projects] at hproj
    exact ⟨k, hproj, hk⟩
  refine ⟨a, ha, fun _ hx => (hsub hx).1, fun g hg => Subgroup.mem_normalizer_iff.mpr
    fun x => ⟨hconj g hg x, fun h => ?_⟩⟩
  simpa only [inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one, mul_assoc] using
    hconj g⁻¹ (inv_mem hg) _ h

/-- Every irreducible smooth representation is admissible by the full Levi case. -/
theorem cover_isAdmissible_of_isIrreducible :
    letI := D.topology
    ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V),
      IsSmooth τ → τ.IsIrreducible → IsAdmissible τ := by
  let := D.topology
  have := D.isTopologicalGroup
  intro V _ _ τ hτ hirr
  let e := kpWholeLeviEquiv σ D
  have h := (smoothPullback_isIrreducible_iff e (SmoothRep.of τ hτ)).mpr hirr
  exact (isAdmissible_comp_continuousMulEquiv_iff τ e).mp
    (kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory Finset.univ _ h)

open scoped IsMulCommutative

/-- The dimension of the fixed vectors at an open subgroup is bounded
independently of the irreducible smooth representation of the cover. -/
theorem cover_uniformAdmissibility :
    letI := D.topology
    ∀ K : OpenSubgroup σ.Extension, ∃ d : ℕ,
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V),
        IsSmooth τ → τ.IsIrreducible → Module.rank ℂ (fixedVectors τ K.toSubgroup) ≤ d := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  let _ := D.locallyCompactSpace
  let _ := D.t2Space
  let _ : MeasurableSpace σ.Extension := borel _
  let _ : BorelSpace σ.Extension := ⟨rfl⟩
  intro K
  obtain ⟨a, ha, hKLK, hnorm⟩ := exists_normalized_kpGoodLevel σ D hn K
  let KL := kpLevelOpenSubgroup σ D a
  have hKL : IsCompact (KL : Set σ.Extension) := isCompact_kpLevelSubgroup σ D a
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  obtain ⟨R, hR, hcover⟩ := exists_kpCartanCover σ hn hϖ
  let H := (kpDeterminantOrder σ).ker
  obtain ⟨r, c, hc⟩ := Hecke.exists_center_monoid_generators (kpDeterminantOrder σ)
  let N := kpStandardUnipotent σ D hn ∅
  let M := kpStandardLevi σ ∅
  let L := (kpOppositeBlockSplitting σ hn ∅).range
  let f₁ : Multiplicative (Fin s ⊕ Fin r → ℕ) →* σ.Extension :=
    (kpLatticeHom σ ϖ).comp (Hecke.exponentPrecompHom Sum.inl)
  let f₂ : Multiplicative (Fin s ⊕ Fin r → ℕ) →* σ.Extension :=
    (Subgroup.center σ.Extension).subtype.comp
      ((Hecke.powProdHom c).comp (Hecke.exponentPrecompHom Sum.inr))
  have hf₂ : ∀ q, f₂ q ∈ Subgroup.center σ.Extension := fun q =>
    (((Hecke.powProdHom c).comp (Hecke.exponentPrecompHom Sum.inr)) q).2
  let e := Hecke.centralTwistHom f₁ f₂ hf₂
  have hcomm (q : Fin s ⊕ Fin r → ℕ) (m) (hm : m ∈ M) :
      Commute (f₁ (.ofAdd q)) m :=
    kpLatticeHom_commute σ ϖ (fun i => kpFundamentalCentral_commute_borel σ ϖ i hm)
      (.ofAdd (q ∘ Sum.inl))
  have he : ∀ q, e (Multiplicative.ofAdd q) ∈ iwahoriPositiveMonoid KL.toSubgroup N M L := by
    intro q
    refine Submonoid.mul_mem _ ?_ (Hecke.center_le_iwahoriPositiveMonoid _ _ _ _ (hf₂ _))
    let p : Fin s → ℕ := q ∘ Sum.inl
    refine ⟨fun u hu => ?_, fun l hl => ?_, fun m hm => ?_⟩
    · exact ha.conj_mem_inf_unipotent σ D hn hϖ ∅ (fun i => latticeExponent (n := n) p (borelPos i))
        (fun i j hij => latticeExponent_antitone p (borelPos_strictMono hij).le)
        (projection_kpLatticeHom_eq_borel_blockScalar σ ϖ p) hu
    · exact ha.inv_conj_mem_inf_opposite σ D hn hϖ ∅ (fun i => latticeExponent (n := n) p (borelPos i))
        (fun i j hij => latticeExponent_antitone p (borelPos_strictMono hij).le)
        (projection_kpLatticeHom_eq_borel_blockScalar σ ϖ p) hl
    · rw [mul_assoc, ← (hcomm q m hm.2).eq, inv_mul_cancel_left]
      exact hm
  have hmid : ∀ q, ∀ m ∈ KL.toSubgroup ⊓ M,
      e (Multiplicative.ofAdd q) * m * (e (Multiplicative.ofAdd q))⁻¹ ∈ KL := by
    intro q m hm
    have h : Commute (e (.ofAdd q)) m := (hcomm q m hm.2).mul_left
      (Subgroup.mem_center_iff.mp (hf₂ _) m).symm
    rw [h.eq, mul_inv_cancel_right]
    exact hm.1
  let Γ := kpIntegralSubgroup σ ⊔ (H ⊓ Subgroup.center σ.Extension)
  have hΓc : IsCompact (Γ : Set σ.Extension) := by
    refine isCompact_sup_of_central _ _ (isCompact_kpIntegralSubgroup σ D hn) ?_ inf_le_right
    have heq : (↑(H ⊓ Subgroup.center σ.Extension) : Set σ.Extension) =
        Subtype.val '' ((kpCentralDeterminantOrder σ).ker : Set (Subgroup.center σ.Extension)) := by
      ext g
      exact ⟨fun h => ⟨⟨g, h.2⟩, h.1, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩⟩
    rw [heq]
    exact (isCompact_kpCentralDeterminantOrder_ker σ D (Nat.succ_pos _) hn).image
      continuous_subtype_val
  have hΓ : Γ ≤ Subgroup.normalizer (KL.toSubgroup : Set σ.Extension) :=
    sup_le hnorm (inf_le_right.trans (Subgroup.center_le_normalizer _))
  have hdecomp : ∀ g : σ.Extension, ∃ a ∈ Γ, ∃ b ∈ Γ, ∃ f ∈ R,
      ∃ n : Fin s ⊕ Fin r → ℕ,
        g = a * (e (Multiplicative.ofAdd n) * f) * b := by
    intro g
    obtain ⟨n, k₁, hk₁, t, ht, k₂, hk₂, z, hz, hg⟩ := hcover g
    obtain ⟨m, hm⟩ := hc ⟨z, hz⟩
    let cm : Subgroup.center σ.Extension := ∏ j, c j ^ m j
    obtain ⟨w, hwZ, hwH, hz'⟩ : ∃ w ∈ Subgroup.center σ.Extension, w ∈ H ∧
        z = (cm : σ.Extension) * w := by
      refine ⟨(cm : σ.Extension)⁻¹ * z,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ cm.2) hz, ?_, by group⟩
      rw [MonoidHom.mem_ker, map_mul,
        map_inv]
      change (kpDeterminantOrder σ (cm : σ.Extension))⁻¹ *
        kpDeterminantOrder σ
          ((⟨z, hz⟩ : Subgroup.center σ.Extension) : σ.Extension) = 1
      rw [hm, inv_mul_cancel]
    refine ⟨k₁, Subgroup.mem_sup_left hk₁, k₂ * w,
      Γ.mul_mem (Subgroup.mem_sup_left hk₂) (Subgroup.mem_sup_right ⟨hwH, hwZ⟩),
      t, ht, Sum.elim n m, ?_⟩
    have hcz := Subgroup.mem_center_iff.mp cm.2
    have he' : e (Multiplicative.ofAdd (Sum.elim n m)) =
        (kpLatticeHom σ ϖ (.ofAdd n) : σ.Extension) * cm := rfl
    rw [he', hg, hz']
    simp only [mul_assoc]
    rw [← mul_assoc k₂ (cm : σ.Extension) w, hcz k₂,
      mul_assoc (cm : σ.Extension) k₂ w, ← mul_assoc t (cm : σ.Extension),
      hcz t, mul_assoc (cm : σ.Extension) t]
  obtain ⟨S⟩ := Hecke.nonempty_fixedLevelSandwich_of_residual_iwahoriCartan KL hKL
    (Measure.haar (G := σ.Extension)) N M L (ha.factor σ D hn ∅) e he hmid Γ hΓc hΓ R hR hdecomp
  refine ⟨S.dimensionBound, fun V _ _ τ hτ hirr => ?_⟩
  have hfin : FiniteDimensional ℂ (fixedVectors τ KL.toSubgroup) :=
    (cover_isAdmissible_of_isIrreducible σ D hn V τ hτ hirr).2 KL
  have hb := S.finrank_le τ hτ hirr hfin
  calc Module.rank ℂ (fixedVectors τ K.toSubgroup)
      ≤ Module.rank ℂ (fixedVectors τ KL.toSubgroup) :=
        Submodule.rank_mono (fixedVectors_antitone τ hKLK)
    _ = (Module.finrank ℂ (fixedVectors τ KL.toSubgroup) : Cardinal) :=
        (Module.finrank_eq_rank ℂ _).symm
    _ ≤ S.dimensionBound := by exact_mod_cast hb

end Langlands.KazhdanPatterson
