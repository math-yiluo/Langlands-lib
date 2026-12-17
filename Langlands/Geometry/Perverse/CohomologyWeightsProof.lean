import Langlands.Geometry.Perverse.CohomologyWeights
import WeilConjectures.WeilSheaf.PoincareDualityLisseEquiv
import WeilConjectures.WeilSheaf.VerdierDualLocalization
import WeilConjectures.WeilSheaf.Finiteness
import WeilConjectures.DeligneLaumon.Reduction.DirectImage
import WeilConjectures.DeligneLaumon.Reduction.MixedStalk
import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.WeightGap

/-! # Geometric cohomology and bounds on Frobenius eigenvalues -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

/-- Over the base point the stalk bound is the global sections bound. -/
lemma globalSections_weights {H : WeilSheaf k ℓ (Spec (.of k))} (h : H.HasWeightsAtMost ι w) :
    H.globalSections.HasWeightsAtMost ι (Nat.card k) w := by
  have hy := Scheme.Hom.mem_finitePoints_of_comp_eq_id
    (Spec (.of k) ↘ Spec (.of k)) (𝟙 _) (Category.id_comp _) (IsLocalRing.closedPoint k)
  let y : (Spec (.of k)).finitePoints := ⟨_, hy⟩
  have hd : (Spec (.of k) ↘ Spec (.of k)).degreeOver y.1 = 1 :=
    Scheme.Hom.degreeOver_eq_one_of_comp_eq_id _ (𝟙 _) (Category.id_comp _) _
  let s := (Spec (.of k) ↘ Spec (.of k)).geometricFiberPointOfFinitePoint y
  have : IsIso s := by
    have hp : IsIso (pullback.snd (Spec (.of k) ↘ Spec (.of k))
        (Scheme.specAlgebraicClosure k).hom) := by
      change IsIso (pullback.snd (𝟙 _) _)
      infer_instance
    have hs : s ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
    exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ hp (IsIso.id _) hs
  have h' := h y
  rw [Scheme.Hom.residueCard, hd, pow_one] at h'
  suffices ∀ (n : ℕ) (_ : n = 1) (hs : s ≫
      ((Spec (.of k) ↘ Spec (.of k)).geometricGaloisFrobenius ^ n).asIso.hom =
      (specGeometricFrobenius k ^ n).asIso.hom ≫ s),
      (H.stalkAt s n hs).HasWeightsAtMost ι (Nat.card k) w →
        H.globalSections.HasWeightsAtMost ι (Nat.card k) w from
    this _ hd (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow _ y) h'
  rintro _ rfl hs ht
  obtain ⟨e⟩ := H.nonempty_equiv_globalSections_stalkAt s hs
  exact ht.of_equiv e

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  {K : WeilComplex k ℓ X}

lemma compactCohomology_weights (h : K.IsMixedOfWeightsAtMost ι w) (i : ℤ) :
    (K.compactlySupportedCohomology i).HasWeightsAtMost ι (Nat.card k) (w + i) :=
  globalSections_weights ((h.derivedLowerShriek (X ↘ Spec (.of k))) i).hasWeightsAtMost

/-- The exchange of `Ra_*` and `Ra_!` for the structure morphism, evaluated at the point. -/
lemma compactCohomology_dual (K : WeilComplex k ℓ X) (i : ℤ) :
    Nonempty (((weilDual K).compactlySupportedCohomology (-i)).Equiv (K.cohomology i).dual) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek_of_separated_base (k₀ := k) (l := ℓ)
    (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek_of_separated_base (k₀ := k) (l := ℓ)
    (Spec (.of k) ↘ Spec (.of k))
  let A := (WeilComplex.derivedLowerStar (X ↘ Spec (.of k))).obj K
  obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_derivedLowerStar_iso (X ↘ Spec (.of k)) K
  obtain ⟨d⟩ := WeilSheaf.nonempty_homologySheaf_neg_verdierDual_iso_dual A i
  obtain ⟨g⟩ := WeilSheaf.nonempty_equiv_globalSections_dual _
    (WeilSheaf.isLisse_of_isFinite_of_isReduced ((WeilComplex.homologySheaf i).obj A))
  exact ⟨(WeilSheaf.globalSectionsEquivOfIso
    ((WeilComplex.homologySheaf (-i)).mapIso e.symm ≪≫ d)).trans g⟩

lemma cohomology_weights_ge (h : WeilWeightGE ι w K) (i : ℤ) :
    FrobeniusWeightGE ι (Nat.card k) (w + i) (K.cohomology i) := by
  let N := K.cohomology i
  obtain ⟨e⟩ := compactCohomology_dual K i
  have hd := (compactCohomology_weights h (-i)).of_equiv e.symm
  intro α hα
  obtain ⟨hne, ha⟩ := FrobeniusModule.hasEigenvalue_div_of_dual (N := N) (D := N.dual)
    (LinearEquiv.refl _ _) 1 (by
      intro f x
      rw [one_mul]
      exact DFunLike.congr_fun (N.dual_frobenius_comp_frobenius f) x) hα
  have hb := hd _ ha
  rw [one_div, map_inv₀, norm_inv, Int.cast_neg, ← neg_add, neg_div, Real.rpow_neg
    (Nat.cast_nonneg _)] at hb
  exact (inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr hne))
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos) _)).mp hb

theorem cohomologyWeights : CohomologyWeightsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ K i
  refine ⟨compactCohomology_dual K i, fun ι w ↦
    ⟨fun h ↦ compactCohomology_weights h i, ?_, ?_⟩⟩
  · intro h
    let N := K.cohomology i
    have hN := cohomology_weights_ge h i
    have hq : 1 < (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card
    refine ⟨hN, ?_, ?_⟩
    · intro hw x hx
      by_contra hx0
      have hev : N.frobeniusEnd.HasEigenvector 1 x :=
        Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
          (by rw [one_smul]; exact hx), hx0⟩
      have hb := hN _ (Module.End.hasEigenvalue_of_hasEigenvector hev)
      rw [map_one, norm_one] at hb
      exact (Real.one_lt_rpow hq (by positivity)).not_ge hb
    · intro M v hM hv g hg
      by_contra hne
      obtain ⟨α, ha, hb⟩ := FrobeniusModule.exists_hasEigenvalue_of_ne_zero
        (M := M) (N := N) g hg hne
      exact (Real.rpow_lt_rpow_of_exponent_lt hq (div_lt_div_of_pos_right hv
        (by norm_num : (0 : ℝ) < 2))).not_ge ((hN α hb).trans (hM α ha))
  · intro _ h α hα
    obtain ⟨e⟩ := WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology K i
    exact le_antisymm ((compactCohomology_weights h.1 i).of_equiv e.symm α hα)
      (cohomology_weights_ge h.2 i α hα)

end Langlands.Geometry.Perverse
