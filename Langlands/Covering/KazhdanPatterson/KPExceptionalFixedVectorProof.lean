import Langlands.Covering.KazhdanPatterson.KPExceptionalFixedVectorStatement
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerStatement
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootData
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageProof
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesProof

/-! # The unramified exceptional representation has a spherical vector -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape permutationInversions)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- Kazhdan–Patterson, Theorem I.2.9(f), at a fixed cover: Lemma I.1.3, Proposition I.2.4
    and Theorem I.2.9(a), (b), (e) give a nonzero fixed vector in the exceptional image. -/
theorem kpExceptionalFixedVectorAtCover_of
    (hU : KPUnramifiedPrincipalSeriesAtCover σ hn H c hA hσ)
    (hS : KPSphericalIntertwinerAtCover σ H c hn hA hσ)
    (hE : KPExceptionalImageAtCover σ H c hn hA hσ) :
    KPExceptionalFixedVectorAtCover σ H c hn hA hσ := by
  intro D ε hD P hexc hunr hnorm g hg hgK U Q μ hμ I hI E
  let : TopologicalSpace σ.Extension := D.topology
  -- The canonical tame inducing character with the same central character (Lemma I.1.3).
  have hωc : Continuous P.centralCharacter :=
    P.continuous_character.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨⟨P', ⟨hP'ω, hP'tame⟩, -⟩, -⟩ :=
    hU D ε hD P.centralCharacter hωc (fun a => P.coefficient a) hunr hnorm
  have hexc' : IsKPExceptionalCharacter σ H c hA hσ P'.centralCharacter := by
    rw [hP'ω]; exact hexc
  have hunr' : IsKPUnramifiedCentralCharacter σ H c hA hσ P'.centralCharacter := by
    rw [hP'ω]; exact hunr
  have hnorm' : IsKPNormalizedCentralCharacter σ D P'.centralCharacter := by
    rw [hP'ω]; exact hnorm
  -- Haar measures normalized on the valuation ring.
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μF : Measure F := Measure.addHaar
  have hμF : μF.IsAddHaarMeasure := inferInstance
  obtain ⟨μ', hμ'⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hμF Fin.revPerm g
  -- The convergence chamber at a uniformizer.
  let π : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  let χ := kpRootPowerCharacter σ H c n hA hσ P'.centralCharacter
  have hconv : ∀ ij ∈ permutationInversions r Fin.revPerm, ‖((χ ij.1 ij.2 π : ℂˣ) : ℂ)‖ < 1 := by
    intro ij hij
    exact norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ _ hexc' hπ
      (Finset.mem_filter.mp hij).2.1
  -- The spherical vectors and the image of the canonical one (Proposition I.2.4).
  obtain ⟨hQ'tame, ⟨v₀, hv₀, -⟩, ⟨v₀', hv₀', -⟩, hformula⟩ :=
    hS D ε hD P' hP'tame hunr' hnorm' Fin.revPerm g hg hgK π hπ hconv μF hμF μ' hμ'
  obtain ⟨⟨I', hI'⟩, -⟩ := hE D ε P' hexc' g hg μ' hμ'.1
  have hm : (((μF (FML.ringOfIntegers F : Set F)).toReal : ℝ) : ℂ) ≠ 0 := by
    have hopen : IsOpen (FML.ringOfIntegers F : Set F) :=
      Valuation.isOpen_integer (v := ValuativeRel.valuation F)
    have hpos : μF (FML.ringOfIntegers F : Set F) ≠ 0 :=
      hopen.measure_ne_zero μF ⟨1, (FML.ringOfIntegers F).one_mem⟩
    have hfin : μF (FML.ringOfIntegers F : Set F) ≠ ⊤ :=
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_ne_top
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos hfin).ne'
  have habs : ‖((kpAbsoluteValueCharacter F π : ℂˣ) : ℂ)‖ ≤ 1 := by
    have h := norm_kpAbsoluteValueCharacter_zpow_apply_of_ord_one hπ 1
    rw [MonoidHom.zpow_apply, zpow_one] at h
    rw [h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (LocalField.residueCardinality_gt_one F).le)
      (by norm_num)
  have hs : kpSphericalIntertwiningScalar π (μF (FML.ringOfIntegers F : Set F)).toReal
      Fin.revPerm χ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ij hij => ?_
    have hij' := hconv ij hij
    refine mul_ne_zero hm (div_ne_zero ?_ (kpInverseTateFactor_ne_zero_of_norm_lt_one π _ hij'))
    apply kpInverseTateFactor_ne_zero_of_norm_lt_one
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul]
    calc ‖((kpAbsoluteValueCharacter F π : ℂˣ) : ℂ)‖ * ‖((χ ij.1 ij.2 π : ℂˣ) : ℂ)‖
        ≤ 1 * ‖((χ ij.1 ij.2 π : ℂˣ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hij'
  have hv₀'ne : (v₀' : ((P'.weylTwist hg).principalSeries hn).obj) ≠ 0 := by
    intro h
    have h0 : (P'.weylTwist hg).scalarValue hn (v₀' : ((P'.weylTwist hg).principalSeries hn).obj)
        1 = 0 := by
      rw [h]; rfl
    rw [hv₀'] at h0
    exact one_ne_zero h0
  have hI'v : I' v₀.val ≠ 0 := by
    rw [hformula I' hI' v₀ v₀' hv₀ hv₀']
    exact smul_ne_zero hs hv₀'ne
  -- The given intertwiner is nonzero: its image is irreducible.
  have hIne : ∃ y, I y ≠ 0 := by
    have hirr := ((hE D ε P hexc g hg μ hμ).2 I hI).1.1
    have hsimple := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr
    have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) E.obj.representation.asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : E.obj.representation.asModule)
    obtain ⟨y, hy⟩ := (I.mem_range _ _ x.val).mp x.property
    exact ⟨y, fun h => hx (Subtype.ext (hy.symm.trans h))⟩
  -- Transport to the canonical data by the equal-central-character isomorphisms.
  obtain ⟨Φ⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn P P' hP'ω.symm
  obtain ⟨Ψ⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn (P.weylTwist hg)
    (P'.weylTwist hg) (by
      rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
        KPPrincipalSeriesCharacter.centralCharacter_weylTwist, hP'ω])
  let eΦ := SmoothRep.equivOfIso Φ
  let eΨ := SmoothRep.equivOfIso Ψ
  let T : (P'.principalSeries hn).obj ⟶ ((P'.weylTwist hg).principalSeries hn).obj :=
    SmoothRep.ofHom ((eΨ.toIntertwiningMap.comp I).comp eΦ.symm.toIntertwiningMap)
  -- Proposition I.2.2: the homomorphisms form at most a line.
  have hreg := isKPRegular_of_isKPExceptionalCharacter σ H c hA hσ _ hexc'
  have hrank := KPPrincipalSeriesCharacter.rank_hom_principalSeries_le_one hn P'
    (P'.weylTwist hg) (hP'tame.1.trans hQ'tame.1.symm) hreg
  obtain ⟨f₀, hf₀⟩ := rank_le_one_iff.mp hrank
  obtain ⟨a, ha⟩ := hf₀ (SmoothRep.ofHom I')
  obtain ⟨b, hb⟩ := hf₀ T
  have hf₀v : SmoothRep.hom f₀ v₀.val ≠ 0 := by
    intro h
    apply hI'v
    have h1 := congrArg (fun f => SmoothRep.hom f v₀.val) ha
    change a • SmoothRep.hom f₀ v₀.val = I' v₀.val at h1
    rw [← h1, h, smul_zero]
  have hb0 : b ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := hIne
    apply hy
    have h1 := congrArg (fun f => SmoothRep.hom f (eΦ y)) hb
    change (0 : ℂ) • SmoothRep.hom f₀ (eΦ y) = eΨ (I (eΦ.symm (eΦ y))) at h1
    rw [zero_smul, Representation.Equiv.symm_apply_apply] at h1
    exact (map_eq_zero_iff eΨ (EquivLike.injective eΨ)).mp h1.symm
  -- The transported spherical vector has nonzero fixed image.
  let v := eΦ.symm v₀.val
  have hIv : I v ≠ 0 := by
    intro h
    have h1 := congrArg (fun f => SmoothRep.hom f v₀.val) hb
    change b • SmoothRep.hom f₀ v₀.val = eΨ (I v) at h1
    rw [h, map_zero] at h1
    exact smul_ne_zero hb0 hf₀v h1
  have hfixv : ∀ k : D.lift.range,
      ((P.weylTwist hg).principalSeries hn).obj.representation k (I v) = I v := by
    intro k
    rw [← I.isIntertwining]
    congr 1
    calc (P.principalSeries hn).obj.representation k (eΦ.symm v₀.val)
        = eΦ.symm ((P'.principalSeries hn).obj.representation k v₀.val) :=
          (eΦ.symm.toIntertwiningMap.isIntertwining _ _ k v₀.val).symm
      _ = eΦ.symm v₀.val :=
          congrArg _ ((Representation.mem_invariants _ _).mp v₀.property k)
  rw [Submodule.ne_bot_iff]
  refine ⟨⟨I v, (I.mem_range _ _ _).mpr ⟨v, rfl⟩⟩, ?_, ?_⟩
  · exact (Representation.mem_invariants _ _).mpr fun k => Subtype.ext (hfixv k)
  · intro h
    exact hIv (congrArg Subtype.val h)

/-- Kazhdan–Patterson, Theorem I.2.9(f), from Lemma I.1.3, Proposition I.2.4 and
    Theorem I.2.9(a), (b), (e). -/
theorem kpExceptionalFixedVector_of (hU : KPUnramifiedPrincipalSeriesStatement.{u})
    (hS : KPSphericalIntertwinerStatement.{u}) (hE : KPExceptionalImageStatement.{u}) :
    KPExceptionalFixedVectorStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr hnorm hA σ hσ
  exact kpExceptionalFixedVectorAtCover_of σ H c hn hA hσ
    (hU F r n hζ hn H hH c hc ψ hψ hr hnorm hσ) (hS F r n hζ hn H hH c hc ψ hψ hr hnorm hσ)
    (hE F r n hζ hn H hH c hc ψ hψ hr hσ)

/-- Kazhdan–Patterson, Theorem I.2.9(f): the unramified exceptional representation of a
    Kazhdan–Patterson cover has a nonzero vector fixed by the canonical lift of
    `GL_r(𝒪)`. -/
theorem kpExceptionalFixedVector : KPExceptionalFixedVectorStatement.{u} :=
  kpExceptionalFixedVector_of kpUnramifiedPrincipalSeries kpSphericalIntertwiner kpExceptionalImage

end Langlands.KazhdanPatterson
