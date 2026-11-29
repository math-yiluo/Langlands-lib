import Langlands.Representation.Exponents.LeviCompletionIwahoriFormulaStatement
import Langlands.Representation.Exponents.LeviJacquetContragredientStructure
import Langlands.Representation.Jacquet.CompletionTransitions
import Langlands.Representation.Smooth.CompactCompletionPullback
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof

/-! # Extension of the quotient formula to all Iwahori factorizations -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme Langlands.CompactCompletion
open Langlands.HarishChandraSchwartz (CompactOpenSubgroup)

/-- Compact averaging on a common radical-fixed component extends the
Jacquet quotient formula from the contraction indices. -/
theorem leviCompletionIwahoriFormula : LeviCompletionIwahoriFormulaStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P Pbar M N Nbar p m n hp hm hn pbar mbar nbar hpbar hmbar hnbar hLevi hPP
  have := hmbar.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology mbar hmbar
  have := leviPoints_nonarchimedeanGroup pbar mbar hpbar hmbar
  intro r NG NbarG MG incM
  let e := leviPointsEquiv pbar mbar hpbar hmbar

  obtain ⟨χ, hPχ, hMχ⟩ :=
    DynamicLeviConjugacy.exists_cocharacter_parabolic_levi parabolicDynamic
      dynamicGeometricUnipotentRadical hG hpbar hmbar
  have hNbar : NbarG = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) :=
    pointImage_radical_eq_dynamic dynamicGeometricUnipotentRadical hG χ hpbar hPχ hnbar
  have hM : MG = (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    dsimp only [MG]
    rw [pointImage_eq_range_carrier, hMχ]
  have hN : NG = (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).carrier
      (Over.mk (𝟙 _)) := by
    apply pointImage_opposite_radical_eq_dynamic parabolicDynamic
      oppositeDynamicParabolicUniqueness hG χ mbar hPχ hMχ hp hm hn hLevi.symm
    rw [inf_comm, hPP, hLevi]
  obtain ⟨g, hc, hB⟩ :=
    RationalPointFamily.dynamic_exists_central_hasOppositeIwahoriContractionBasis hG χ
  have hcentral : ∀ z ∈ MG, z * g = g * z := by
    simpa only [hM] using hc
  have hBasis : Jacquet.HasOppositeIwahoriContractionBasis NbarG MG NG g := by
    simpa only [hNbar, hM, hN] using hB

  intro π x y hFormula K hfactor KM hKM
  let ρ := π.representation
  let τ := (r.obj π).representation
  let hτ := (r.obj π).isSmooth
  let q : π →ₗ[ℂ] r.obj π := Jacquet.Localization.mk ρ NbarG 1
  have hq (z : rationalPoints M) (v : π) : τ z (q v) = q (ρ (incM z) v) := rfl

  obtain ⟨L₀, hL₀, hL₀K, hLbar, hLN⟩ := hBasis K.1 K.1.isOpen K.1.one_mem
  let L : CompactOpenSubgroup (rationalPoints G) := ⟨L₀, hL₀⟩
  have hLK : L.1 ≤ K.1 := hL₀K
  let LM := compactIndexComap e (Jacquet.leviCompactIndex MG
    (isClosed_leviPoints pbar mbar hpbar hmbar) L)
  have hLM (z : rationalPoints M) : z ∈ LM.1 ↔ incM z ∈ L.1 := Iff.rfl
  have hLMK : LM.1 ≤ KM.1 := fun z hz => (hKM z).2 (hLK ((hLM z).1 hz))

  let C := K.1.toSubgroup ⊓ NG
  have hC : IsCompact (C : Set (rationalPoints G)) :=
    K.2.inter_right (isClosed_pointImage_comp p n hp.isClosedSubgroup hn.1.isClosedSubgroup)
  obtain ⟨S, hS, hSL⟩ := cofinal_fixed_components_of_fixed
    ρ π.isSmooth C hC x.1 (fun n hn => x.property n hn.2) L
  let w := x.1.1 S
  have havg (A : CompactOpenSubgroup (rationalPoints G)) (hAK : A.1 ≤ K.1)
      (hA : ∀ a ∈ A.1, ∃ b ∈ A.1.toSubgroup ⊓ NbarG,
        ∃ z ∈ A.1.toSubgroup ⊓ MG, ∃ c ∈ A.1.toSubgroup ⊓ NG, a = b * z * c)
      (AM : CompactOpenSubgroup (rationalPoints M))
      (hAM : ∀ z, z ∈ AM.1 ↔ incM z ∈ A.1) :
      q (Compact.averageMap ρ π.isSmooth A.1 A.2 w) =
        Compact.averageMap τ hτ AM.1 AM.2 (q w) := by
    let av := Compact.averageMap ρ π.isSmooth A.1 A.2
    let avM := Compact.averageMap τ hτ AM.1 AM.2
    have hfix : q (av w) ∈ fixedVectors τ AM.1.toSubgroup := by
      intro z
      change τ z.val (q (av w)) = q (av w)
      rw [hq]
      exact congrArg q (Jacquet.apply_eq_of_mem_fixedVectors ρ
        (Compact.averageMap_mem_fixedVectors ρ π.isSmooth A.1 A.2 w) ((hAM z).1 z.property))
    refine (Compact.averageMap_id τ hτ AM.1 AM.2 (q (av w)) hfix).symm.trans ?_
    change (avM.comp q) (av w) = avM (q w)
    apply Jacquet.map_averageMap_of_forall_eq ρ π.isSmooth A.1 A.2 (avM.comp q) w
    intro a
    obtain ⟨b, hb, z, hz, c, hc, ha⟩ := hA a.val a.property
    obtain ⟨zM, hzM⟩ := e.surjective ⟨z, hz.2⟩
    have hzM' : incM zM = z := congrArg Subtype.val hzM
    have hzAM : zM ∈ AM.1 := (hAM zM).2 (hzM'.symm ▸ hz.1)
    have hcfix : ρ c w = w :=
      Jacquet.apply_eq_of_mem_fixedVectors ρ hS ⟨hAK hc.1, hc.2⟩
    have hqB : q (ρ b (ρ z w)) = q (ρ z w) := by
      change Jacquet.Localization.mk ρ NbarG 1 (ρ b (ρ z w)) =
        Jacquet.Localization.mk ρ NbarG 1 (ρ z w)
      simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using
        Jacquet.Localization.mk_apply_subgroup ρ NbarG 1 ⟨b, hb.2⟩ (ρ z w)
    change avM (q (ρ a.val w)) = avM (q w)
    rw [ha, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hcfix, hqB,
      ← hzM', ← hq]
    exact Jacquet.averageMap_apply_of_mem τ hτ AM.1 AM.2 hzAM (q w)

  have hxL := x.1.property L S hSL
  have hxK := x.1.property K S (hSL.trans hLK)
  have havgL := havg L hLK hLN.factor LM hLM
  have havgK := havg K le_rfl hfactor KM hKM
  calc
    y.1 KM = Compact.averageMap τ hτ KM.1 KM.2 (y.1 LM) :=
      (y.property KM LM hLMK).symm
    _ = Compact.averageMap τ hτ KM.1 KM.2 (q (x.1.1 L)) :=
      congrArg (Compact.averageMap τ hτ KM.1 KM.2) (hFormula L g hcentral hLbar LM hLM)
    _ = Compact.averageMap τ hτ KM.1 KM.2 (q w) := by
      rw [← hxL, havgL, Jacquet.averageMap_averageMap_of_le τ hτ KM.1 LM.1 KM.2 LM.2 hLMK]
    _ = q (x.1.1 K) := havgK.symm.trans (congrArg q hxK)

end Langlands.Aubert.General.RepresentedParabolic
