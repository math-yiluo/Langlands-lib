import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.FourierRanks

/-!
# Reduction of Laumon's lissity criterion for perverse sheaves on a curve

Laumon 1987, Lemme (2.2.1.1), p. 155. This module proves `CurvePerverseLissityStatement` from
`LocalTermsStatement`, `ClosedStalkVanishingStatement` and `PunctualFreeSpecializationStatement`.

Let the Weil realization of `K` be perverse, `F = 𝓗⁻¹K` and `z` a closed point. The module
`Langlands.Correspondence.Laumon.CurvePerverseLocalTerms` computes `r(K) = -rank F`,
`r_z(K) = -dim F_z̄ + dim (𝓗⁰)_z̄` and `s_z(K) = -sw_z(F)`, so that
`a_z(K) = (r(K) - r_z(K)) - sw_z(F)` and `r(K) - r_z(K) = (dim F_z̄ - rank F) - dim (𝓗⁰)_z̄`.
The Swan conductor is nonnegative and `PunctualFreeSpecializationStatement` gives
`dim F_z̄ ≤ rank F`; this proves the two inequalities, and shows that each of `a_z(K) = 0` and
`r_z(K) = r(K)` forces `dim F_z̄ = rank F` and `(𝓗⁰)_z̄ = 0`. Then `F` is lisse near `z`
(`PunctualFreeSpecializationStatement`), the other cohomology sheaves vanish near `z`, so `K` is
lisse at `z`; and lissity at `z` gives `a_z(K) = 0` by `LocalTermsStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- A sheaf whose restriction to an open `U` is lisse has lisse restriction to every open
`W ⊆ U`. -/
theorem isAdicLisseSheaf_upperStar_ι_of_le {ℓ : ℕ} [Fact ℓ.Prime] {C : Scheme.{u}}
    {F : AdicSheaf ℓ C} {W U : C.Opens} (hWU : W ≤ U)
    (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F)) : IsAdicLisseSheaf ((W.ι)^*ᵃ[ℓ].obj F) :=
  IsAdicLisseSheaf.of_iso (((adicUpperStarComp ℓ (C.homOfLE hWU) U.ι).app F).symm ≪≫
    (adicUpperStarCongr ℓ (C.homOfLE_ι hWU)).app F) (hU.upperStar (C.homOfLE hWU))

section Lisse

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]

/-- Granting `LocalTermsStatement`: a complex that is lisse at a closed point `z` has total
conductor `a_z(K) = 0`. -/
theorem totalConductor_eq_zero_of_isLisseAtPoint (hlt : LocalTermsStatement.{u})
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧} {z : X.left.finitePoints}
    (h : IsLisseAtPoint ℓ X.left K z.1) : totalConductor k ℓ X K z = 0 := by
  obtain ⟨U, hzU, hU⟩ := h
  have : Nonempty U := ⟨⟨z.1, hzU⟩⟩
  obtain ⟨hr, hs⟩ := ((hlt k ℓ X).2.1 K).2.2.2.2.2.2.1 U hU z hzU
  unfold totalConductor
  rw [hr, hs]
  ring

/-- Granting `ClosedStalkVanishingStatement`: if the Weil realization of `K` is perverse, the
stalk of `𝓗⁰` at the closed point `z` vanishes and `𝓗⁻¹K` is lisse on an open neighbourhood of
`z`, then `K` is lisse at `z`. -/
theorem isLisseAtPoint_of_isCurvePerverse (hvan : ClosedStalkVanishingStatement.{u})
    {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (hP : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj K))
    {z : X.left.finitePoints} (h0 : stalkDimension k ℓ X K 0 z = 0) {U : X.left.Opens}
    (hzU : z.1 ∈ U)
    (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K (-1)))) :
    IsLisseAtPoint ℓ X.left K z.1 := by
  obtain ⟨V, -, hVmem, hV⟩ := exists_open_isZero_of_isCurvePerverse hvan hP
  refine ⟨U ⊓ V, ⟨hzU, (hVmem z).2 h0⟩, fun i ↦ ?_⟩
  by_cases hi : i = -1
  · subst hi
    exact isAdicLisseSheaf_upperStar_ι_of_le inf_le_left hU
  · exact isAdicLisseSheaf_upperStar_ι_of_le inf_le_right (IsAdicLisseSheaf.of_isZero (hV i hi))

end Lisse

/-- **Laumon's lissity criterion, from its inputs** (Laumon, Lemme (2.2.1.1), p. 155).
`LocalTermsStatement`, `ClosedStalkVanishingStatement` and `PunctualFreeSpecializationStatement`
imply `CurvePerverseLissityStatement`. -/
theorem curvePerverseLissityStatement_of_inputs (hlt : LocalTermsStatement.{u})
    (hvan : ClosedStalkVanishingStatement.{u}) (hspec : PunctualFreeSpecializationStatement.{u}) :
    CurvePerverseLissityStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ K hP z
  have hr := genericRank_eq_of_isCurvePerverse hvan hP
  have hrz := stalkRank_eq_of_isCurvePerverse hP z
  have hs := localSwanTerm_eq_of_isCurvePerverse hlt hvan hP z.1
  have hsw := sheafSwan_nonneg (curveCohomologySheaf ℓ X.left K (-1)) z.1
  obtain ⟨hle, hlis⟩ := hspec k ℓ X K (-1) hP.2.2 z
  have ha : totalConductor k ℓ X K z =
      ((genericRank ℓ X.left K - stalkRank k ℓ X K z : ℤ) : ℝ) -
        sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K (-1)) z.1 := by
    unfold totalConductor
    rw [hs]
    push_cast
    ring
  have hdiff : genericRank ℓ X.left K - stalkRank k ℓ X K z =
      (stalkDimension k ℓ X K (-1) z : ℤ) -
        (Module.finrank (PadicAlgCl ℓ)
          (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) : ℤ) -
        (stalkDimension k ℓ X K 0 z : ℤ) := by
    rw [hr, hrz]
    ring
  have hle' : (stalkDimension k ℓ X K (-1) z : ℤ) ≤
      (Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) : ℤ) := by
    exact_mod_cast hle
  have hlisse : (stalkDimension k ℓ X K 0 z = 0 ∧ ∃ U : X.left.Opens, z.1 ∈ U ∧
      IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K (-1)))) →
      IsLisseAtPoint ℓ X.left K z.1 := fun ⟨h0, _, hzU, hU⟩ ↦
    isLisseAtPoint_of_isCurvePerverse hvan hP h0 hzU hU
  have hcond : totalConductor k ℓ X K z = 0 →
      stalkDimension k ℓ X K (-1) z = Module.finrank (PadicAlgCl ℓ)
          (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) ∧
        stalkDimension k ℓ X K 0 z = 0 := by
    intro h
    rw [ha, hdiff] at h
    push_cast at h
    have hle'' : (stalkDimension k ℓ X K (-1) z : ℝ) ≤ (Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) : ℝ) := by
      exact_mod_cast hle
    have h0 : (0 : ℝ) ≤ (stalkDimension k ℓ X K 0 z : ℝ) := Nat.cast_nonneg _
    constructor
    · exact_mod_cast (by linarith : (stalkDimension k ℓ X K (-1) z : ℝ) =
        (Module.finrank (PadicAlgCl ℓ)
          (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) : ℝ))
    · exact_mod_cast (by linarith : (stalkDimension k ℓ X K 0 z : ℝ) = 0)
  have hrank : stalkRank k ℓ X K z = genericRank ℓ X.left K →
      stalkDimension k ℓ X K (-1) z = Module.finrank (PadicAlgCl ℓ)
          (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) ∧
        stalkDimension k ℓ X K 0 z = 0 := by
    intro h
    have h' : genericRank ℓ X.left K - stalkRank k ℓ X K z = 0 := by rw [h, sub_self]
    rw [hdiff] at h'
    omega
  have hfrom : stalkDimension k ℓ X K (-1) z = Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K (-1))) ∧
      stalkDimension k ℓ X K 0 z = 0 → IsLisseAtPoint ℓ X.left K z.1 :=
    fun ⟨h1, h0⟩ ↦ hlisse ⟨h0, hlis h1⟩
  have hiv : IsLisseAtPoint ℓ X.left K z.1 → totalConductor k ℓ X K z = 0 :=
    totalConductor_eq_zero_of_isLisseAtPoint hlt
  refine ⟨?_, ?_, ⟨fun h ↦ hiv (hlisse h), fun h ↦ ⟨(hcond h).2, hlis (hcond h).1⟩⟩,
    ⟨fun h ↦ ?_, fun h ↦ hiv (hfrom (hrank h))⟩, ⟨hiv, fun h ↦ hfrom (hcond h)⟩⟩
  · rw [ha]
    linarith
  · rw [hdiff]
    omega
  · obtain ⟨h1, h0⟩ := hcond h
    have h' : genericRank ℓ X.left K - stalkRank k ℓ X K z = 0 := by
      rw [hdiff, h1, h0]
      ring
    linarith

/-- **Laumon's lissity criterion, from the conjunction of its inputs**: `LocalTermsStatement` and
`CurvePerverseLissityInputStatement` imply `CurvePerverseLissityStatement`. -/
theorem curvePerverseLissityStatement_of_inputStatement (hlt : LocalTermsStatement.{u})
    (h : CurvePerverseLissityInputStatement.{u}) : CurvePerverseLissityStatement.{u} :=
  curvePerverseLissityStatement_of_inputs hlt h.1 h.2

end Langlands.Henniart.Laumon
