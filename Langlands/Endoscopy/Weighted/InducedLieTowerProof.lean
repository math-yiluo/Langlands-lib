import Langlands.Endoscopy.Weighted.InducedLieTower
import Langlands.Endoscopy.Weighted.RegularFacetProof
import Langlands.Endoscopy.Weighted.CompactLieMeasureProof

/-! # Comparison at every proper elliptic descendant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard Langlands.Ngo.Nonstandard

/-- Support descends along the restriction of the regular parameter. -/
theorem InducedLieDiagram.Realization.supported {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram r S}
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} (X : D.Realization π) (hs : ∀ i, (X.units i).Supported)
    (b : RegularParameter π r S) : (X.atParameter b).Supported := by
  intro i a g h
  exact ((D.restrict i).integral_iff b).mp (hs i _ a g h)

section

-- The universe parameters of `InducedLieTowerStatement`, in its order.
universe u_1 u_2 u_3 u_4 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_20
  u_5 u_6 u_7 u_8 u_9

theorem inducedLieTower {A : BasedDatum.{u_5,u_6,u_7}} {Γ : Type u_1} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram.{u_8,u_9,u_10,u_1,u_5,u_6,u_7} r S}
    {k : Type u_2} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u_3} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u_4} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : InducedLieDiagram.Realization.{u_3,u_11,u_12,u_13,u_14,u_15,u_1,u_5,u_6,u_7,u_8,u_9,u_10}
      D π)
    (Y : InducedLieDiagram.Realization.{u_4,u_16,u_17,u_18,u_19,u_20,u_1,u_5,u_6,u_7,u_8,u_9,u_10}
      D π')
    (N : ℕ) :
    InducedLieTowerStatement P Q X Y N := by
  intro hg hr
  have hm (b : RegularParameter π r S) (c : RegularParameter π' r S)
      (h : RegularParameter.Matches P Q b c) (i : InducedLieDiagram.Occurring r S) :
      RegularParameter.Matches P Q ((D.restrict i).map b) ((D.restrict i).map c) :=
    h.restrict (D.restrict i) hg hr
      (regularLabelling P.grading π π₀ _ _) (regularLabelling Q.grading π' π₀ _ _)
  refine ⟨X.supported, Y.supported,
    fun b c h i => ⟨(D.restrict i).e.finrank_eq.trans_le hr, hm b c h i⟩, ?_⟩
  intro hcomp b c h hb hc _
  have heq := (X.atParameter b).compactRatio_eq_of_matches (Y.atParameter c)
    D.levi (hg.weyl_unit hr r) h
  obtain ⟨m, dt, hdt, hmt⟩ := (X.atParameter b).exists_reductionMeasures
  obtain ⟨n, du, hdu, hnu⟩ := (Y.atParameter c).exists_reductionMeasures
  refine ⟨m, n, Eq, ⟨dt, hdt, hmt⟩, ⟨du, hdu, hnu⟩, rfl, ?_, ?_⟩
  · intro i j hij
    subst j
    exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · intro i j hij
    subst j
    obtain ⟨e, count, dim, ratio, hfac, _⟩ := hcomp i _ _ (hm b c h i)
      (((D.restrict i).integral_iff b).mpr hb) (((D.restrict i).integral_iff c).mpr hc)
    let := X.hausdorff i ((D.restrict i).map b)
    let := X.regular i ((D.restrict i).map b)
    let := X.right i ((D.restrict i).map b)
    let := Y.hausdorff i ((D.restrict i).map c)
    let := Y.regular i ((D.restrict i).map c)
    let := Y.right i ((D.restrict i).map c)
    exact ⟨e, count, dim, fun _ => 1,
      hfac.to_reduction hdt hdu (X.standard i _) (Y.standard i _) (hmt i) (hnu i) heq⟩

end

end Langlands.Endoscopy.Weighted
