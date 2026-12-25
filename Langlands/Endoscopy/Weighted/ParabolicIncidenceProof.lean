import Langlands.Endoscopy.Weighted.ParabolicIncidence
import Langlands.Endoscopy.Weighted.RadicalBoundProof

/-! # Compactness modulo the Levi from a contracting radical: the proof

`compactIncidence_of_conjugationBound` derives `CompactIncidenceStatement` from
`ConjugationBoundStatement`. The two applications `SliceIncidenceStatement` and
`UnitIncidenceStatement` follow from `CompactIncidenceStatement`. With
`radicalBound` the theorem `parabolicIncidenceStatement` proves
`ParabolicIncidenceStatement`. See the paired Markdown.
-/

noncomputable section
open Filter Topology Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s e

/-- Conjugation by the identity is the identity. -/
theorem parabolicIncidence_conj_one {G : Type u} [Group G] {X : Type v}
    (B : TwistedSpace G X) (p : X) : B.conj 1 p = p := by
  rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]

/-- Compact incidence over a compact class neighborhood, from the simultaneous
bounds of `ConjugationBoundStatement`. -/
theorem compactIncidence_of_conjugationBound
    (hbound : ConjugationBoundStatement.{u,v,w,s}) : CompactIncidenceStatement.{u,v,w,s} := by
  intro G _ _ _ _ _ X _ _ Y _ C _ _ _ B ι π H N t K c hB hπ hR hiso habs hK hdec T hT
  -- Twisted conjugation and the Levi inclusion are continuous.
  have hconj : Continuous (fun q : G × X => B.conj q.1 q.2) := by
    unfold TwistedSpace.conj
    exact hB.continuous_right.comp
      ((hB.continuous_left.comp (continuous_fst.inv.prodMk continuous_snd)).prodMk
        continuous_fst)
  have hι : Continuous ι := by
    have h := hR.chart.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : N))))
    refine h.congr fun y => ?_
    simp [B.one_left]
  -- The target enlarged by the compact set `K`.
  let T' : Set X := (fun q : G × X => B.conj q.1⁻¹ q.2) '' (K ×ˢ T)
  have hT' : IsCompact T' :=
    (hK.prod hT).image (hconj.comp (continuous_fst.inv.prodMk continuous_snd))
  obtain ⟨U₀, hU₀, L, A, hL, hA, hLA⟩ := hbound B ι N t π c hB hR hπ hiso T' hT'
  obtain ⟨U, hU, hUU₀, hUc⟩ := local_compact_nhds hU₀
  refine ⟨U, hU, hUc, ?_⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  -- The closed conditions on the compact product of the bounds.
  let S : Set (U × Y × G × G) := (Set.univ ×ˢ L ×ˢ A ×ˢ K) ∩
    {p | p.2.2.1 ∈ N ∧ π p.2.1 = p.1.val ∧ B.conj (p.2.2.1 * p.2.2.2) (ι p.2.1) ∈ T}
  have hS : IsCompact S := by
    refine (isCompact_univ.prod (hL.prod (hA.prod hK))).inter_right ?_
    have h₁ : IsClosed {p : U × Y × G × G | p.2.2.1 ∈ N} :=
      hR.closed.preimage (f := fun p : U × Y × G × G => p.2.2.1) (by fun_prop)
    have h₂ : IsClosed {p : U × Y × G × G | π p.2.1 = p.1.val} :=
      isClosed_eq (hπ.comp (by fun_prop)) (continuous_subtype_val.comp continuous_fst)
    have h₃ : IsClosed {p : U × Y × G × G | B.conj (p.2.2.1 * p.2.2.2) (ι p.2.1) ∈ T} :=
      hT.isClosed.preimage (f := fun p : U × Y × G × G => B.conj (p.2.2.1 * p.2.2.2) (ι p.2.1))
        (hconj.comp (((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
            (hι.comp (continuous_fst.comp continuous_snd))))
    exact h₁.inter (h₂.inter h₃)
  -- The incidence set is the image of `S` by `(a, y, n, k) ↦ (a, H n k)`.
  let f : U × Y × G × G → U × LeftQuotient H :=
    fun p => (p.1, leftQuotientMap H (p.2.2.1 * p.2.2.2))
  have hf : Continuous f :=
    continuous_fst.prodMk ((leftQuotient_isOpenQuotientMap H).continuous.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hEq : parabolicIncidence B ι π H T U = f '' S := by
    ext ⟨a, q⟩
    constructor
    · rintro ⟨g, y, hgq, hya, hgT⟩
      obtain ⟨m, hm, n, hn, k, hk, rfl⟩ := hdec g
      obtain ⟨y', hy'π, hy'ι⟩ := habs m hm y
      have hsplit : B.conj (m * n * k) (ι y) = B.conj k (B.conj n (ι y')) := by
        rw [B.conj_mul, B.conj_mul, hy'ι]
      have hmem : B.conj n (ι y') ∈ T' := by
        refine ⟨(k, B.conj (m * n * k) (ι y)), ⟨hk, hgT⟩, ?_⟩
        change B.conj k⁻¹ (B.conj (m * n * k) (ι y)) = B.conj n (ι y')
        rw [hsplit, ← B.conj_mul, mul_inv_cancel, parabolicIncidence_conj_one]
      have hπa : π y' = a.val := by rw [hy'π]; exact hya
      obtain ⟨hy'L, hnA⟩ := hLA y' (hUU₀ (hπa ▸ a.property)) n hn hmem
      refine ⟨(a, y', n, k), ⟨⟨trivial, hy'L, hnA, hk⟩, hn, hπa, ?_⟩, ?_⟩
      · rw [B.conj_mul]
        rw [hsplit] at hgT
        exact hgT
      · change (a, leftQuotientMap H (n * k)) = (a, q)
        have hgq' : leftQuotientMap H (m * n * k) = q := hgq
        rw [← hgq']
        refine congrArg (Prod.mk a) (Quotient.sound ?_)
        change QuotientGroup.rightRel H (n * k) (m * n * k)
        rw [QuotientGroup.rightRel_apply, show m * n * k * (n * k)⁻¹ = m by group]
        exact hm
    · rintro ⟨⟨a', y', n, k⟩, ⟨-, -, hπ', hT''⟩, hfp⟩
      simp only [f, Prod.mk.injEq] at hfp
      obtain ⟨rfl, rfl⟩ := hfp
      exact ⟨n * k, y', rfl, hπ', hT''⟩
  rw [hEq]
  exact hS.image hf

/-- Properness of the first projection of `LeviSlices.incidence` over a class
neighborhood, from `CompactIncidenceStatement`. -/
theorem sliceIncidence_of_compactIncidence
    (h : CompactIncidenceStatement.{u,u,u,s}) : SliceIncidenceStatement.{u,v,s,e} := by
  intro A Y _ _ _ p R _ _ _ _ O D N t c hB hR hiso hdec
  have habs : ∀ m ∈ D.M, ∀ x : O.X,
      ∃ x', O.π x' = O.π x ∧ D.incl x' = R.space.conj m (D.incl x) := by
    intro m hm x
    refine ⟨D.groupEquiv.symm ⟨m⁻¹, D.M.inv_mem hm⟩ • x, O.invariant _ _, ?_⟩
    rw [D.conjugation, MulEquiv.apply_symm_apply]
    simp
  have hchart : Continuous (R.space.chart R.point) :=
    hB.continuous_left.comp (continuous_id.prodMk continuous_const)
  have hcoset : IsCompact R.coset := R.measure.isCompact.image hchart
  obtain ⟨U, hU, -, hI⟩ := h R.space D.incl O.π D.M N t R.measure.K c hB O.cont hR hiso habs
    R.measure.isCompact hdec R.coset hcoset
  refine ⟨U, hU, ?_⟩
  have : CompactSpace (D.incidence U) :=
    isCompact_iff_compactSpace.mp (show IsCompact (D.incidence U) from hI)
  exact (continuous_fst.comp continuous_subtype_val).isProperMap

/-- The compact bound modulo `H` for the twisted unit at one point, from
`CompactIncidenceStatement`. -/
theorem unitIncidence_of_compactIncidence
    (h : CompactIncidenceStatement.{u,v,s,e}) : UnitIncidenceStatement.{u,v,w,s,e} := by
  intro G _ _ _ _ _ M _ X _ _ Y _ C _ _ _ B U D ι π H N j t y hB hπ hπD hleft hright hR hiso
    hdec
  have habs : ∀ m ∈ H, ∀ x : Y, ∃ x', π x' = π x ∧ ι x' = B.conj m (ι x) := by
    intro m hm x
    refine ⟨D.conj (j.symm ⟨m, hm⟩) x, hπD _ _, ?_⟩
    simp [TwistedSpace.conj, hright, hleft]
  let T₀ : Set X := (fun k => B.left k U.origin) '' (U.K : Set G)
  have hT₀ : IsCompact T₀ :=
    U.isCompact.image (hB.continuous_left.comp (continuous_id.prodMk continuous_const))
  obtain ⟨V, hV, -, hI⟩ := h B ι π H N t U.K (π y) hB hπ hR hiso habs U.isCompact hdec T₀ hT₀
  refine ⟨Prod.snd '' parabolicIncidence B ι π H T₀ V, hI.image continuous_snd, ?_⟩
  intro g hg
  refine ⟨(⟨π y, mem_of_mem_nhds hV⟩, leftQuotientMap H g), ⟨g, y, rfl, rfl, ?_⟩, rfl⟩
  by_contra hnot
  exact hg (Set.indicator_of_notMem hnot _)

/-- Compactness modulo the Levi from a contracting radical: compact incidence
over a compact class neighborhood, the proper projection for `LeviSlices`, and
the compact bound modulo the Levi for the twisted unit at a point. -/
theorem parabolicIncidenceStatement : ParabolicIncidenceStatement.{u,v,w,s,e} :=
  ⟨compactIncidence_of_conjugationBound radicalBound.2,
    sliceIncidence_of_compactIncidence (compactIncidence_of_conjugationBound radicalBound.2),
    unitIncidence_of_compactIncidence (compactIncidence_of_conjugationBound radicalBound.2)⟩

end Langlands.Endoscopy.Weighted.Unramified
