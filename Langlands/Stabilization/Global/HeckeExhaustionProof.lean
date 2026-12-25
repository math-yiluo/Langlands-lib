import Langlands.Stabilization.Global.HeckeExhaustion

/-! # Proof of the reindexing of the ordinary discrete spectrum by linear parameters -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open scoped Classical
open Langlands.Endoscopy.Parameter.GlobalGL Langlands.Analysis
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Global

universe u i

namespace HeckeSimple

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} (G : HeckeSimple F K A N)

/-- Under exhaustion and the partition, a pair outside the simultaneous parameter
image has no isotypic part, at nonnegative and at negative radius. -/
theorem parts_not_nonempty (hE : G.Exhaustive) (hP : G.D.Partition G.T.transfer.val)
    (t : ℝ) (c : G.Z.U.CA G.Z.D) (h : ¬ G.P.Occurs t c) :
    ¬ (G.D.parts G.T.transfer.val t c).Nonempty := by
  intro hn
  have ht := hP.nonneg t c hn
  rw [hE t ht c h] at hn
  exact Set.not_nonempty_empty hn

/-- The closed sum over an excluded pair is zero. -/
theorem space_eq_bot (hE : G.Exhaustive) (hP : G.D.Partition G.T.transfer.val)
    (t : ℝ) (c : G.Z.U.CA G.Z.D) (h : ¬ G.P.Occurs t c) :
    space (G.D.parts G.T.transfer.val t c) = ⊥ := by
  have hn := G.parts_not_nonempty hE hP t c h
  rw [eq_bot_iff]
  refine Submodule.topologicalClosure_minimal _
    (iSup_le fun (E : G.D.parts G.T.transfer.val t c) => (hn ⟨E.1, E.2⟩).elim) ?_
  rw [Submodule.bot_coe]
  exact isClosed_singleton

/-- Every isotypic part lies over the two labels of exactly one parameter. -/
theorem unique_label (hc : Function.Injective G.P.c) (hE : G.Exhaustive)
    (hP : G.D.Partition G.T.transfer.val) (b : G.D.Parts) : ∃! ψ, b ∈ G.selected ψ := by
  obtain ⟨t, c, hb⟩ := hP.exhaustive b
  have hoc : G.P.Occurs t c := by
    by_contra h
    exact G.parts_not_nonempty hE hP t c h ⟨b, hb⟩
  obtain ⟨ψ, rfl, rfl⟩ := hoc
  refine ⟨ψ, hb, fun φ hφ => ?_⟩
  by_contra hne
  have hpair : (G.P.t φ, G.P.c φ) ≠ (G.P.t ψ, G.P.c ψ) := fun e =>
    hne (hc (Prod.ext_iff.mp e).2)
  exact Set.disjoint_left.mp (hP.disjoint _ _ _ _ hpair) hφ hb

/-- Distinct parameters select disjoint sets of isotypic parts. -/
theorem disjoint_selected (hc : Function.Injective G.P.c) (hP : G.D.Partition G.T.transfer.val)
    {ψ φ : LinearParameters A N} (h : ψ ≠ φ) : Disjoint (G.selected ψ) (G.selected φ) :=
  hP.disjoint _ _ _ _ fun e => h (hc (Prod.ext_iff.mp e).2)

/-- The summands of distinct parameters are orthogonal. -/
theorem summand_isOrtho (hc : Function.Injective G.P.c) (hP : G.D.Partition G.T.transfer.val)
    {ψ φ : LinearParameters A N} (h : ψ ≠ φ) : (G.summand ψ).IsOrtho (G.summand φ) := by
  apply isOrtho_topologicalClosure
  rw [Submodule.isOrtho_iSup_left]
  intro E
  rw [Submodule.isOrtho_iSup_right]
  intro E'
  apply G.D.regular.pairwise
  intro he
  have hE' : E.1 ∈ G.selected φ := by
    rw [show E.1 = E'.1 from he]
    exact E'.2
  exact Set.disjoint_left.mp (G.disjoint_selected hc hP h) E.2 hE'

/-- The summands have closed span the discrete subspace. -/
theorem closure_iSup_summand (hc : Function.Injective G.P.c) (hE : G.Exhaustive)
    (hP : G.D.Partition G.T.transfer.val) :
    (⨆ ψ, G.summand ψ).topologicalClosure = G.discrete := by
  have key : (⨆ ψ, G.summand ψ).topologicalClosure = (sSup G.D.Parts).topologicalClosure := by
    apply le_antisymm
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun ψ => ?_)
        (Submodule.isClosed_topologicalClosure _)
      exact Submodule.topologicalClosure_mono (iSup_le fun E => le_sSup E.1.2)
    · refine Submodule.topologicalClosure_mono (sSup_le fun E hE' => ?_)
      obtain ⟨ψ, hψ, -⟩ := G.unique_label hc hE hP ⟨E, hE'⟩
      have h1 : E ≤ ⨆ E' : G.selected ψ, (E'.1.1 : Submodule ℂ _) :=
        le_iSup_of_le (⟨⟨E, hE'⟩, hψ⟩ : G.selected ψ) le_rfl
      exact h1.trans ((Submodule.le_topologicalClosure _).trans (le_iSup G.summand ψ))
  exact key.trans (topologicalClosure_sSup_isotypicParts
    (Langlands.Global.norm_canonicalL2RightAction G.D.reductive))

/-- The Hilbert direct sum decomposition of the discrete subspace. -/
theorem decomposition (hc : Function.Injective G.P.c) (hE : G.Exhaustive)
    (hP : G.D.Partition G.T.transfer.val) : G.Decomposition := by
  have horth : Pairwise fun ψ φ => (G.summand ψ).IsOrtho (G.summand φ) :=
    fun _ _ h => G.summand_isOrtho hc hP h
  have hspan := G.closure_iSup_summand hc hE hP
  have hhil : IsHilbertSum ℂ (fun ψ => G.inside ψ) (fun ψ => (G.inside ψ).subtypeₗᵢ) :=
    isHilbertSum_comap_of_closure_iSup G.discrete (fun ψ => G.summand ψ) horth hspan
  exact
    { empty := fun t c h => G.space_eq_bot hE hP t c h
      unique := G.unique_label hc hE hP
      invariant := fun ψ =>
        Langlands.TraceFormula.TwistedDiscrete.SelectedTrace.invariant (G.selected ψ)
      orthogonal := horth
      span := hspan
      hilbert := hhil
      projections := fun x =>
        Langlands.TraceFormula.IsotypicTrace.hasSum_starProjection_of_isHilbertSum _ hhil x }

/-- A grouped class expansion whose components vanish on symmetric tests outside the
parameter image at radius `t` gives the parameter expansion at `t`. -/
theorem parameterExpansion_of_grouped (hc : Function.Injective G.P.c) {t : ℝ}
    (I : G.X.D.space →ₗ[ℂ] ℂ) (C : ℝ → G.X.U.ClassParts G.X.D)
    (hg : G.X.Grouped G.T.transfer.val I (C t))
    (hs : ∀ c, ¬ G.P.Occurs t c → ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
      G.X.component G.T.transfer.val (C t) c f = 0) :
    G.ParameterExpansion t I C := by
  dsimp only [ParameterExpansion]
  refine ⟨fun f hf => ?_, fun b => ?_⟩
  · have hsum : HasSum (⇑(G.X.regroup G.T.transfer.val (C t) f)) (I f) := by
      rw [← hg.total f]
      exact hasSum_sum_of_ne_finset_zero fun c hc' => Finsupp.notMem_support_iff.mp hc'
    have he : Function.Injective (fun ψ : {ψ | G.P.t ψ = t} => G.P.c ψ.val) :=
      fun _ _ h => Subtype.ext (hc h)
    have hz : ∀ x ∉ Set.range (fun ψ : {ψ | G.P.t ψ = t} => G.P.c ψ.val),
        G.X.regroup G.T.transfer.val (C t) f x = 0 := by
      intro x hx
      refine hs x (fun ho => ?_) f hf
      obtain ⟨ψ, hψ, rfl⟩ := ho
      exact hx ⟨⟨ψ, hψ⟩, rfl⟩
    have h2 : (fun ψ : {ψ | G.P.t ψ = t} => G.P.form G.T.transfer.val C ψ.val f) =
        (G.X.regroup G.T.transfer.val (C t) f) ∘
          (fun ψ : {ψ | G.P.t ψ = t} => G.P.c ψ.val) := by
      funext ψ
      obtain ⟨ψ, hψ⟩ := ψ
      change G.X.component G.T.transfer.val (C (G.P.t ψ)) (G.P.c ψ) f = _
      rw [show G.P.t ψ = t from hψ]
      rfl
    rw [h2]
    exact (he.hasSum_iff hz).mpr hsum
  · obtain ⟨U, hU⟩ := hg.bound b
    refine ⟨U.preimage G.P.c (fun _ _ _ _ h => hc h), fun f hf ψ hψ hU' => ?_⟩
    have hn : G.P.c ψ ∉ (G.X.regroup G.T.transfer.val (C t) f).support := fun h =>
      hU' (Finset.mem_preimage.mpr (hU f hf h))
    change G.X.component G.T.transfer.val (C (G.P.t ψ)) (G.P.c ψ) f = 0
    rw [hψ]
    exact Finsupp.notMem_support_iff.mp hn

end HeckeSimple

/-- Arthur, Corollaries 3.4.2 and 3.4.3, and Mok, Corollaries 4.3.7 and 4.3.8, in the
conditional form of `HeckeExhaustionStatement`. -/
theorem heckeExhaustion : HeckeExhaustionStatement.{u,i} := by
  intro F _ _ K _ _ _ A N G hc
  refine ⟨fun hE hP => G.decomposition hc hE hP, fun hl hd hT hs hcmp hsupp R t ht O => ?_⟩
  have hgr := (hcmp hl hd hT hs G.X).2.1
  exact ⟨G.parameterExpansion_of_grouped hc O.I G.invariant
      (hgr O.I O.U (G.invariant t) O.classes G.T.transfer.val)
      (fun c hc' f hf => (hsupp t ht c hc' f hf).1),
    G.parameterExpansion_of_grouped hc O.L G.stable
      (hgr O.L O.W (G.stable t) O.stable.global G.T.transfer.val)
      (fun c hc' f hf => (hsupp t ht c hc' f hf).2)⟩

end Langlands.Stabilization.Global
