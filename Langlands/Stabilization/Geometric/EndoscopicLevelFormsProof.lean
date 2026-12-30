import Langlands.Stabilization.Geometric.EndoscopicLevelForms
import Langlands.Stabilization.Geometric.GeometricExpansionProof
import Langlands.Stabilization.Geometric.UnramifiedEllipticExpansionProof

/-!
# Proofs for the linear forms at an enlarged set of places

This module proves `EndoscopicLevelFormsStatement` (J. Arthur, *A stable trace formula I. General
expansions* (2002), §10, pp. 137–139) from the geometric expansions of Lemma 7.2
(`geometricExpansion`) and the regroupings (8.8), (8.9) (`endoscopicEllipticRegrouping`,
`stableEllipticRegrouping`).
-/

noncomputable section

set_option autoImplicit false

open Langlands.Global Function Set

universe u v w r

namespace Langlands.Stabilization.Geometric

private theorem exists_of_linearCombination_ne {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (φ : M →ₗ[ℂ] ℂ) (v : α → M) (c : α →₀ ℂ)
    (h : φ (Finsupp.linearCombination ℂ v c) ≠ 0) : ∃ a, c a ≠ 0 ∧ φ (v a) ≠ 0 := by
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum] at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Function.comp_apply, smul_eq_mul] at hne
  exact ⟨a, Finsupp.mem_support_iff.mp ha, right_ne_zero_of_mul hne⟩

private theorem finsum_mem_sub_of_finite {α M : Type*} [AddCommGroup M] {s : Set α}
    {f g : α → M} (hf : (s ∩ support f).Finite) (hg : (s ∩ support g).Finite) :
    ∑ᶠ i ∈ s, (f i - g i) = (∑ᶠ i ∈ s, f i) - ∑ᶠ i ∈ s, g i := by
  have h1 : (s ∩ support fun i => f i - g i).Finite :=
    (hf.union hg).subset (by
      rw [← inter_union_distrib_left]
      exact inter_subset_inter_right s (support_sub _ _))
  refine eq_sub_of_add_eq ?_
  rw [← finsum_mem_add_distrib' h1 hg]
  exact finsum_mem_congr rfl fun i _ => sub_add_cancel _ _

/-! ### Supports of the elliptic coefficients -/

section Supports

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} (C : CoefficientFamilies.{u,v,w,r} D)

private theorem transfer_mk (p : ζ.Part V) (d : D.delta p) (γ' : D.gamma p) :
    D.transfer ⟨p, d⟩ ⟨p, γ'⟩ = (D.A p).repr (D.B p d) γ' :=
  Finsupp.embDomain_apply_self _ _ _

private theorem inverse_mk (p : ζ.Part V) (γ' : D.gamma p) (d : D.delta p) :
    D.inverse ⟨p, γ'⟩ ⟨p, d⟩ = (D.B p).repr (D.A p γ') d :=
  Finsupp.embDomain_apply_self _ _ _

/-- The distribution of (7.3) in one part, whose coordinates are the endoscopic elliptic
coefficients. -/
private def endoVector (p : ζ.Part V) : D.U p :=
  (D.A p).repr.symm (C.endoscopicCoordinates .elliptic p)

open Classical in
private theorem endoVector_eq (p : ζ.Part V) :
    endoVector C p = C.properSum .elliptic p +
      if G.toMultipleGroup.IsQuasiSplit then
        (D.B p).repr.symm (C.residualCoordinates .elliptic p) else 0 := by
  rw [endoVector, CoefficientFamilies.endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
    LinearEquiv.symm_apply_apply]
  by_cases hq : G.toMultipleGroup.IsQuasiSplit <;> simp [hq]

private theorem bEll_mem (hC : C.EllipticInputs) (h : G.toMultipleGroup.IsQuasiSplit)
    (δ : D.ΔE) (hb : C.bEll h δ ≠ 0) : δ ∈ C.ΔEell := by
  classical
  obtain ⟨p, d⟩ := δ
  change (D.B p).repr (CoefficientFibre.residual (D.A p) (C.invariant .elliptic p)
    (C.properSum .elliptic p)) d ≠ 0 at hb
  rw [CoefficientFibre.residual, map_sub, Finsupp.sub_apply] at hb
  by_cases h1 : (D.B p).repr ((D.A p).repr.symm (C.invariant .elliptic p)) d = 0
  · rw [h1, zero_sub, neg_ne_zero, CoefficientFamilies.properSum, CoefficientFibre.proper] at hb
    obtain ⟨z, hz, hz'⟩ := exists_of_linearCombination_ne
      (Finsupp.lapply d ∘ₗ (D.B p).repr.toLinearMap)
      (fun z => C.weight z • C.pullback z) (C.lowerFibre .elliptic p) hb
    change (D.B p).repr (C.weight z • D.B p z.val.2) d ≠ 0 at hz'
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply] at hz'
    have hzd : z.val.2 = d := by
      by_contra hne
      rw [ite_eq_right hne, smul_zero] at hz'
      exact hz' rfl
    refine Or.inr ⟨z.val.1, (hC.2 z.val.1 hz).1, ?_⟩
    rw [← hzd]
    exact z.property
  · rw [Module.Basis.repr_symm_apply] at h1
    obtain ⟨e, he, he'⟩ := exists_of_linearCombination_ne
      (Finsupp.lapply d ∘ₗ (D.B p).repr.toLinearMap) (D.A p) (C.invariant .elliptic p) h1
    refine Or.inl ⟨⟨p, e⟩, (hC.1 ⟨p, e⟩ he).1, ?_⟩
    rw [inverse_mk]
    exact he'

private theorem aEndEll_mem (hC : C.EllipticInputs) (γ : D.Γ) (ha : C.aEndEll γ ≠ 0) :
    γ ∈ C.ΓEell := by
  obtain ⟨p, e⟩ := γ
  have ha' : (D.A p).repr (endoVector C p) e ≠ 0 := by
    rw [endoVector, LinearEquiv.apply_symm_apply]
    exact ha
  rw [endoVector_eq, map_add, Finsupp.add_apply] at ha'
  by_cases h1 : (D.A p).repr (C.properSum .elliptic p) e = 0
  · rw [h1, zero_add] at ha'
    split_ifs at ha' with hq
    · rw [Module.Basis.repr_symm_apply] at ha'
      obtain ⟨d, hd, hd'⟩ := exists_of_linearCombination_ne
        (Finsupp.lapply e ∘ₗ (D.A p).repr.toLinearMap) (D.B p)
        (C.residualCoordinates .elliptic p) ha'
      exact ⟨⟨p, d⟩, bEll_mem C hC hq ⟨p, d⟩ hd, by rw [transfer_mk]; exact hd'⟩
    · simp at ha'
  · rw [CoefficientFamilies.properSum, CoefficientFibre.proper] at h1
    obtain ⟨z, hz, hz'⟩ := exists_of_linearCombination_ne
      (Finsupp.lapply e ∘ₗ (D.A p).repr.toLinearMap)
      (fun z => C.weight z • C.pullback z) (C.lowerFibre .elliptic p) h1
    change (D.A p).repr (C.weight z • D.B p z.val.2) e ≠ 0 at hz'
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hz'
    exact ⟨⟨p, z.val.2⟩, Or.inr ⟨z.val.1, (hC.2 z.val.1 hz).1, z.property⟩,
      by rw [transfer_mk]; exact right_ne_zero_of_mul hz'⟩

end Supports

/-- A sum `Σ_{b ∈ s} c(φ(a,b)) r(b)` against `t(a)`-values has finite support in `a` when
`c · t'` has finite support on the products, `t'(φ(a,b)) = t(a) r(b)` and `φ` is injective. -/
private theorem support_regrouped_finite {α β γ : Type*} (φ : α → β → γ)
    (hφ : Injective fun x : α × β => φ x.1 x.2) (s : Set β) (c : γ → ℂ) (r : β → ℂ)
    (t : γ → ℂ) (fv : α → ℂ) (hw : ∀ a b, t (φ a b) = fv a * r b)
    (hfin : (support fun x => c x * t x).Finite) :
    (support fun a => (∑ᶠ b ∈ s, c (φ a b) * r b) * fv a).Finite := by
  have hpre : ((fun x : α × β => φ x.1 x.2) ⁻¹' support fun x => c x * t x).Finite :=
    hfin.preimage hφ.injOn
  refine (hpre.image Prod.fst).subset ?_
  intro a ha
  rw [mem_support] at ha
  obtain ⟨b, -, hb⟩ := exists_ne_zero_of_finsum_mem_ne_zero (left_ne_zero_of_mul ha)
  refine ⟨(a, b), ?_, rfl⟩
  show c (φ a b) * t (φ a b) ≠ 0
  rw [hw]
  exact mul_ne_zero (left_ne_zero_of_mul hb)
    (mul_ne_zero (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hb))

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) (u : Y.P.tests)

private theorem endoscopicGap_eq_invariantGap (h : A.G.toMultipleGroup.IsQuasiSplit)
    (f : A.T.space) : Y.endoscopicGap u f = Y.invariantGap u f := by
  simp only [endoscopicGap, invariantGap, CoefficientFamilies.endoscopicForm, h, ↓reduceIte]

private theorem invariantGap_expansion (hsV : A.C.FormSupport .orbital)
    (hsS : Y.C.FormSupport .elliptic) (hi : Y.C.EllipticInputs) (E : Set A.D.Γ)
    (L : Set A.D.ΔE) (hc : A.C.Covers .orbital E L) (hE : Y.I.ellipticPreimage Y.C ⊆ E)
    (f : A.T.space) (hcov : Y.ProductCoverage u f) :
    Y.invariantGap u f =
      ∑ᶠ γ ∈ E, (A.C.a γ - Y.I.aEllS Y.C u γ) * A.D.invariant γ f := by
  have HV := (geometricExpansion A.C).1 .orbital hsV
  have HS := (geometricExpansion Y.C).1 .elliptic hsS
  have hV := HV.2.2.2.2.2 E L hc
  have hcS := ((geometricExpansion Y.C).2 hi).1
  have hSc := HS.2.2.2.2.2 _ _ hcS
  have hfinS := HS.2.2.2.1 (Y.P.tensor f u)
  have hfinV := HV.2.2.2.1 f
  have hw : ∀ e k, Y.D.invariant (Y.I.product e k) (Y.P.tensor f u) =
      A.D.invariant e f * Y.P.unramifiedOrbital u k := by
    intro e k
    have := Y.P.pair_apply e k f u
    rw [Y.I.pair_eq, Finsupp.sum_single_index (by simp), one_mul] at this
    exact this
  have horbprod : ∀ c k, Y.D.orbital (Y.P.productClass c k) = Y.I.product (A.D.orbital c) k := by
    intro c k
    have h1 := Y.P.pair_orbital c k
    rw [Y.I.pair_eq] at h1
    exact ((Finsupp.single_left_inj one_ne_zero).mp h1).symm
  have hcovS : ∀ e' ∈ Y.C.ΓEell, (∀ e k, Y.I.product e k ≠ e') →
      Y.D.invariant e' (Y.P.tensor f u) = 0 := by
    intro e' he' hne
    by_cases hr : e' ∈ Set.range Y.D.orbital
    · obtain ⟨c', rfl⟩ := hr
      by_cases hd : Disjoint (Y.T.support (Y.P.tensor f u)) c'.val
      · exact Y.D.orbitalSupport c' _ hd
      · obtain ⟨c, k, rfl⟩ := hcov.1 c' he' hd
        exact absurd (horbprod c k).symm (hne _ _)
    · exact hcov.2.1 e' he' hr hne
  have hcE : ∀ x, Y.C.aEll x ≠ 0 → x ∈ Y.C.ΓEell := fun x hx => hcS.1 x hx
  have hreg := finsum_regroup_products Y.I.product Y.I.product_injective Y.C.ΓEell Y.C.aEll
    (fun e => Y.D.invariant e (Y.P.tensor f u)) (fun e => A.D.invariant e f)
    (fun k => Y.P.unramifiedOrbital u k) hcE hcovS hw (hfinS.1.subset fun x hx => hx.2)
  have hinner : ∀ e, (∑ᶠ b ∈ {b | ∃ a', Y.I.product a' b ∈ Y.C.ΓEell},
      Y.C.aEll (Y.I.product e b) * Y.P.unramifiedOrbital u b) = Y.I.aEllS Y.C u e := by
    intro e
    have h1 : support (fun b => Y.C.aEll (Y.I.product e b) * Y.P.unramifiedOrbital u b) ⊆
        {b | ∃ a', Y.I.product a' b ∈ Y.C.ΓEell} :=
      fun b hb => ⟨e, hcE _ (left_ne_zero_of_mul hb)⟩
    have h2 : support (fun b => Y.C.aEll (Y.I.product e b) * Y.P.unramifiedOrbital u b) ⊆
        Y.P.ellipticClasses := by
      intro b hb
      refine ⟨e, Y.I.product e b, ?_, (hi.1 _ (left_ne_zero_of_mul hb)).1⟩
      rw [Y.I.pair_eq, Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
    rw [finsum_mem_eq_finsum_of_support_subset _ h1]
    exact (finsum_mem_eq_finsum_of_support_subset _ h2).symm
  have hsupp : support (fun e => Y.I.aEllS Y.C u e * A.D.invariant e f) ⊆
      Y.I.ellipticPreimage Y.C := fun e he =>
    exists_mem_of_finsum_ne_zero Y.I.product Y.C.ΓEell Y.C.aEll (Y.P.unramifiedOrbital u) hcE
      Y.P.ellipticClasses e (left_ne_zero_of_mul he)
  have hS : Y.C.invariantForm .elliptic (Y.P.tensor f u) =
      ∑ᶠ e ∈ E, Y.I.aEllS Y.C u e * A.D.invariant e f := by
    rw [hSc.1]
    refine hreg.trans ((finsum_mem_congr rfl fun e _ => ?_).trans
      (finsum_mem_superset (fun e => Y.I.aEllS Y.C u e * A.D.invariant e f) hsupp hE))
    rw [hinner e]
  have h2 := support_regrouped_finite Y.I.product Y.I.product_injective
    Y.P.ellipticClasses Y.C.aEll (Y.P.unramifiedOrbital u)
    (fun x => Y.D.invariant x (Y.P.tensor f u)) (fun e => A.D.invariant e f) hw hfinS.1
  have h2' : (support fun e => Y.I.aEllS Y.C u e * A.D.invariant e f).Finite := h2
  rw [invariantGap, hV.1, hS, ← finsum_mem_sub_of_finite
    (hfinV.1.subset inter_subset_right) (h2'.subset inter_subset_right)]
  refine finsum_congr fun γ => finsum_congr fun _ => ?_
  simp only [CoefficientFamilies.invariantTerm, CoefficientFamilies.a, sub_mul]

private theorem gap_expansions (hsV : A.C.FormSupport .orbital)
    (hsS : Y.C.FormSupport .elliptic) (hi : Y.C.EllipticInputs) (E : Set A.D.Γ)
    (L : Set A.D.ΔE) (hc : A.C.Covers .orbital E L) (hE : Y.I.ellipticPreimage Y.C ⊆ E)
    (hL : Y.I.stablePreimage Y.C ⊆ L) (f : A.T.space) (hcov : Y.ProductCoverage u f) :
    Y.endoscopicGap u f =
        ∑ᶠ γ ∈ E, (A.C.aEnd γ - Y.I.aEndEllS Y.C u γ) * A.D.invariant γ f ∧
      ∀ h : A.G.toMultipleGroup.IsQuasiSplit, Y.stableGap u h f =
        ∑ᶠ δ ∈ L, (A.C.b h δ - Y.I.bEllS Y.C h u δ) * A.D.endoscopic δ f := by
  have HV := (geometricExpansion A.C).1 .orbital hsV
  have HS := (geometricExpansion Y.C).1 .elliptic hsS
  have hV := HV.2.2.2.2.2 E L hc
  have hSc := HS.2.2.2.2.2 _ _ ((geometricExpansion Y.C).2 hi).1
  have hfinS := HS.2.2.2.1 (Y.P.tensor f u)
  have hfinV := HV.2.2.2.1 f
  constructor
  · have hreg := (endoscopicEllipticRegrouping Y.I Y.C (aEndEll_mem Y.C hi)).2 u f hcov.1
      hcov.2.1 (hfinS.2.1.subset fun e' he' => he'.2) E hE
    have hS : Y.C.endoscopicForm .elliptic (Y.P.tensor f u) =
        ∑ᶠ γ ∈ E, Y.I.aEndEllS Y.C u γ * A.D.invariant γ f := by
      rw [hSc.2.1]
      exact hreg
    have hw : ∀ e k, Y.D.invariant (Y.I.product e k) (Y.P.tensor f u) =
        A.D.invariant e f * Y.P.unramifiedOrbital u k := by
      intro e k
      have := Y.P.pair_apply e k f u
      rw [Y.I.pair_eq, Finsupp.sum_single_index (by simp), one_mul] at this
      exact this
    have h2 := support_regrouped_finite Y.I.product Y.I.product_injective
      (Y.I.endoscopicEllipticClasses Y.C) Y.C.aEndEll (Y.P.unramifiedOrbital u)
      (fun x => Y.D.invariant x (Y.P.tensor f u)) (fun e => A.D.invariant e f) hw hfinS.2.1
    have h2' : (support fun e => Y.I.aEndEllS Y.C u e * A.D.invariant e f).Finite := h2
    rw [endoscopicGap, hV.2.1, hS, ← finsum_mem_sub_of_finite
      (hfinV.2.1.subset inter_subset_right) (h2'.subset inter_subset_right)]
    refine finsum_congr fun γ => finsum_congr fun _ => ?_
    simp only [CoefficientFamilies.endoscopicTerm, CoefficientFamilies.aEnd, sub_mul]
  · intro h
    have hreg := (stableEllipticRegrouping Y.I Y.C h (bEll_mem Y.C hi h)).2 u f hcov.2.2
      (hfinS.2.2.subset fun e' he' => he'.2) L hL
    have hS : Y.C.residualForm .elliptic h (Y.P.tensor f u) =
        ∑ᶠ δ ∈ L, Y.I.bEllS Y.C h u δ * A.D.endoscopic δ f := by
      rw [hSc.2.2.1]
      exact hreg
    have h2 := support_regrouped_finite Y.I.productE Y.I.productE_injective
      (Y.I.endoscopicStableClasses Y.C) (Y.C.bEll h) (Y.I.stableUnramifiedOrbital u)
      (fun x => Y.D.endoscopic x (Y.P.tensor f u)) (fun d => A.D.endoscopic d f)
      (fun d l => Y.I.productE_apply d l f u) hfinS.2.2
    have h2' : (support fun d => Y.I.bEllS Y.C h u d * A.D.endoscopic d f).Finite := h2
    rw [stableGap, hV.2.2.1, hS, ← finsum_mem_sub_of_finite
      (hfinV.2.2.subset inter_subset_right) (h2'.subset inter_subset_right)]
    refine finsum_congr fun δ => finsum_congr fun _ => ?_
    simp only [CoefficientFamilies.residualTerm, CoefficientFamilies.b, sub_mul]

open Classical in
private theorem gap_auxiliary (hsV : A.C.FormSupport .orbital)
    (hsS : Y.C.FormSupport .elliptic) (hm : A.C.proper.Matches) (hmS : Y.C.proper.Matches)
    (f : A.T.space) (g : ∀ e, (A.C.proper.aux e).tests.space)
    (gS : ∀ e, (Y.C.proper.aux e).tests.space)
    (σ : A.C.proper.reps.Index → Y.C.proper.reps.Index) (c : A.C.proper.Pair → ℂ)
    (hg : ∀ e, (A.C.proper.aux e).Match f (g e))
    (hgS : ∀ e, (Y.C.proper.aux e).Match (Y.P.tensor f u) (gS e))
    (hp : Y.AuxiliaryPairing g gS σ c) :
    Y.endoscopicGap u f -
        (if h : A.G.toMultipleGroup.IsQuasiSplit then Y.stableGap u h f else 0) =
      ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) *
        (A.C.lowerForm .orbital e (g e) - A.C.auxiliaryForm c e (g e)) := by
  have := A.C.proper.reps.finite
  obtain ⟨hσ, hw, hpair, hram⟩ := hp
  have hV := ((geometricExpansion A.C).1 .orbital hsV).2.2.2.2.1 hm f g hg
  have hS := ((geometricExpansion Y.C).1 .elliptic hsS).2.2.2.2.1 hmS _ gS hgS
  have hsum : (∑ᶠ e', ((Y.C.proper.aux e').weight : ℂ) * Y.C.lowerForm .elliptic e' (gS e')) =
      ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) * A.C.auxiliaryForm c e (g e) := by
    rw [← finsum_mem_eq_finsum_of_support_subset _ (s := range σ) ?_]
    · rw [finsum_mem_range hσ]
      refine finsum_congr fun e => ?_
      rw [hw, hpair]
    · intro e' he'
      by_contra hn
      exact he' (by simp only [hram e' hn, mul_zero])
  have hdiff : (∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) *
      (A.C.lowerForm .orbital e (g e) - A.C.auxiliaryForm c e (g e))) =
      (∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) * A.C.lowerForm .orbital e (g e)) -
        ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) * A.C.auxiliaryForm c e (g e) := by
    rw [← finsum_sub_distrib (toFinite _) (toFinite _)]
    exact finsum_congr fun e => mul_sub _ _ _
  rw [hdiff, endoscopicGap, hV, hS, hsum]
  by_cases hq : A.G.toMultipleGroup.IsQuasiSplit
  · simp only [hq, ↓reduceDIte, stableGap]
    ring
  · simp only [hq, ↓reduceDIte]
    ring

/-- In (8.9) for the auxiliary group, the stable elliptic form of the proper term `e'` on `S` at a test whose
stable values are those of `g0 ⊗ u'^V_S` regroups into `Σ_{δ'} b^{G̃'}_ell(δ', S) g0(δ')`. -/
private theorem lowerForm_eq_auxiliary {e : A.C.proper.reps.Index}
    {e' : Y.C.proper.reps.Index} (Q : Y.AuxiliaryEnlargement e e')
    (gS' : (Y.C.proper.aux e').tests.space) (g0 : (A.C.proper.aux e).tests.space)
    (hfin : (support (Y.C.lowerTerm .elliptic e' gS')).Finite)
    (hv : ∀ x : ↥Q.D.Δ, Q.D.endoscopic x.val (Q.P.tensor g0 Q.unit) =
      (Y.C.proper.aux e').basis.endoscopic (Q.transport x).val gS')
    (hprod : ∀ x ∈ Q.D.Δ,
      (∃ d ∈ (A.C.proper.aux e).basis.Δ, ∃ l ∈ Q.I.stableClasses, Q.I.productE d l = x) ∨
      Q.D.endoscopic x (Q.P.tensor g0 Q.unit) = 0) :
    Y.C.lowerForm .elliptic e' gS' =
      ∑ᶠ d : ↥(A.C.proper.aux e).basis.Δ,
        Q.coefficient d * (A.C.proper.aux e).basis.endoscopic d.val g0 := by
  set c : Q.D.ΔE → ℂ := Q.lowerCoeff with hcdef
  set W : Q.D.ΔE → ℂ := fun x => Q.D.endoscopic x (Q.P.tensor g0 Q.unit) with hWdef
  set xV : (A.C.proper.aux e).basis.ΔE → ℂ :=
    fun a => (A.C.proper.aux e).basis.endoscopic a g0 with hxVdef
  set y : Q.I.Stable → ℂ := fun l => Q.I.stableUnramifiedOrbital Q.unit l with hydef
  have hterm : ∀ x : ↥Q.D.Δ,
      Y.C.lowerTerm .elliptic e' gS' (Q.transport x) = c x.val * W x.val := by
    intro x
    have hc : c x.val = Y.C.lower .elliptic ⟨e', Q.transport x⟩ := by
      simp only [hcdef, AuxiliaryEnlargement.lowerCoeff, x.property, ↓reduceDIte]
    rw [hc, show W x.val = (Y.C.proper.aux e').basis.endoscopic (Q.transport x).val gS' from hv x]
    rfl
  have hc : ∀ x, c x ≠ 0 → x ∈ Q.D.Δ := by
    intro x hx
    by_contra hn
    exact hx (by simp only [hcdef, AuxiliaryEnlargement.lowerCoeff, hn, ↓reduceDIte])
  have hcov : ∀ x ∈ Q.D.Δ, (∀ a b, Q.I.productE a b ≠ x) → W x = 0 := by
    intro x hx hn
    rcases hprod x hx with ⟨d, -, l, -, rfl⟩ | h0
    · exact absurd rfl (hn d l)
    · exact h0
  have hw : ∀ a b, W (Q.I.productE a b) = xV a * y b := fun a b =>
    Q.I.productE_apply a b g0 Q.unit
  have hfin' : {x | x ∈ Q.D.Δ ∧ c x * W x ≠ 0}.Finite := by
    refine (hfin.image fun d' => (Q.transport.symm d').val).subset ?_
    rintro x ⟨hx, hne⟩
    refine ⟨Q.transport ⟨x, hx⟩, ?_, by simp⟩
    rw [mem_support, hterm]
    exact hne
  -- the products with nonzero contributions come from stable elements and stable classes
  have hK : ∀ a b, c (Q.I.productE a b) * y b * xV a ≠ 0 →
      a ∈ (A.C.proper.aux e).basis.Δ ∧ b ∈ Q.I.stableClasses ∧
        Q.I.productE a b ∈ Q.D.Δ := by
    intro a b hne
    have hΔ := hc _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hW : W (Q.I.productE a b) ≠ 0 := by
      rw [hw a b]
      intro h0
      apply hne
      rw [mul_assoc, mul_comm (y b), h0, mul_zero]
    rcases hprod _ hΔ with ⟨d, hd, l, hl, heq⟩ | h0
    · have := Q.I.productE_injective (a₁ := (d, l)) (a₂ := (a, b)) heq
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨hd, hl, hΔ⟩
    · exact (hW h0).elim
  set Tm : (A.C.proper.aux e).basis.ΔE → ℂ :=
    fun a => (∑ᶠ b, c (Q.I.productE a b) * y b) * xV a with hTm
  have hin : ∀ (B : Set Q.I.Stable), (∀ a b, c (Q.I.productE a b) * y b * xV a ≠ 0 → b ∈ B) →
      ∀ a, (∑ᶠ b ∈ B, c (Q.I.productE a b) * y b) * xV a = Tm a := by
    intro B hB a
    by_cases hx : xV a = 0
    · simp only [hTm, hx, mul_zero]
    · have hsub : support (fun b => c (Q.I.productE a b) * y b) ⊆ B := fun b hb =>
        hB a b (mul_ne_zero hb hx)
      rw [hTm, finsum_mem_eq_finsum_of_support_subset _ hsub]
  have hT : ∀ a, Tm a ≠ 0 → ∃ b, c (Q.I.productE a b) * y b * xV a ≠ 0 := by
    intro a ha
    have hx := right_ne_zero_of_mul ha
    by_contra hn
    simp only [not_exists, ne_eq, not_not] at hn
    apply left_ne_zero_of_mul ha
    refine finsum_eq_zero_of_forall_eq_zero fun b => ?_
    have := hn b
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hx
  have hT1 : support Tm ⊆ {a | ∃ b, Q.I.productE a b ∈ Q.D.Δ} := fun a ha => by
    obtain ⟨b, hb⟩ := hT a ha
    exact ⟨b, (hK a b hb).2.2⟩
  have hT2 : support Tm ⊆ (A.C.proper.aux e).basis.Δ := fun a ha => by
    obtain ⟨b, hb⟩ := hT a ha
    exact (hK a b hb).1
  calc Y.C.lowerForm .elliptic e' gS'
      = ∑ᶠ x : ↥Q.D.Δ, Y.C.lowerTerm .elliptic e' gS' (Q.transport x) :=
        (finsum_comp_equiv Q.transport).symm
    _ = ∑ᶠ x : ↥Q.D.Δ, c x.val * W x.val := finsum_congr hterm
    _ = ∑ᶠ x ∈ Q.D.Δ, c x * W x := finsum_set_coe_eq_finsum_mem (f := fun x => c x * W x) _
    _ = ∑ᶠ a ∈ {a | ∃ b, Q.I.productE a b ∈ Q.D.Δ},
          (∑ᶠ b ∈ {b | ∃ a', Q.I.productE a' b ∈ Q.D.Δ}, c (Q.I.productE a b) * y b) * xV a :=
        finsum_regroup_products Q.I.productE Q.I.productE_injective Q.D.Δ c W xV y hc hcov hw
          hfin'
    _ = ∑ᶠ a ∈ {a | ∃ b, Q.I.productE a b ∈ Q.D.Δ}, Tm a :=
        finsum_mem_congr rfl fun a _ =>
          hin {b | ∃ a', Q.I.productE a' b ∈ Q.D.Δ} (fun a b hb => ⟨a, (hK a b hb).2.2⟩) a
    _ = ∑ᶠ a ∈ (A.C.proper.aux e).basis.Δ, Tm a := by
        rw [finsum_mem_eq_finsum_of_support_subset _ hT1,
          finsum_mem_eq_finsum_of_support_subset _ hT2]
    _ = ∑ᶠ a ∈ (A.C.proper.aux e).basis.Δ,
          (∑ᶠ b ∈ Q.I.stableClasses, c (Q.I.productE a b) * y b) * xV a :=
        finsum_mem_congr rfl fun a _ => (hin Q.I.stableClasses (fun a b hb => (hK a b hb).2.1) a).symm
    _ = ∑ᶠ d : ↥(A.C.proper.aux e).basis.Δ,
          Q.coefficient d * (A.C.proper.aux e).basis.endoscopic d.val g0 :=
        (finsum_set_coe_eq_finsum_mem
          (f := fun a => (∑ᶠ b ∈ Q.I.stableClasses, c (Q.I.productE a b) * y b) * xV a) _).symm

open Classical in
private theorem auxiliaryPairing_of (hsS : Y.C.FormSupport .elliptic)
    (hmS : Y.C.proper.Matches) (f : A.T.space) (g : ∀ e, (A.C.proper.aux e).tests.space)
    (gS : ∀ e, (Y.C.proper.aux e).tests.space)
    (σ : A.C.proper.reps.Index → Y.C.proper.reps.Index)
    (Q : ∀ e, Y.AuxiliaryEnlargement e (σ e))
    (hgS : ∀ e, (Y.C.proper.aux e).Match (Y.P.tensor f u) (gS e))
    (hσ : Injective σ) (hw : ∀ e, (Y.C.proper.aux (σ e)).weight = (A.C.proper.aux e).weight)
    (htr : ∀ e (x : ↥(Q e).D.Δ), (Q e).D.endoscopic x.val ((Q e).P.tensor (g e) (Q e).unit) =
      ((Y.C.proper.aux (σ e)).image ((Q e).transport x)).elim 0
        fun d => Y.D.endoscopic d (Y.P.tensor f u))
    (hprod : ∀ e, ∀ x ∈ (Q e).D.Δ,
      (∃ d ∈ (A.C.proper.aux e).basis.Δ, ∃ l ∈ (Q e).I.stableClasses,
        (Q e).I.productE d l = x) ∨
      (Q e).D.endoscopic x ((Q e).P.tensor (g e) (Q e).unit) = 0)
    (hram : ∀ e', e' ∉ Set.range σ → ∀ x : ↥(Y.C.proper.aux e').basis.Δ,
      ((Y.C.proper.aux e').image x).elim 0 (fun d => Y.D.endoscopic d (Y.P.tensor f u)) = 0) :
    Y.AuxiliaryPairing g gS σ fun x => (Q x.1).coefficient x.2 := by
  have hval : ∀ e' (x : ↥(Y.C.proper.aux e').basis.Δ),
      (Y.C.proper.aux e').basis.endoscopic x.val (gS e') =
        ((Y.C.proper.aux e').image x).elim 0 fun d => Y.D.endoscopic d (Y.P.tensor f u) := by
    intro e' x
    rw [(hmS e').2 _ _ (hgS e') x]
    cases (Y.C.proper.aux e').image x <;> rfl
  have hfin : ∀ e' g', (support (Y.C.lowerTerm .elliptic e' g')).Finite := fun e' g' =>
    ((properExpansion Y.C .elliptic hsS.2.1 hsS.2.2).2.2.1 e').1 g'
  refine ⟨hσ, hw, fun e => ?_, fun e' he' => ?_⟩
  · exact lowerForm_eq_auxiliary Y (Q e) (gS (σ e)) (g e) (hfin _ _)
      (fun x => by rw [htr e x, hval]) (hprod e)
  · refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    rw [CoefficientFamilies.lowerTerm, hval, hram e' he' x, mul_zero]

end CoefficientCase.Enlargement

theorem levelForms : LevelFormsStatement.{u,v,w,r} := by
  intro F _ _ _ A S Y u
  exact ⟨fun h f => Y.endoscopicGap_eq_invariantGap u h f, fun hsV hsS =>
    ⟨fun hi E L hc hE hL f hcov =>
      ⟨Y.invariantGap_expansion u hsV hsS hi E L hc hE f hcov,
        Y.gap_expansions u hsV hsS hi E L hc hE hL f hcov⟩,
      fun hm hmS f g gS σ c hg hgS hp =>
        Y.gap_auxiliary u hsV hsS hm hmS f g gS σ c hg hgS hp⟩⟩

theorem auxiliaryPairing : AuxiliaryPairingStatement.{u,v,w,r} := by
  intro F _ _ _ A S Y u hsS hmS f g gS σ Q hgS hσ hw htr hprod hram
  exact Y.auxiliaryPairing_of u hsS hmS f g gS σ Q hgS hσ hw htr hprod hram

theorem endoscopicLevelForms : EndoscopicLevelFormsStatement.{u,v,w,r} :=
  ⟨levelForms, auxiliaryPairing⟩

end Langlands.Stabilization.Geometric
