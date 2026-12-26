import Langlands.Stabilization.Geometric.LeviEllipticTerms

/-!
# The last step of the calculation of (10.13) for one Levi subgroup

This module proves `LeviEndoscopicRegroupingStatement` (J. Arthur, *A stable trace formula I.
General expansions* (2002), pp. 140–141). The endoscopic elliptic coefficient of an element of the
basis on `S` is expanded by its definition (7.3) in the part containing it, the transfer
coefficients of products are factored, and the resulting sums are regrouped part by part.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Global Function Set

universe u v w r

namespace Langlands.Stabilization.Geometric

/-! ### Finite sums -/

private theorem finsum_finsupp_mul {α : Type*} (c : α →₀ ℂ) (φ : α → ℂ) :
    ∑ᶠ a, c a * φ a = c.sum fun a b => b * φ a := by
  rw [finsum_eq_sum_of_support_subset _ (s := c.support)
    (fun a ha => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul ha))]
  rfl

private theorem finsum_finsupp_lc {α : Type*} (c : α →₀ ℂ) (φ : α → ℂ) :
    ∑ᶠ a, c a * φ a = Finsupp.linearCombination ℂ φ c := by
  rw [finsum_finsupp_mul, Finsupp.linearCombination_apply]
  simp only [smul_eq_mul]

private theorem finsum_eq_finsum_comp {X Y : Type*} (f : X → ℂ) (j : Y → X) (hj : Injective j)
    (hf : support f ⊆ range j) : ∑ᶠ x, f x = ∑ᶠ y, f (j y) := by
  rw [← finsum_mem_range (f := f) hj, finsum_mem_def]
  refine finsum_congr fun x => ?_
  by_cases hx : x ∈ range j
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_contra h
    exact hx (hf h)

/-- A finite sum over `X` whose support lies in the image of an injection of a sigma type,
regrouped over the indices of the sigma type. -/
private theorem finsum_eq_sum_parts {X ι : Type*} {Y : ι → Type*} [DecidableEq ι] (f : X → ℂ)
    (j : (Σ i, Y i) → X) (hj : Injective j) (hf : support f ⊆ range j)
    (hfin : (support f).Finite) (Q : Finset ι) (hQ : ∀ w, f (j w) ≠ 0 → w.1 ∈ Q) :
    ∑ᶠ x, f x = ∑ i ∈ Q, ∑ᶠ y, f (j ⟨i, y⟩) := by
  rw [finsum_eq_finsum_comp f j hj hf]
  have hfin' : (support fun w => f (j w)).Finite := hfin.preimage hj.injOn
  have h2 : ∀ w : Σ i, Y i, f (j w) =
      ∑ i ∈ Q, (range (Sigma.mk i)).indicator (fun w => f (j w)) w := by
    intro w
    by_cases hw : f (j w) = 0
    · rw [hw]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases hm : w ∈ range (Sigma.mk i)
      · rw [Set.indicator_of_mem hm, hw]
      · rw [Set.indicator_of_notMem hm]
    · rw [Finset.sum_eq_single w.1,
        Set.indicator_of_mem (show w ∈ range (Sigma.mk w.1) from ⟨w.2, rfl⟩)]
      · intro i _ hi
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨y, hy⟩
        exact hi (congrArg Sigma.fst hy)
      · intro hq
        exact absurd (hQ w hw) hq
  have h3 : ∀ i ∈ Q, HasFiniteSupport fun w =>
      (range (Sigma.mk i)).indicator (fun w => f (j w)) w := by
    intro i _
    refine hfin'.subset fun w hw => ?_
    change (range (Sigma.mk i)).indicator (fun w => f (j w)) w ≠ 0 at hw
    by_cases hm : w ∈ range (Sigma.mk i)
    · rwa [Set.indicator_of_mem hm] at hw
    · rw [Set.indicator_of_notMem hm] at hw
      exact absurd rfl hw
  rw [finsum_congr h2, finsum_sum_comm Q _ h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_mem_def, finsum_mem_range sigma_mk_injective]

private theorem exists_of_linearCombination_ne {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (φ : M →ₗ[ℂ] ℂ) (v : α → M) (c : α →₀ ℂ)
    (h : φ (Finsupp.linearCombination ℂ v c) ≠ 0) : ∃ a, c a ≠ 0 ∧ φ (v a) ≠ 0 := by
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum] at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Function.comp_apply, smul_eq_mul] at hne
  exact ⟨a, Finsupp.mem_support_iff.mp ha, right_ne_zero_of_mul hne⟩

/-! ### Coordinates in the full invariant basis -/

namespace DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
    (D : DistributionBasis ζ V T)

/-- Evaluation of the distributions in one part at a test. -/
private def evalAt (p : ζ.Part V) (g : T.space) : D.U p →ₗ[ℂ] ℂ :=
  LinearMap.applyₗ g ∘ₗ (D.U p).subtype

private theorem endoscopic_eq (d : D.ΔE) (g : T.space) :
    D.endoscopic d g = ∑ᶠ e, D.transfer d e * D.invariant e g := by
  rw [finsum_finsupp_lc, DistributionBasis.transfer, Finsupp.linearCombination_embDomain]
  have h := Finsupp.apply_linearCombination ℂ (evalAt D d.1 g) (D.A d.1)
    ((D.A d.1).repr (D.B d.1 d.2))
  rw [(D.A d.1).linearCombination_repr] at h
  exact h

private theorem transfer_mk (p : ζ.Part V) (d : D.delta p) (γ' : D.gamma p) :
    D.transfer ⟨p, d⟩ ⟨p, γ'⟩ = (D.A p).repr (D.B p d) γ' :=
  Finsupp.embDomain_apply_self _ _ _

private theorem inverse_mk (p : ζ.Part V) (γ' : D.gamma p) (d : D.delta p) :
    D.inverse ⟨p, γ'⟩ ⟨p, d⟩ = (D.B p).repr (D.A p γ') d :=
  Finsupp.embDomain_apply_self _ _ _

/-- The coordinates of a distribution of one part in the full invariant basis. -/
private def coordAt (p : ζ.Part V) : D.U p →ₗ[ℂ] (D.Γ →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (Sigma.mk p) ∘ₗ (D.A p).repr.toLinearMap

private theorem coordAt_B (p : ζ.Part V) (d : D.delta p) :
    coordAt D p (D.B p d) = D.transfer ⟨p, d⟩ := by
  rw [DistributionBasis.transfer, Finsupp.embDomain_eq_mapDomain]
  rfl

private theorem coordAt_self (p : ζ.Part V) (x : D.U p) (γ' : D.gamma p) :
    coordAt D p x ⟨p, γ'⟩ = (D.A p).repr x γ' :=
  Finsupp.mapDomain_apply_of_injective sigma_mk_injective _ _

private theorem coordAt_ne (p : ζ.Part V) (x : D.U p) (γ : D.Γ) (h : γ.1 ≠ p) :
    coordAt D p x γ = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, rfl⟩; exact h rfl)

end DistributionBasis

open DistributionBasis

/-! ### The regrouping -/

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (J : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)

private theorem pair_finite (c : DS.Γ →₀ ℂ) (φ : DV.Γ × Z.unramifiedClasses V S → ℂ) :
    (support fun y : DV.Γ × Z.unramifiedClasses V S => c (J.product y.1 y.2) * φ y).Finite :=
  ((c.support.finite_toSet).preimage J.product_injective.injOn).subset
    fun _ hy => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hy)

/-- The linear form `c ↦ Σ_{γ,k} c(γk) r^G_M(k) g(γ)` on coefficient vectors for the basis on
`S`. -/
private def pairForm (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space) :
    (DS.Γ →₀ ℂ) →ₗ[ℂ] ℂ where
  toFun c := ∑ᶠ y : DV.Γ × Z.unramifiedClasses V S,
    c (J.product y.1 y.2) * (rM y.2 * DV.invariant y.1 g)
  map_add' c₁ c₂ := by
    simp only [Finsupp.add_apply, add_mul]
    exact finsum_add_distrib (J.pair_finite c₁ _) (J.pair_finite c₂ _)
  map_smul' a c := by
    simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact (mul_finsum _ _).symm

private theorem pairForm_apply (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (c : DS.Γ →₀ ℂ) :
    pairForm J rM g c = ∑ᶠ y : DV.Γ × Z.unramifiedClasses V S,
      c (J.product y.1 y.2) * (rM y.2 * DV.invariant y.1 g) := rfl

private theorem leviTransferred_eq (rM : Z.unramifiedClasses V S → ℂ) (l : J.Stable) :
    J.leviTransferred rM l = ∑ᶠ k, J.transferRow l k * rM k := by
  rw [finsum_finsupp_mul]
  rfl

private theorem pairForm_transfer_product (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hPT1 : ∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k) (d : DV.ΔE) (l : J.Stable) :
    pairForm J rM g (DS.transfer (J.productE d l)) =
      J.leviTransferred rM l * DV.endoscopic d g := by
  rw [pairForm_apply, finsum_curry _ (J.pair_finite _ _)]
  calc ∑ᶠ e, ∑ᶠ k, DS.transfer (J.productE d l) (J.product (e, k).1 (e, k).2) *
        (rM (e, k).2 * DV.invariant (e, k).1 g)
      = ∑ᶠ e, (DV.transfer d e * DV.invariant e g) * ∑ᶠ k, J.transferRow l k * rM k := by
        refine finsum_congr fun e => ?_
        rw [mul_finsum]
        refine finsum_congr fun k => ?_
        rw [hPT1]
        ring
    _ = J.leviTransferred rM l * DV.endoscopic d g := by
        rw [← finsum_mul, ← endoscopic_eq, leviTransferred_eq, mul_comm]

private theorem pairForm_transfer (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hPT1 : ∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k)
    (hPT2 : ∀ d', (∀ d l, J.productE d l ≠ d') → ∀ e k, DS.transfer d' (J.product e k) = 0)
    (d' : DS.ΔE) :
    pairForm J rM g (DS.transfer d') = J.leviEndoscopicValue rM g d' := by
  by_cases hd : ∃ d l, J.productE d l = d'
  · obtain ⟨d, l, rfl⟩ := hd
    have hset : {y : DV.ΔE × J.Stable | J.productE y.1 y.2 = J.productE d l} = {(d, l)} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun h => J.productE_injective
        (show (fun x : DV.ΔE × J.Stable => J.productE x.1 x.2) y =
          (fun x : DV.ΔE × J.Stable => J.productE x.1 x.2) (d, l) from h), fun h => ?_⟩
      subst h
      rfl
    rw [leviEndoscopicValue, hset, finsum_mem_singleton]
    exact pairForm_transfer_product J rM g hPT1 d l
  · simp only [not_exists] at hd
    have hset : {y : DV.ΔE × J.Stable | J.productE y.1 y.2 = d'} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy => hd y.1 y.2 hy
    rw [leviEndoscopicValue, hset, finsum_mem_empty, pairForm_apply]
    exact finsum_eq_zero_of_forall_eq_zero fun y => by rw [hPT2 d' hd, zero_mul]

/-- The linear form `pairForm` on the distributions of one part. -/
private def partForm (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space) (p : ζ.Part S) :
    DS.U p →ₗ[ℂ] ℂ :=
  pairForm J rM g ∘ₗ coordAt DS p

private theorem partForm_B (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hPT1 : ∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k)
    (hPT2 : ∀ d', (∀ d l, J.productE d l ≠ d') → ∀ e k, DS.transfer d' (J.product e k) = 0)
    (p : ζ.Part S) (d : DS.delta p) :
    partForm J rM g p (DS.B p d) = J.leviEndoscopicValue rM g ⟨p, d⟩ := by
  rw [partForm, LinearMap.comp_apply, coordAt_B, pairForm_transfer J rM g hPT1 hPT2]

private theorem partForm_properSum (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hPT1 : ∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k)
    (hPT2 : ∀ d', (∀ d l, J.productE d l ≠ d') → ∀ e k, DS.transfer d' (J.product e k) = 0)
    (p : ζ.Part S) :
    partForm J rM g p (C.properSum .elliptic p) =
      (C.lowerFibre .elliptic p).sum fun z a =>
        a * (C.weight z * J.leviEndoscopicValue rM g ⟨p, z.val.2⟩) := by
  rw [CoefficientFamilies.properSum, CoefficientFibre.proper, Finsupp.apply_linearCombination,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [Function.comp_apply, map_smul, CoefficientFamilies.pullback,
    partForm_B J rM g hPT1 hPT2, smul_eq_mul, smul_eq_mul]

private theorem partForm_reprSymm (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hPT1 : ∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k)
    (hPT2 : ∀ d', (∀ d l, J.productE d l ≠ d') → ∀ e k, DS.transfer d' (J.product e k) = 0)
    (p : ζ.Part S) (b : DS.delta p →₀ ℂ) :
    partForm J rM g p ((DS.B p).repr.symm b) =
      b.sum fun d a => a * J.leviEndoscopicValue rM g ⟨p, d⟩ := by
  rw [Module.Basis.repr_symm_apply, Finsupp.apply_linearCombination,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun d _ => ?_
  rw [Function.comp_apply, partForm_B J rM g hPT1 hPT2, smul_eq_mul]

/-- The distribution of (7.3) in one part, whose coordinates are the endoscopic elliptic
coefficients. -/
private def endoVector (p : ζ.Part S) : DS.U p :=
  (DS.A p).repr.symm (C.endoscopicCoordinates .elliptic p)

omit [DecidableEq (Place F)] in
open Classical in
private theorem endoVector_eq (p : ζ.Part S) :
    endoVector C p = C.properSum .elliptic p +
      if G.toMultipleGroup.IsQuasiSplit then
        (DS.B p).repr.symm (C.residualCoordinates .elliptic p) else 0 := by
  rw [endoVector, CoefficientFamilies.endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
    LinearEquiv.symm_apply_apply]
  by_cases hq : G.toMultipleGroup.IsQuasiSplit <;> simp [hq]

open Classical in
private theorem partForm_endoVector (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (p : ζ.Part S) :
    partForm J rM g p (endoVector C p) = partForm J rM g p (C.properSum .elliptic p) +
      if G.toMultipleGroup.IsQuasiSplit then
        partForm J rM g p ((DS.B p).repr.symm (C.residualCoordinates .elliptic p)) else 0 := by
  rw [endoVector_eq, map_add]
  split_ifs <;> simp

omit [DecidableEq (Place F)] in
private theorem bEll_mem (hC : C.EllipticInputs) (h : G.toMultipleGroup.IsQuasiSplit)
    (δ : DS.ΔE) (hb : C.bEll h δ ≠ 0) : δ ∈ C.ΔEell := by
  classical
  obtain ⟨p, d⟩ := δ
  change (DS.B p).repr (CoefficientFibre.residual (DS.A p) (C.invariant .elliptic p)
    (C.properSum .elliptic p)) d ≠ 0 at hb
  rw [CoefficientFibre.residual, map_sub, Finsupp.sub_apply] at hb
  by_cases h1 : (DS.B p).repr ((DS.A p).repr.symm (C.invariant .elliptic p)) d = 0
  · rw [h1, zero_sub, neg_ne_zero, CoefficientFamilies.properSum, CoefficientFibre.proper] at hb
    obtain ⟨z, hz, hz'⟩ := exists_of_linearCombination_ne
      (Finsupp.lapply d ∘ₗ (DS.B p).repr.toLinearMap)
      (fun z => C.weight z • C.pullback z) (C.lowerFibre .elliptic p) hb
    change (DS.B p).repr (C.weight z • DS.B p z.val.2) d ≠ 0 at hz'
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
      (Finsupp.lapply d ∘ₗ (DS.B p).repr.toLinearMap) (DS.A p) (C.invariant .elliptic p) h1
    refine Or.inl ⟨⟨p, e⟩, (hC.1 ⟨p, e⟩ he).1, ?_⟩
    rw [inverse_mk]
    exact he'

omit [DecidableEq (Place F)] in
private theorem aEndEll_mem (hC : C.EllipticInputs) (γ : DS.Γ) (ha : C.aEndEll γ ≠ 0) :
    γ ∈ C.ΓEell := by
  obtain ⟨p, e⟩ := γ
  have ha' : (DS.A p).repr (endoVector C p) e ≠ 0 := by
    rw [endoVector, LinearEquiv.apply_symm_apply]
    exact ha
  rw [endoVector_eq, map_add, Finsupp.add_apply] at ha'
  by_cases h1 : (DS.A p).repr (C.properSum .elliptic p) e = 0
  · rw [h1, zero_add] at ha'
    split_ifs at ha' with hq
    · rw [Module.Basis.repr_symm_apply] at ha'
      obtain ⟨d, hd, hd'⟩ := exists_of_linearCombination_ne
        (Finsupp.lapply e ∘ₗ (DS.A p).repr.toLinearMap) (DS.B p)
        (C.residualCoordinates .elliptic p) ha'
      exact ⟨⟨p, d⟩, bEll_mem C hC hq ⟨p, d⟩ hd, by rw [transfer_mk]; exact hd'⟩
    · simp at ha'
  · rw [CoefficientFamilies.properSum, CoefficientFibre.proper] at h1
    obtain ⟨z, hz, hz'⟩ := exists_of_linearCombination_ne
      (Finsupp.lapply e ∘ₗ (DS.A p).repr.toLinearMap)
      (fun z => C.weight z • C.pullback z) (C.lowerFibre .elliptic p) h1
    change (DS.A p).repr (C.weight z • DS.B p z.val.2) e ≠ 0 at hz'
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hz'
    exact ⟨⟨p, z.val.2⟩, Or.inr ⟨z.val.1, (hC.2 z.val.1 hz).1, z.property⟩,
      by rw [transfer_mk]; exact right_ne_zero_of_mul hz'⟩

omit [DecidableEq (Place F)] in
open Classical in
private theorem sumCoord_apply (Q : Finset (ζ.Part S)) (γ : DS.Γ) :
    (∑ p ∈ Q, coordAt DS p (endoVector C p)) γ = if γ.1 ∈ Q then C.aEndEll γ else 0 := by
  obtain ⟨q, e⟩ := γ
  rw [Finsupp.finsetSum_apply]
  split_ifs with hq
  · rw [Finset.sum_eq_single q]
    · rw [coordAt_self, endoVector, LinearEquiv.apply_symm_apply]
      rfl
    · intro p _ hp
      exact coordAt_ne _ _ _ _ (Ne.symm hp)
    · intro h
      exact absurd hq h
  · refine Finset.sum_eq_zero fun p hp => coordAt_ne _ _ _ _ ?_
    rintro rfl
    exact hq hp

private theorem rhs_eq (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hC : C.EllipticInputs)
    (hF1 : {y : DV.Γ × Z.unramifiedClasses V S |
      C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g ≠ 0}.Finite)
    (Q : Finset (ζ.Part S)) (hQ : ∀ y : DV.Γ × Z.unramifiedClasses V S,
      C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g ≠ 0 →
        (J.product y.1 y.2).1 ∈ Q) :
    ∑ᶠ e, J.leviEndoscopicCoefficient C rM e * DV.invariant e g =
      ∑ p ∈ Q, partForm J rM g p (endoVector C p) := by
  classical
  have h1 : ∀ e, J.leviEndoscopicCoefficient C rM e * DV.invariant e g =
      ∑ᶠ k, C.aEndEll (J.product e k) * rM k * DV.invariant e g := by
    intro e
    rw [leviEndoscopicCoefficient, finsum_mem_def, finsum_mul]
    refine finsum_congr fun k => ?_
    by_cases hk : k ∈ J.endoscopicEllipticClasses C
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, zero_mul]
      have : C.aEndEll (J.product e k) = 0 := by
        by_contra hne
        exact hk ⟨e, aEndEll_mem C hC _ hne⟩
      rw [this, zero_mul, zero_mul]
  calc ∑ᶠ e, J.leviEndoscopicCoefficient C rM e * DV.invariant e g
      = ∑ᶠ e, ∑ᶠ k, C.aEndEll (J.product e k) * rM k * DV.invariant e g := finsum_congr h1
    _ = ∑ᶠ y : DV.Γ × Z.unramifiedClasses V S,
          C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g :=
        (finsum_curry (fun y : DV.Γ × Z.unramifiedClasses V S =>
          C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g) hF1).symm
    _ = pairForm J rM g (∑ p ∈ Q, coordAt DS p (endoVector C p)) := by
        rw [pairForm_apply]
        refine finsum_congr fun y => ?_
        rw [sumCoord_apply]
        split_ifs with hy
        · ring
        · rw [zero_mul]
          by_contra hne
          exact hy (hQ y hne)
    _ = ∑ p ∈ Q, partForm J rM g p (endoVector C p) := by
        rw [map_sum]
        rfl

/-- The summand of a pair in the proper part of `leviDatumSum`. -/
private def properTerm (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space) (x : C.proper.Pair) :
    ℂ :=
  ((C.proper.aux x.1).weight : ℂ) * C.lower .elliptic x *
    ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g)

/-- The pairs with image in a part, for all parts together. -/
private def fibreIncl : (Σ p : ζ.Part S, C.proper.Fibre p) → C.proper.Pair :=
  fun w => w.2.val.1

omit [DecidableEq (Place F)] in
private theorem fibreIncl_injective : Injective (fibreIncl C) := by
  rintro ⟨p, ⟨⟨x, d⟩, hx⟩⟩ ⟨p', ⟨⟨x', d'⟩, hx'⟩⟩ h
  change x = x' at h
  subst h
  rw [hx] at hx'
  obtain ⟨rfl, hd⟩ := Sigma.mk.inj_iff.mp (Option.some.inj hx')
  cases hd
  rfl

private theorem proper_eq (unram : C.proper.reps.Index → Prop)
    (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hram : ∀ x : C.proper.Pair, ¬ unram x.1 → ∀ d l,
      (C.proper.aux x.1).image x.2 = some (J.productE d l) → J.leviTransferred rM l = 0)
    (hF2 : {x : C.proper.Pair | C.lower .elliptic x *
      ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) ≠ 0}.Finite)
    (Q : Finset (ζ.Part S))
    (hQ : ∀ x : C.proper.Pair, C.lower .elliptic x *
      ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) ≠ 0 →
        ∀ d', (C.proper.aux x.1).image x.2 = some d' → d'.1 ∈ Q) :
    ∑ᶠ x ∈ {x : C.proper.Pair | unram x.1},
        ((C.proper.aux x.1).weight : ℂ) * C.lower .elliptic x *
          ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) =
      ∑ p ∈ Q, (C.lowerFibre .elliptic p).sum fun z a =>
        a * (C.weight z * J.leviEndoscopicValue rM g ⟨p, z.val.2⟩) := by
  classical
  have h1 : ∑ᶠ x ∈ {x : C.proper.Pair | unram x.1},
      ((C.proper.aux x.1).weight : ℂ) * C.lower .elliptic x *
        ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) =
      ∑ᶠ x, properTerm J C rM g x := by
    rw [finsum_mem_def]
    refine finsum_congr fun x => ?_
    by_cases hx : x ∈ {x : C.proper.Pair | unram x.1}
    · rw [Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem hx]
      have : ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) = 0 := by
        cases him : (C.proper.aux x.1).image x.2 with
        | none => rfl
        | some d' =>
          show J.leviEndoscopicValue rM g d' = 0
          refine finsum_mem_of_eqOn_zero fun y hy => ?_
          have hy' : J.productE y.1 y.2 = d' := hy
          simp only [Pi.zero_apply]
          rw [hram x hx y.1 y.2 (him.trans (congrArg some hy'.symm)), zero_mul]
      rw [properTerm, this, mul_zero]
  have hsupp : support (properTerm J C rM g) ⊆ {x : C.proper.Pair | C.lower .elliptic x *
      ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) ≠ 0} := by
    intro x hx
    have hx' : properTerm J C rM g x ≠ 0 := hx
    rw [properTerm, mul_assoc] at hx'
    exact right_ne_zero_of_mul hx'
  have hrange : support (properTerm J C rM g) ⊆ range (fibreIncl C) := by
    intro x hx
    have hx' : properTerm J C rM g x ≠ 0 := hx
    cases him : (C.proper.aux x.1).image x.2 with
    | none =>
      exact absurd (show properTerm J C rM g x = 0 by
        rw [properTerm, him, Option.elim_none, mul_zero]) hx'
    | some d' => exact ⟨⟨d'.1, ⟨(x, d'.2), him⟩⟩, rfl⟩
  have hQ' : ∀ w, properTerm J C rM g (fibreIncl C w) ≠ 0 → w.1 ∈ Q := by
    rintro ⟨p, z⟩ hw
    exact hQ z.val.1 (hsupp hw) ⟨p, z.val.2⟩ z.property
  rw [h1, finsum_eq_sum_parts (properTerm J C rM g) (fibreIncl C) (fibreIncl_injective C)
    hrange (hF2.subset hsupp) Q hQ']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← finsum_finsupp_mul]
  refine finsum_congr fun z => ?_
  change ((C.proper.aux z.val.1.1).weight : ℂ) * C.lower .elliptic z.val.1 *
      ((C.proper.aux z.val.1.1).image z.val.1.2).elim 0 (J.leviEndoscopicValue rM g) =
    C.lower .elliptic z.val.1 * (C.weight z * J.leviEndoscopicValue rM g ⟨p, z.val.2⟩)
  rw [z.property, Option.elim_some, CoefficientFamilies.weight]
  ring

private theorem qs_eq (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hC : C.EllipticInputs) (h : G.toMultipleGroup.IsQuasiSplit)
    (hGT : ∀ δ ∈ C.ΔEell, DS.admissibleΔE δ → δ ∉ C.Δell → C.bEll h δ = 0)
    (hlarge : ∀ d l, J.productE d l ∈ C.ΔEell → J.leviTransferred rM l * DV.endoscopic d g ≠ 0 →
      DS.admissibleΔE (J.productE d l))
    (hF3 : {d | C.bEll h d * J.leviEndoscopicValue rM g d ≠ 0}.Finite)
    (Q : Finset (ζ.Part S))
    (hQ : ∀ d, C.bEll h d * J.leviEndoscopicValue rM g d ≠ 0 → d.1 ∈ Q) :
    ∑ᶠ d ∈ DS.Δ, C.bEll h d * J.leviEndoscopicValue rM g d =
      ∑ p ∈ Q, (C.residualCoordinates .elliptic p).sum fun d a =>
        a * J.leviEndoscopicValue rM g ⟨p, d⟩ := by
  classical
  have h1 : ∑ᶠ d ∈ DS.Δ, C.bEll h d * J.leviEndoscopicValue rM g d =
      ∑ᶠ d, C.bEll h d * J.leviEndoscopicValue rM g d := by
    rw [finsum_mem_def]
    refine finsum_congr fun d => ?_
    by_cases hd : d ∈ DS.Δ
    · rw [Set.indicator_of_mem hd]
    · rw [Set.indicator_of_notMem hd]
      by_contra hne
      have hne' : C.bEll h d * J.leviEndoscopicValue rM g d ≠ 0 := Ne.symm hne
      have hmem := bEll_mem C hC h d (left_ne_zero_of_mul hne')
      have hR : ∑ᶠ y ∈ {y : DV.ΔE × J.Stable | J.productE y.1 y.2 = d},
          J.leviTransferred rM y.2 * DV.endoscopic y.1 g ≠ 0 := right_ne_zero_of_mul hne'
      obtain ⟨y, hy, hy'⟩ := exists_ne_zero_of_finsum_mem_ne_zero hR
      have hy₁ : J.productE y.1 y.2 = d := hy
      have hadm : DS.admissibleΔE d := by
        rw [← hy₁]
        exact hlarge y.1 y.2 (by rw [hy₁]; exact hmem) hy'
      exact left_ne_zero_of_mul hne' (hGT d hmem hadm fun h' => hd h'.2)
  rw [h1, finsum_eq_sum_parts _ (id : DS.ΔE → DS.ΔE) injective_id (fun d _ => ⟨d, rfl⟩) hF3 Q
    (fun w hw => hQ w hw)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← finsum_finsupp_mul]
  rfl

private theorem regroup (unram : C.proper.reps.Index → Prop)
    (rM : Z.unramifiedClasses V S → ℂ) (g : TV.space)
    (hPT1 : ∀ d l e k, DS.transfer (J.productE d l) (J.product e k) =
      DV.transfer d e * J.transferRow l k)
    (hPT2 : ∀ d', (∀ d l, J.productE d l ≠ d') → ∀ e k, DS.transfer d' (J.product e k) = 0)
    (hC : C.EllipticInputs)
    (hram : ∀ x : C.proper.Pair, ¬ unram x.1 → ∀ d l,
      (C.proper.aux x.1).image x.2 = some (J.productE d l) → J.leviTransferred rM l = 0)
    (hGT : ∀ (h : G.toMultipleGroup.IsQuasiSplit), ∀ δ ∈ C.ΔEell, DS.admissibleΔE δ →
      δ ∉ C.Δell → C.bEll h δ = 0)
    (hlarge : ∀ d l, J.productE d l ∈ C.ΔEell → J.leviTransferred rM l * DV.endoscopic d g ≠ 0 →
      DS.admissibleΔE (J.productE d l))
    (hF1 : {y : DV.Γ × Z.unramifiedClasses V S |
      C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g ≠ 0}.Finite)
    (hF2 : {x : C.proper.Pair | C.lower .elliptic x *
      ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) ≠ 0}.Finite)
    (hF3 : ∀ h : G.toMultipleGroup.IsQuasiSplit,
      {d | C.bEll h d * J.leviEndoscopicValue rM g d ≠ 0}.Finite) :
    J.leviDatumSum C unram rM g = ∑ᶠ e, J.leviEndoscopicCoefficient C rM e * DV.invariant e g := by
  classical
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ : ∃ Q : Finset (ζ.Part S),
      (∀ y : DV.Γ × Z.unramifiedClasses V S,
        C.aEndEll (J.product y.1 y.2) * rM y.2 * DV.invariant y.1 g ≠ 0 →
          (J.product y.1 y.2).1 ∈ Q) ∧
      (∀ x : C.proper.Pair, C.lower .elliptic x *
        ((C.proper.aux x.1).image x.2).elim 0 (J.leviEndoscopicValue rM g) ≠ 0 →
          ∀ d', (C.proper.aux x.1).image x.2 = some d' → d'.1 ∈ Q) ∧
      (∀ h : G.toMultipleGroup.IsQuasiSplit, ∀ d,
        C.bEll h d * J.leviEndoscopicValue rM g d ≠ 0 → d.1 ∈ Q) := by
    refine ⟨hF1.toFinset.image (fun y => (J.product y.1 y.2).1) ∪
      hF2.toFinset.biUnion (fun x => (((C.proper.aux x.1).image x.2).map Sigma.fst).toFinset) ∪
      (if h : G.toMultipleGroup.IsQuasiSplit then (hF3 h).toFinset.image Sigma.fst else ∅),
      ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨y, hF1.mem_toFinset.mpr hy, rfl⟩))
    · intro x hx d' hd'
      simp only [Finset.mem_union]
      refine Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨x, hF2.mem_toFinset.mpr hx, ?_⟩))
      rw [hd']
      simp
    · intro h d hd
      simp only [Finset.mem_union]
      refine Or.inr ?_
      rw [dite_eq_left h]
      exact Finset.mem_image.mpr ⟨d, (hF3 h).mem_toFinset.mpr hd, rfl⟩
  rw [leviDatumSum, rhs_eq J C rM g hC hF1 Q hQ1, proper_eq J C unram rM g hram hF2 Q hQ2]
  by_cases hq : G.toMultipleGroup.IsQuasiSplit
  · rw [dite_eq_left hq, qs_eq J C rM g hC hq (hGT hq) hlarge (hF3 hq) Q (hQ3 hq),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [partForm_endoVector, ite_eq_left hq, partForm_properSum J C rM g hPT1 hPT2,
      partForm_reprSymm J rM g hPT1 hPT2]
  · rw [dite_eq_right hq, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [partForm_endoVector, ite_eq_right hq, add_zero, partForm_properSum J C rM g hPT1 hPT2]

end GlobalCentralTorus.UnramifiedProduct.Indexed

/-- `LeviEndoscopicRegroupingStatement` holds. -/
theorem leviEndoscopicRegrouping : LeviEndoscopicRegroupingStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ _ V S TV DV TS DS P J C unram rM g hPT1 hPT2 hC hram hGT hlarge hF1 hF2 hF3
  exact GlobalCentralTorus.UnramifiedProduct.Indexed.regroup J C unram rM g hPT1 hPT2 hC hram
    hGT hlarge hF1 hF2 hF3

end Langlands.Stabilization.Geometric
