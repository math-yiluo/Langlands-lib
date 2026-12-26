import Langlands.Stabilization.Geometric.EndoscopicLevel

/-!
# Global Theorem 1′ from Global Theorem 1: the coefficients

This module proves `OrbitalComparisonOfEllipticStatement` (J. Arthur, *A stable trace formula I.
General expansions* (2002), Corollary 10.4). At a single large set `S`, the expansions (2.8) and
(10.10) are compared row by row, and Global Theorem 1 on `S` identifies each elliptic row.
For (10.11) off the stable domain, only the term with `M = G` remains, and it vanishes by
Global Theorem 1(b) on `S`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Global Function Set Filter

universe u v w r

namespace Langlands.Stabilization.Geometric

private theorem exists_of_linearCombination_ne {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (φ : M →ₗ[ℂ] ℂ) (v : α → M) (c : α →₀ ℂ)
    (h : φ (Finsupp.linearCombination ℂ v c) ≠ 0) : ∃ a, c a ≠ 0 ∧ φ (v a) ≠ 0 := by
  rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply, Finsupp.sum] at h
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Function.comp_apply, smul_eq_mul] at hne
  exact ⟨a, Finsupp.mem_support_iff.mp ha, right_ne_zero_of_mul hne⟩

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

/-- Every elliptic element of the invariant basis occurs in the transfer of an extended
elliptic element: write `γ` in the extended basis and read off its own coordinate. -/
private theorem Γell_subset (γ : D.Γ) (hγ : γ ∈ D.Γell) : γ ∈ C.ΓEell := by
  obtain ⟨p, j⟩ := γ
  have h1 : (Finsupp.lapply j ∘ₗ (D.A p).repr.toLinearMap)
      (Finsupp.linearCombination ℂ (D.B p) ((D.B p).repr (D.A p j))) ≠ 0 := by
    rw [(D.B p).linearCombination_repr]
    simp
  obtain ⟨d, hd, hd'⟩ := exists_of_linearCombination_ne _ _ _ h1
  refine ⟨⟨p, d⟩, Or.inl ⟨⟨p, j⟩, hγ, ?_⟩, ?_⟩
  · rw [inverse_mk]
    exact hd
  · rw [transfer_mk]
    exact hd'

end Supports

/-! ### The elliptic rows -/

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (J : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)

/-- Global Theorem 1(a) on `S` identifies the endoscopic and ordinary elliptic rows of one
element `e` of the basis on `V`, for any function `r` on the bounded classes. -/
private theorem endoscopicRow_eq (hC : C.EllipticInputs)
    (hGT : ∀ x ∈ C.ΓEell, DS.admissibleΓ x → C.aEndEll x = C.aEll x)
    (rk : Z.unramifiedClasses V S → ℂ) (e : DV.Γ)
    (hadm : ∀ k, J.product e k ∈ C.ΓEell → DS.admissibleΓ (J.product e k)) :
    ∑ᶠ k ∈ J.endoscopicEllipticClasses C, C.aEndEll (J.product e k) * rk k =
      ∑ᶠ k ∈ P.ellipticClasses, C.aEll (J.product e k) * rk k := by
  classical
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun k => ?_
  have key : C.aEndEll (J.product e k) = C.aEll (J.product e k) := by
    by_cases hE : J.product e k ∈ C.ΓEell
    · exact hGT _ hE (hadm k hE)
    · have h1 : C.aEndEll (J.product e k) = 0 := by
        by_contra h
        exact hE (aEndEll_mem C hC _ h)
      have h2 : C.aEll (J.product e k) = 0 := by
        by_contra h
        exact hE (Γell_subset C _ (hC.1 _ h).1)
      rw [h1, h2]
  simp only [Set.indicator_apply]
  rw [key]
  by_cases ha : C.aEll (J.product e k) = 0
  · simp [ha]
  · have hell : J.product e k ∈ DS.Γell := (hC.1 _ ha).1
    have h1 : k ∈ J.endoscopicEllipticClasses C := ⟨e, Γell_subset C _ hell⟩
    have h2 : k ∈ P.ellipticClasses := ⟨e, J.product e k, by simp [J.pair_eq], hell⟩
    simp [h1, h2]

/-- Global Theorem 1(b) on `S` makes the coefficient (8.7) of an unstable element vanish. -/
private theorem bEllS_eq_zero (hC : C.EllipticInputs) (h : G.toMultipleGroup.IsQuasiSplit)
    (hGT : ∀ δ ∈ C.ΔEell, DS.admissibleΔE δ → δ ∉ C.Δell → C.bEll h δ = 0)
    (u : P.tests) (d : DV.ΔE) (hd : d ∉ DV.Δ) (hstab : ∀ l, J.productE d l ∈ DS.Δ → d ∈ DV.Δ)
    (hadm : ∀ l, J.productE d l ∈ C.ΔEell → DS.admissibleΔE (J.productE d l)) :
    J.bEllS C h u d = 0 := by
  have hz : ∀ l, C.bEll h (J.productE d l) * J.stableUnramifiedOrbital u l = 0 := by
    intro l
    have hb : C.bEll h (J.productE d l) = 0 := by
      by_cases hE : J.productE d l ∈ C.ΔEell
      · exact hGT _ hE (hadm l hE) fun hs => hd (hstab l hs.2)
      · by_contra hb
        exact hE (bEll_mem C hC h _ hb)
    rw [hb, zero_mul]
  unfold Indexed.bEllS
  simp only [hz, finsum_zero]

end GlobalCentralTorus.UnramifiedProduct.Indexed

open GlobalCentralTorus.UnramifiedProduct.Indexed

theorem orbitalComparisonOfElliptic : OrbitalComparisonOfEllipticStatement.{u,v,w,r} := by
  intro F _ _ _ A L W X s hM hRes hInv hEnd hS hAdmΓ hAdmΔ
  constructor
  · intro γ hγ
    obtain ⟨S, hSV, hF, hE, hs, hadm⟩ := ((eventually_ge_atTop A.V).and
      ((hInv γ).and ((hEnd.1 γ hγ).and (hS.and (hAdmΓ γ hγ))))).exists
    obtain ⟨hCi, hCc, hsub, -⟩ := hs hSV
    obtain ⟨hadmG, hadmM⟩ := hadm hSV
    rw [hE hSV, (hF hSV).2.2]
    unfold OrbitalLevis.Level.fullEndoscopicRow OrbitalLevis.Level.fullRow
      OrbitalLevis.Level.properEndoscopicRow OrbitalLevis.Level.properRow
    congr 1
    · exact endoscopicRow_eq _ _ hCi hCc.1 _ γ hadmG
    · refine finsum_congr fun i => ?_
      congr 1
      unfold LeviInduction.endoscopicTerm OrbitalLevis.Level.restricted
      refine finsum_congr fun μ => ?_
      by_cases hμ : (L.levi i).resΓ γ μ = 0
      · simp [hμ]
      · congr 1
        exact endoscopicRow_eq _ _ (hsub i).1 (hsub i).2.1 _ μ (hadmM i μ hμ)
  · intro hG δ hδ hδn
    obtain ⟨S, hSV, hE, hs, hadm⟩ := ((eventually_ge_atTop A.V).and
      ((hEnd.2 hG δ hδ).and (hS.and (hAdmΔ δ hδ)))).exists
    obtain ⟨hCi, hCc, -, hstab⟩ := hs hSV
    have hnot : δ ∉ A.D.Δ := by
      intro hst
      apply hδn
      rcases hδ with hδ | ⟨i, ν, hν, hr⟩
      · exact Or.inl ⟨hδ, hst⟩
      · exact Or.inr ⟨i, ν, ⟨hν, ((hRes i).2.2 δ ν hr).1 hst⟩, hr⟩
    rw [hE hSV]
    have h1 : (X S hSV).properStableRow W (hM hG) (s S hSV) δ = 0 := by
      unfold OrbitalLevis.Level.properStableRow OrbitalLevis.stableTerm
      simp [hδn]
    have h2 : (X S hSV).fullStableRow hG δ = 0 :=
      bEllS_eq_zero _ _ hCi hG (hCc.2 hG) _ δ hnot (hstab δ) (hadm hSV)
    rw [h1, h2, add_zero]

end Langlands.Stabilization.Geometric
