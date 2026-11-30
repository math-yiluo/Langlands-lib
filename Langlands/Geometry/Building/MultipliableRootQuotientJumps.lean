import Langlands.Geometry.Building.MultipliableRootPointLie
import Langlands.Geometry.Building.ParahoricNonnegativeRootGenerators

/-! # Quotient jumps of a multipliable root and affine roots

Assume that `P` satisfies the apartment axioms (`P.SatisfiesApartmentAxioms`), so that the
affine roots and the extended affine roots form affine root systems whose derivatives are the
relative roots. For a relative root `a` with `2a` a relative root, every element of `U_{a,x,t}`
outside `U_{2a}(F)` agrees, modulo `U_{2a}(F)`, with an element of an affine root group `U_ψ` with
derivative `a` and `ψ(x) ≥ t`. The proof takes the least value `t' ≥ t` at `x` of an affine root
with derivative `a`; the extended affine roots with values in `[t, t')` are finitely many, and
none of them is an affine root, so each of them can be passed modulo `U_{2a}(F)`
(KP Definition 6.3.4).
-/

noncomputable section

universe u uV uA

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel Pointwise
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace AffineRootSystem

variable {V : Type uV} {A : Type uA} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]

/-- Only finitely many affine roots with a given derivative take values in a bounded interval at
a point. -/
theorem IsAffineRootSystemWithRankZero.finite_apply_mem_Icc {Ψ : Set (A →ᵃ[ℝ] ℝ)}
    (hΨ : IsAffineRootSystemWithRankZero Ψ) {ψ₀ : A →ᵃ[ℝ] ℝ} (hψ₀ : ψ₀ ∈ Ψ) (x : A)
    (a b : ℝ) :
    {ξ | ξ ∈ Ψ ∧ ξ.linear = ψ₀.linear ∧ ξ x ∈ Set.Icc a b}.Finite := by
  refine (hΨ.finite_bounded ψ₀ hψ₀ (|a - ψ₀ x| + |b - ψ₀ x|)).subset ?_
  rintro ξ ⟨hξ, hlin, hab⟩
  refine ⟨hξ, hlin, fun y => ?_⟩
  have hconst : ξ y - ψ₀ y = ξ x - ψ₀ x := by
    have h1 := ξ.linear_apply_vsub y x
    have h2 := ψ₀.linear_apply_vsub y x
    rw [hlin] at h1
    simp only [vsub_eq_sub] at h1 h2
    linarith
  rw [hconst]
  rcases hab with ⟨ha, hb⟩
  rw [abs_le]
  constructor <;> cases abs_cases (a - ψ₀ x) <;> cases abs_cases (b - ψ₀ x) <;> linarith

end AffineRootSystem

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

theorem doubleRootGroupPoints_of_two_nsmul_mem {a : characterLattice P.S}
    (h2a : 2 • a ∈ relativeRoots P.i) :
    doubleRootGroupPoints P.i a = rootGroupPoints P.i (2 • a) := by
  classical
  simp only [doubleRootGroupPoints, h2a, ite_true]

/-- Let `g ∈ U_a(F)` have finite value `c` at `x`, and let `ψ` be the affine functional with
derivative `a` and `ψ(x) = c`. Then `ψ` is an extended affine root, since `g ∈ U_ψ` and
`g ∉ U_{ψ+}`. -/
theorem affineFunctional_mem_extendedAffineRoots (x : P.Apartment) (α : relativeRoots P.i)
    {g : rationalPoints G} (hg : g ∈ rootGroupPoints P.i α.1) {c : ℝ}
    (hc : x.val α.1 g = c) :
    P.apartment.affineFunctional α x c ∈ P.apartment.extendedAffineRoots := by
  refine ⟨α, rfl, fun heq => ?_⟩
  have hψx : P.apartment.affineFunctional α x c x = c := by
    simp only [KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add]
  have hmem : g ∈ P.apartment.affineRootGroup α (P.apartment.affineFunctional α x c) := by
    rw [KPApartmentData.mem_affineRootGroup_iff rfl x, hψx, hc]
    exact ⟨hg, le_rfl⟩
  rw [← heq, KPApartmentData.mem_affineRootGroupPlus_iff rfl x, hψx, hc] at hmem
  exact lt_irrefl _ hmem.2

/-- **Quotient jumps are affine roots.** Assume the apartment axioms
(`P.SatisfiesApartmentAxioms`) and let `a` and `2a` be relative roots. Every
`g ∈ U_{a,x,t}` outside `U_{2a}(F)` has a multiple `g w`, `w ∈ U_{2a}(F)`, in an affine root group
`U_ψ` with derivative `a` and `ψ(x) ≥ t`. -/
theorem exists_affineRoot_mul_mem (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    (α : relativeRoots P.i) (h2a : 2 • α.1 ∈ relativeRoots P.i) {t : ℝ}
    {g : rationalPoints G} (hg : g ∈ P.filtration x α.1 t)
    (hgW : g ∉ rootGroupPoints P.i (2 • α.1)) :
    ∃ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α ∧ t ≤ ψ.1 x ∧
      ∃ w ∈ rootGroupPoints P.i (2 • α.1), g * w ∈ P.affineRootGroup α ψ.1 := by
  classical
  have hΨ := hP.isAffineRootSystem_affineRoots
  have hΨ' := hP.isAffineRootSystem_extendedAffineRoots
  have hWU := P.rootGroupPoints_two_nsmul_le α.1
  -- an affine root with derivative `a`
  obtain ⟨ψ₀, hψ₀, hψ₀lin⟩ : ∃ ψ₀ ∈ P.affineRoots, ψ₀.linear = rootForm P.i α := by
    have : rootForm P.i α ∈ AffineRootSystem.derivativeRoots P.apartment.affineRoots := by
      rw [hP.derivativeRoots_affineRoots]
      exact ⟨α, rfl⟩
    exact AffineRootSystem.mem_derivativeRoots.mp this
  -- the least value `t' ≥ t` at `x` of an affine root with derivative `a`
  obtain ⟨ψ₁, hψ₁, hψ₁lin, hψ₁t⟩ := hΨ.exists_le_apply hψ₀ x t
  obtain ⟨ψs, ⟨hψs, hψslin, hψst⟩, hψsmin⟩ := Set.exists_min_image
    {ξ | ξ ∈ P.affineRoots ∧ ξ.linear = ψ₀.linear ∧ ξ x ∈ Set.Icc t (ψ₁ x)} (fun ξ => ξ x)
    (hΨ.finite_apply_mem_Icc hψ₀ x t (ψ₁ x)) ⟨ψ₁, hψ₁, hψ₁lin, hψ₁t, le_rfl⟩
  set t' := ψs x with ht'
  have hmin : ∀ ξ ∈ P.affineRoots, ξ.linear = rootForm P.i α → t ≤ ξ x → t' ≤ ξ x := by
    intro ξ hξ hξlin hξt
    by_cases hle : ξ x ≤ ψ₁ x
    · exact hψsmin ξ ⟨hξ, hξlin.trans hψ₀lin.symm, hξt, hle⟩
    · exact (hψst.2).trans (le_of_lt (lt_of_not_ge hle))
  have hψslin' : ψs.linear = rootForm P.i α := hψslin.trans hψ₀lin
  -- reaching depth `t'` suffices
  have hdone : ∀ w ∈ rootGroupPoints P.i (2 • α.1), ((t' : ℝ) : WithTop ℝ) ≤ x.val α.1 (g * w) →
      ∃ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α ∧ t ≤ ψ.1 x ∧
        ∃ w ∈ rootGroupPoints P.i (2 • α.1), g * w ∈ P.affineRootGroup α ψ.1 := by
    intro w hw hval
    refine ⟨⟨ψs, hψs⟩, hψslin', hψst.1, w, hw, ?_⟩
    rw [KPApartmentData.mem_affineRootGroup_iff hψslin' x]
    exact ⟨(rootGroupPoints P.i α.1).mul_mem (P.filtration_le_rootGroup x α.1 t hg) (hWU hw),
      hval⟩
  by_contra hcon
  have hnot : ∀ w ∈ rootGroupPoints P.i (2 • α.1), x.val α.1 (g * w) < ((t' : ℝ) : WithTop ℝ) :=
    fun w hw => lt_of_not_ge fun hval => hcon (hdone w hw hval)
  -- the values `≥ t` of `g w` are finitely many
  let S' : Set ℝ := {c | t ≤ c ∧ ∃ w ∈ rootGroupPoints P.i (2 • α.1), x.val α.1 (g * w) = c}
  have hgU : g ∈ rootGroupPoints P.i α.1 := P.filtration_le_rootGroup x α.1 t hg
  have hne1 : ∀ w ∈ rootGroupPoints P.i (2 • α.1), g * w ≠ 1 := by
    intro w hw h1
    apply hgW
    rw [mul_eq_one_iff_eq_inv] at h1
    rw [h1]
    exact (rootGroupPoints P.i (2 • α.1)).inv_mem hw
  have hfin : S'.Finite := by
    refine ((hΨ'.finite_apply_mem_Icc (P.apartment.affineRoots_subset_extendedAffineRoots hψs)
      x t t').image (fun ξ => ξ x)).subset ?_
    rintro c ⟨htc, w, hw, hc⟩
    refine ⟨P.apartment.affineFunctional α x c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact P.affineFunctional_mem_extendedAffineRoots x α
        ((rootGroupPoints P.i α.1).mul_mem hgU (hWU hw)) hc
    · rw [hψslin']
      rfl
    · simpa only [KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add] using htc
    · have := hnot w hw
      rw [hc, WithTop.coe_lt_coe] at this
      simpa only [KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add]
        using this.le
    · simp only [KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add]
  -- the value of `g` itself is in `S'`
  have hval1 : ∀ w ∈ rootGroupPoints P.i (2 • α.1), ∃ c : ℝ, x.val α.1 (g * w) = c := by
    intro w hw
    have hne : x.val α.1 (g * w) ≠ ⊤ := fun h =>
      hne1 w hw ((x.isValuation.eq_top_iff α.1 α.2 _
        ((rootGroupPoints P.i α.1).mul_mem hgU (hWU hw))).1 h)
    exact WithTop.ne_top_iff_exists.1 hne |>.imp fun c hc => hc.symm
  obtain ⟨c₀, hc₀⟩ := hval1 1 (rootGroupPoints P.i (2 • α.1)).one_mem
  have hc₀t : t ≤ c₀ := by
    have := hg.2
    rw [mul_one] at hc₀
    rw [hc₀, WithTop.coe_le_coe] at this
    exact this
  obtain ⟨cs, ⟨hcst, ws, hws, hcs⟩, hcsmax⟩ :=
    Set.exists_max_image S' id hfin ⟨c₀, hc₀t, 1, (rootGroupPoints P.i (2 • α.1)).one_mem, hc₀⟩
  -- the affine functional at the maximum is not an affine root
  set ψc := P.apartment.affineFunctional α x cs
  have hψcx : ψc x = cs := by
    simp only [ψc, KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add]
  have hcs_lt : cs < t' := by
    have := hnot ws hws
    rwa [hcs, WithTop.coe_lt_coe] at this
  have hψc_not : ψc ∉ P.affineRoots := by
    intro hψc
    have := hmin ψc hψc rfl (by rw [hψcx]; exact hcst)
    rw [hψcx] at this
    exact lt_irrefl _ (lt_of_le_of_lt this hcs_lt)
  have hsub : (P.apartment.affineRootGroup α ψc : Set (rationalPoints G)) ⊆
      (P.apartment.affineRootGroupPlus α ψc : Set (rationalPoints G)) *
        (doubleRootGroupPoints P.i α.1 : Set (rationalPoints G)) := by
    by_contra h
    exact hψc_not ⟨α, rfl, h⟩
  have hmem : g * ws ∈ P.apartment.affineRootGroup α ψc := by
    rw [KPApartmentData.mem_affineRootGroup_iff rfl x, hψcx, hcs]
    exact ⟨(rootGroupPoints P.i α.1).mul_mem hgU (hWU hws), le_rfl⟩
  obtain ⟨g', hg', w', hw', hgw⟩ := hsub hmem
  rw [SetLike.mem_coe, P.doubleRootGroupPoints_of_two_nsmul_mem h2a] at hw'
  change g' * w' = g * ws at hgw
  have hg'eq : g' = g * (ws * w'⁻¹) := by
    rw [← mul_assoc, ← hgw, mul_inv_cancel_right]
  have hw'' : ws * w'⁻¹ ∈ rootGroupPoints P.i (2 • α.1) :=
    (rootGroupPoints P.i (2 • α.1)).mul_mem hws ((rootGroupPoints P.i (2 • α.1)).inv_mem hw')
  rw [SetLike.mem_coe, KPApartmentData.mem_affineRootGroupPlus_iff rfl x, hψcx, hg'eq] at hg'
  obtain ⟨c', hc'⟩ := hval1 _ hw''
  rw [hc', WithTop.coe_lt_coe] at hg'
  have hc'S : c' ∈ S' := ⟨hcst.trans hg'.2.le, _, hw'', hc'⟩
  exact lt_irrefl _ (lt_of_lt_of_le hg'.2 (hcsmax c' hc'S))

end ParahoricBuildingData

end Langlands.Geometry.Building
