import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Highest spaces of a semisimple module with a weight decomposition -/

noncomputable section

namespace Langlands.Algebra.HighestSpaceSplitting

open Module

variable {k R M Λ : Type*} [Field k] [Ring R] [Algebra k R] [AddCommGroup M] [Module R M]
  [Module k M] [IsScalarTower k R M]

/-- The sum of the weight spaces `wt μ` over the weights `μ` with `r μ lam`. -/
def lowerSpace (wt : Λ → Submodule k M) (r : Λ → Λ → Prop) (lam : Λ) : Submodule k M :=
  ⨆ (μ : Λ) (_ : r μ lam), wt μ

variable (R) in
/-- The largest `R`-submodule whose underlying `k`-subspace lies in `lowerSpace wt r lam`. -/
def highestSubmodule (wt : Λ → Submodule k M) (r : Λ → Λ → Prop) (lam : Λ) :
    Submodule R M :=
  sSup {N : Submodule R M | N.restrictScalars k ≤ lowerSpace wt r lam}

variable (R) in
/-- The highest space at `lam`: the vectors of weight `lam` in `highestSubmodule R wt r lam`. -/
def highestSpace (wt : Λ → Submodule k M) (r : Λ → Λ → Prop) (lam : Λ) : Submodule k M :=
  (highestSubmodule R wt r lam).restrictScalars k ⊓ wt lam

variable (R) in
/-- The hypotheses on a module `M` over a `k`-algebra `R`, with `k`-subspaces `wt μ` indexed
by weights and a relation `r μ lam` ("`μ` lies below `lam`"), under which the highest spaces
control the `R`-linear endomorphisms of `M`. -/
structure IsHighestWeightModule (wt : Λ → Submodule k M) (r : Λ → Λ → Prop) : Prop where
  semisimple : IsSemisimpleModule R M
  indep : iSupIndep wt
  antisymm : ∀ a b : Λ, r a b → r b a → a = b
  mapsTo : ∀ (f : M →ₗ[R] M) (μ : Λ), ∀ v ∈ wt μ, f v ∈ wt μ
  exists_highest : ∀ L : Submodule R M, IsSimpleModule R L → ∃ lam : Λ,
    finrank k (L.restrictScalars k ⊓ wt lam : Submodule k M) = 1 ∧
      L.restrictScalars k ≤ lowerSpace wt r lam
  nonempty_linearEquiv : ∀ (L L' : Submodule R M) (lam : Λ),
    IsSimpleModule R L → IsSimpleModule R L' →
    finrank k (L.restrictScalars k ⊓ wt lam : Submodule k M) = 1 →
    L.restrictScalars k ≤ lowerSpace wt r lam →
    finrank k (L'.restrictScalars k ⊓ wt lam : Submodule k M) = 1 →
    L'.restrictScalars k ≤ lowerSpace wt r lam → Nonempty (L ≃ₗ[R] L')

variable {wt : Λ → Submodule k M} {r : Λ → Λ → Prop}

theorem restrictScalars_highestSubmodule_le (lam : Λ) :
    (highestSubmodule R wt r lam).restrictScalars k ≤ lowerSpace wt r lam := by
  rw [highestSubmodule, Submodule.restrictScalars_sSup]
  exact sSup_le (by rintro _ ⟨N, hN, rfl⟩; exact hN)

theorem le_highestSubmodule {lam : Λ} {N : Submodule R M}
    (hN : N.restrictScalars k ≤ lowerSpace wt r lam) : N ≤ highestSubmodule R wt r lam :=
  le_sSup hN

theorem rel_of_mem_lowerSpace (hwt : iSupIndep wt) {μ lam : Λ} {v : M} (hv : v ≠ 0)
    (hμ : v ∈ wt μ) (hlam : v ∈ lowerSpace wt r lam) : r μ lam := by
  by_contra h
  have hd := hwt.disjoint_biSup (y := {ν | r ν lam}) h
  exact hv ((Submodule.disjoint_def.mp hd) v hμ hlam)

/-- An `R`-linear endomorphism preserving every weight space preserves every highest
space. -/
theorem mapsTo_highestSpace (hmaps : ∀ (f : M →ₗ[R] M) (μ : Λ), ∀ v ∈ wt μ, f v ∈ wt μ)
    (f : M →ₗ[R] M) {lam : Λ} {v : M} (hv : v ∈ highestSpace R wt r lam) :
    f v ∈ highestSpace R wt r lam := by
  refine ⟨?_, hmaps f lam v hv.2⟩
  have hlow : lowerSpace wt r lam ≤ (lowerSpace wt r lam).comap (f.restrictScalars k) := by
    refine iSup₂_le fun μ hμ u hu => ?_
    exact (le_iSup₂ (f := fun ν (_ : r ν lam) => wt ν) μ hμ) (hmaps f μ u hu)
  have hle : (Submodule.map f (highestSubmodule R wt r lam)).restrictScalars k ≤
      lowerSpace wt r lam := by
    rintro _ ⟨y, hy, rfl⟩
    exact hlow (restrictScalars_highestSubmodule_le lam hy)
  exact le_highestSubmodule hle ⟨v, hv.1, rfl⟩

/-- A `k`-linear map sending weight spaces to weight spaces along a map `σ` of weights that
preserves `r`, and sending `R`-submodules to `R`-submodules, sends the highest space at `lam`
into the highest space at `σ lam`. -/
theorem mapsTo_highestSpace_of_map {σ : Λ → Λ} (hσ : ∀ a b, r a b → r (σ a) (σ b))
    (x : M →ₗ[k] M) (hx : ∀ μ, ∀ v ∈ wt μ, x v ∈ wt (σ μ))
    (hsub : ∀ N : Submodule R M, ∃ N' : Submodule R M,
      N'.restrictScalars k = (N.restrictScalars k).map x)
    {lam : Λ} {v : M} (hv : v ∈ highestSpace R wt r lam) :
    x v ∈ highestSpace R wt r (σ lam) := by
  obtain ⟨N', hN'⟩ := hsub (highestSubmodule R wt r lam)
  have hle : N'.restrictScalars k ≤ lowerSpace wt r (σ lam) := by
    rw [hN', Submodule.map_le_iff_le_comap]
    refine (restrictScalars_highestSubmodule_le lam).trans ?_
    refine iSup₂_le fun μ hμ u hu => ?_
    exact (le_iSup₂ (f := fun ν (_ : r ν (σ lam)) => wt ν) (σ μ) (hσ _ _ hμ)) (hx μ u hu)
  have hmem : x v ∈ N'.restrictScalars k := hN' ▸ Submodule.mem_map_of_mem hv.1
  exact ⟨le_highestSubmodule hle hmem, hx lam v hv.2⟩

namespace IsHighestWeightModule

variable (h : IsHighestWeightModule R wt r)
include h

/-- A simple submodule has a highest weight `lam` and a nonzero vector `v` spanning its
`lam`-weight vectors; `v` lies in the highest space at `lam`. -/
theorem exists_highest_vector (L : Submodule R M) (hL : IsSimpleModule R L) :
    ∃ (lam : Λ) (v : M), v ∈ L ∧ v ≠ 0 ∧ v ∈ highestSpace R wt r lam ∧
      (∀ w ∈ L, w ∈ wt lam → ∃ c : k, c • v = w) ∧
      finrank k (L.restrictScalars k ⊓ wt lam : Submodule k M) = 1 ∧
      L.restrictScalars k ≤ lowerSpace wt r lam := by
  obtain ⟨lam, h1, hle⟩ := h.exists_highest L hL
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
  refine ⟨lam, v, v.2.1, fun h0 => hv0 (Subtype.ext h0),
    ⟨le_highestSubmodule hle v.2.1, v.2.2⟩, ?_, h1, hle⟩
  intro w hwL hww
  obtain ⟨c, hc⟩ := hv ⟨w, hwL, hww⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- A simple submodule meets the highest space at `lam'` nontrivially only at its highest
weight. -/
theorem eq_of_mem_highestSpace {L : Submodule R M} (hL : IsSimpleModule R L) {lam lam' : Λ}
    {v u : M} (hvL : v ∈ L) (hv0 : v ≠ 0) (hv : v ∈ wt lam)
    (hle : L.restrictScalars k ≤ lowerSpace wt r lam)
    (huL : u ∈ L) (hu0 : u ≠ 0) (hu : u ∈ highestSpace R wt r lam') : lam' = lam := by
  have hat : IsAtom L := isSimpleModule_iff_isAtom.mp hL
  have hLS : L ≤ highestSubmodule R wt r lam' := by
    rcases hat.le_iff.mp (inf_le_left : L ⊓ highestSubmodule R wt r lam' ≤ L) with h0 | h1
    · have hmem : u ∈ L ⊓ highestSubmodule R wt r lam' := ⟨huL, hu.1⟩
      rw [h0] at hmem
      exact absurd ((Submodule.mem_bot R).mp hmem) hu0
    · rw [← h1]
      exact inf_le_right
  have h1 : r lam lam' :=
    rel_of_mem_lowerSpace h.indep hv0 hv (restrictScalars_highestSubmodule_le lam' (hLS hvL))
  have h2 : r lam' lam := rel_of_mem_lowerSpace h.indep hu0 hu.2 (hle huL)
  exact h.antisymm _ _ h2 h1

/-- An `R`-linear endomorphism vanishing on every highest space is zero. -/
theorem eq_zero_of_forall_highestSpace (f : M →ₗ[R] M)
    (hf : ∀ lam, ∀ v ∈ highestSpace R wt r lam, f v = 0) : f = 0 := by
  have := h.semisimple
  have hle : sSup {m : Submodule R M | IsSimpleModule R m} ≤ LinearMap.ker f := by
    refine sSup_le fun L hL => ?_
    obtain ⟨lam, v, hvL, hv0, hvW, -, -, -⟩ := h.exists_highest_vector L hL
    have hat : IsAtom L := isSimpleModule_iff_isAtom.mp hL
    rcases hat.le_iff.mp (inf_le_left : L ⊓ LinearMap.ker f ≤ L) with h0 | h1
    · have hmem : v ∈ L ⊓ LinearMap.ker f := ⟨hvL, hf lam v hvW⟩
      rw [h0] at hmem
      exact absurd ((Submodule.mem_bot R).mp hmem) hv0
    · rw [← h1]
      exact inf_le_right
  rw [IsSemisimpleModule.sSup_simples_eq_top, top_le_iff, LinearMap.ker_eq_top] at hle
  exact hle

/-- Every family of `k`-linear maps preserving the highest spaces is realized on the highest
spaces by one `R`-linear endomorphism. -/
theorem exists_linearMap (F : Λ → M →ₗ[k] M)
    (hF : ∀ lam, ∀ v ∈ highestSpace R wt r lam, F lam v ∈ highestSpace R wt r lam) :
    ∃ f : M →ₗ[R] M, ∀ lam, ∀ v ∈ highestSpace R wt r lam, f v = F lam v := by
  classical
  have := h.semisimple
  obtain ⟨s, hind, htop, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R M
  let A : s → Submodule R M := fun i => i.1
  have hA : iSupIndep A := (sSupIndep_iff s).mp hind
  have hAt : iSup A = ⊤ := by rw [← htop, sSup_eq_iSup']
  have hint : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hA hAt
  let e : (DirectSum s fun i => A i) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hint
  have he_symm : ∀ i (x : A i), e.symm (x : M) = DirectSum.lof R s (fun i => A i) i x := by
    intro i x
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (A := A) i x).symm
  let π : ∀ i, M →ₗ[R] A i := fun i =>
    DirectSum.component R s (fun i => A i) i ∘ₗ e.symm.toLinearMap
  have hπ : ∀ i (x : A i), π i x = x := by
    intro i x
    simp only [π, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he_symm,
      DirectSum.component.lof_self]
  -- every highest space is the sum of its intersections with the simple summands
  have hdec : ∀ lam, ∀ w ∈ highestSpace R wt r lam,
      w ∈ ⨆ j, ((A j).restrictScalars k ⊓ highestSpace R wt r lam) := by
    intro lam w hw
    have hw' : w = ∑ i ∈ (e.symm w).support, ((e.symm w i : A i) : M) := by
      conv_lhs => rw [← e.apply_symm_apply w, ← DirectSum.sum_support_of (e.symm w)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact DirectSum.coeLinearMap_of (A := A) i _
    rw [hw']
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨(e.symm w i).2, ?_⟩
    exact mapsTo_highestSpace h.mapsTo ((A i).subtype ∘ₗ π i) hw
  choose lam v hvL hv0 hvW hvspan hvrank hvle using fun i : s =>
    h.exists_highest_vector i.1 (hsimple i.1 i.2)
  -- each vector of the highest space at `lam i` is the image of `v i` under some map
  have hext : ∀ i, ∀ w ∈ highestSpace R wt r (lam i),
      ∃ g : A i →ₗ[R] M, g ⟨v i, hvL i⟩ = w := by
    intro i
    let T : Submodule k M :=
      { carrier := {w | ∃ g : A i →ₗ[R] M, g ⟨v i, hvL i⟩ = w}
        add_mem' := by
          rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
          exact ⟨g₁ + g₂, rfl⟩
        zero_mem' := ⟨0, rfl⟩
        smul_mem' := by
          rintro c _ ⟨g, rfl⟩
          exact ⟨c • g, rfl⟩ }
    suffices hT : highestSpace R wt r (lam i) ≤ T from fun w hw => hT hw
    intro w hw
    refine (iSup_le fun j => ?_ : ⨆ j, ((A j).restrictScalars k ⊓
      highestSpace R wt r (lam i)) ≤ T) (hdec _ w hw)
    rintro u ⟨huA, huW⟩
    by_cases hu0 : u = 0
    · rw [hu0]
      exact T.zero_mem
    have hl : lam i = lam j :=
      h.eq_of_mem_highestSpace (hsimple _ j.2) (hvL j) (hv0 j) (hvW j).2 (hvle j) huA hu0 huW
    obtain ⟨c, rfl⟩ := hvspan j u huA (hl ▸ huW.2)
    obtain ⟨φ⟩ := h.nonempty_linearEquiv (A i) (A j) (lam i) (hsimple _ i.2) (hsimple _ j.2)
      (hvrank i) (hvle i) (hl ▸ hvrank j) (hl ▸ hvle j)
    have hy : ((φ ⟨v i, hvL i⟩ : A j) : M) ∈ wt (lam j) := by
      have := h.mapsTo ((A j).subtype ∘ₗ φ.toLinearMap ∘ₗ π i) (lam i) (v i) (hvW i).2
      have hπv : π i (v i) = ⟨v i, hvL i⟩ := hπ i ⟨v i, hvL i⟩
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Submodule.subtype_apply, hπv] at this
      rw [← hl]
      exact this
    obtain ⟨d, hd⟩ := hvspan j _ (φ ⟨v i, hvL i⟩).2 hy
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hd
      have : (⟨v i, hvL i⟩ : A i) = 0 := φ.injective (Subtype.ext (by simpa using hd.symm))
      exact hv0 i (congrArg Subtype.val this)
    refine ⟨(c / d) • ((A j).subtype ∘ₗ φ.toLinearMap), ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, Submodule.subtype_apply, ← hd, smul_smul, div_mul_cancel₀ c hd0]
  choose g hg using fun i => hext i (F (lam i) (v i)) (hF _ _ (hvW i))
  let f : M →ₗ[R] M := DirectSum.toModule R s M g ∘ₗ e.symm.toLinearMap
  have hf : ∀ i (x : A i), f x = g i x := by
    intro i x
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, he_symm,
      DirectSum.toModule_lof]
  refine ⟨f, fun lam' w hw => ?_⟩
  have hker : ⨆ j, ((A j).restrictScalars k ⊓ highestSpace R wt r lam') ≤
      LinearMap.ker (f.restrictScalars k - F lam') := by
    refine iSup_le fun j u hu => ?_
    obtain ⟨huA, huW⟩ := hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.restrictScalars_apply]
    by_cases hu0 : u = 0
    · simp [hu0]
    have hl : lam' = lam j :=
      h.eq_of_mem_highestSpace (hsimple _ j.2) (hvL j) (hv0 j) (hvW j).2 (hvle j) huA hu0 huW
    subst hl
    obtain ⟨c, rfl⟩ := hvspan j u huA huW.2
    rw [LinearMap.map_smul_of_tower, map_smul]
    congr 1
    exact (hf j ⟨v j, hvL j⟩).trans (hg j)
  have := hker (hdec lam' w hw)
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this

/-- Splitting of the implementers. Let a group `Γ` act on the weights and a group `Q` act
faithfully and `k`-linearly on `M` through `φ`. Suppose every invertible `k`-linear
endomorphism of `M` lies in the image of `φ`. Let `Imp e` be nonempty subsets of `Q` closed
under products and inverses along `Γ`, with `Imp 1` exactly the set of elements acting
`R`-linearly. If elements of `Imp e` send the highest space at `lam` into that at `e • lam`,
then `e ↦ Imp e` has a homomorphic section. -/
theorem exists_monoidHom {Γ Q : Type*} [Group Γ] [Group Q] [MulAction Γ Λ]
    (φ : Q →* Module.End k M) (hφ : Function.Injective φ) (Imp : Γ → Set Q)
    (hne : ∀ e, (Imp e).Nonempty)
    (hmul : ∀ e f x y, x ∈ Imp e → y ∈ Imp f → x * y ∈ Imp (e * f))
    (hinv : ∀ e x, x ∈ Imp e → x⁻¹ ∈ Imp e⁻¹)
    (hone : ∀ x, x ∈ Imp 1 ↔ ∃ g : M →ₗ[R] M, φ x = g.restrictScalars k)
    (hunit : ∀ g : Module.End k M, IsUnit g → ∃ x, φ x = g)
    (hW : ∀ e x, x ∈ Imp e → ∀ lam, ∀ v ∈ highestSpace R wt r lam,
      φ x v ∈ highestSpace R wt r (e • lam)) :
    ∃ s : Γ →* Q, ∀ e, s e ∈ Imp e := by
  classical
  let rep : Λ → Λ := fun lam => (Quotient.mk (MulAction.orbitRel Γ Λ) lam).out
  have hrep_smul : ∀ (e : Γ) lam, rep (e • lam) = rep lam := fun e lam =>
    congrArg Quotient.out (Quotient.sound (MulAction.mem_orbit lam e))
  have hrep : ∀ lam, ∃ g : Γ, g • rep lam = lam := fun lam => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (Quotient.mk_out (s := MulAction.orbitRel Γ Λ) lam)
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  choose γ hγ using hrep
  choose y hy using fun lam => hne (γ lam)
  have hT : ∀ (e : Γ) (lam : Λ), ∀ v ∈ highestSpace R wt r lam,
      φ (y (e • lam) * (y lam)⁻¹) v ∈ highestSpace R wt r (e • lam) := by
    intro e lam v hv
    rw [map_mul, Module.End.mul_apply]
    have h1 := hW _ _ (hinv _ _ (hy lam)) lam v hv
    rw [show (γ lam)⁻¹ • lam = rep (e • lam) by
      rw [hrep_smul, inv_smul_eq_iff, hγ]] at h1
    have h2 := hW _ _ (hy (e • lam)) _ _ h1
    rwa [hγ] at h2
  have huniq : ∀ e u u', u ∈ Imp e → u' ∈ Imp e →
      (∀ lam, ∀ v ∈ highestSpace R wt r lam, φ u v = φ u' v) → u = u' := by
    intro e u u' hu hu' heq
    have h1 : u⁻¹ * u' ∈ Imp 1 := by
      have := hmul _ _ _ _ (hinv _ _ hu) hu'
      rwa [inv_mul_cancel] at this
    obtain ⟨g, hg⟩ := (hone _).mp h1
    have hfix : ∀ lam, ∀ v ∈ highestSpace R wt r lam, φ (u⁻¹ * u') v = v := by
      intro lam v hv
      rw [map_mul, Module.End.mul_apply, ← heq lam v hv, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    have hg1 : g - LinearMap.id = 0 := h.eq_zero_of_forall_highestSpace _ fun lam v hv => by
      have := hfix lam v hv
      rw [hg, LinearMap.restrictScalars_apply] at this
      rw [LinearMap.sub_apply, this, LinearMap.id_apply, sub_self]
    have h2 : φ (u⁻¹ * u') = φ 1 := by
      rw [hg, map_one]
      ext v
      have := congrArg (fun F : M →ₗ[R] M => F v) hg1
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply,
        sub_eq_zero] at this
      simpa using this
    exact inv_mul_eq_one.mp (hφ h2)
  have hexists : ∀ e, ∃ u ∈ Imp e, ∀ lam, ∀ v ∈ highestSpace R wt r lam,
      φ u v = φ (y (e • lam) * (y lam)⁻¹) v := by
    intro e
    obtain ⟨x, hx⟩ := hne e
    have hF : ∀ lam, ∀ v ∈ highestSpace R wt r lam,
        φ (x⁻¹ * (y (e • lam) * (y lam)⁻¹)) v ∈ highestSpace R wt r lam := by
      intro lam v hv
      rw [map_mul, Module.End.mul_apply]
      have := hW _ _ (hinv _ _ hx) _ _ (hT e lam v hv)
      rwa [inv_smul_smul] at this
    have hF' : ∀ lam, ∀ v ∈ highestSpace R wt r lam,
        φ (y lam * (y (e • lam))⁻¹ * x) v ∈ highestSpace R wt r lam := by
      intro lam v hv
      rw [map_mul, Module.End.mul_apply]
      have h2 := hT e⁻¹ (e • lam) _ (hW _ _ hx _ _ hv)
      rwa [inv_smul_smul] at h2
    obtain ⟨z, hz⟩ := h.exists_linearMap (fun lam => φ (x⁻¹ * (y (e • lam) * (y lam)⁻¹))) hF
    obtain ⟨z', hz'⟩ := h.exists_linearMap (fun lam => φ (y lam * (y (e • lam))⁻¹ * x)) hF'
    have hzz' : z * z' = 1 := by
      refine sub_eq_zero.mp (h.eq_zero_of_forall_highestSpace _ fun lam v hv => ?_)
      rw [LinearMap.sub_apply, Module.End.mul_apply, hz' lam v hv, hz lam _ (hF' lam v hv),
        ← Module.End.mul_apply, ← map_mul,
        show x⁻¹ * (y (e • lam) * (y lam)⁻¹) * (y lam * (y (e • lam))⁻¹ * x) = 1 by group,
        map_one, Module.End.one_apply, Module.End.one_apply, sub_self]
    have hz'z : z' * z = 1 := by
      refine sub_eq_zero.mp (h.eq_zero_of_forall_highestSpace _ fun lam v hv => ?_)
      rw [LinearMap.sub_apply, Module.End.mul_apply, hz lam v hv, hz' lam _ (hF lam v hv),
        ← Module.End.mul_apply, ← map_mul,
        show y lam * (y (e • lam))⁻¹ * x * (x⁻¹ * (y (e • lam) * (y lam)⁻¹)) = 1 by group,
        map_one, Module.End.one_apply, Module.End.one_apply, sub_self]
    have hunit_z : IsUnit (z.restrictScalars k) := by
      refine ⟨⟨z.restrictScalars k, z'.restrictScalars k, ?_, ?_⟩, rfl⟩
      · ext v
        simpa using congrArg (fun F : M →ₗ[R] M => F v) hzz'
      · ext v
        simpa using congrArg (fun F : M →ₗ[R] M => F v) hz'z
    obtain ⟨w, hw⟩ := hunit _ hunit_z
    have hw1 : w ∈ Imp 1 := (hone w).mpr ⟨z, hw⟩
    refine ⟨x * w, by simpa using hmul _ _ _ _ hx hw1, fun lam v hv => ?_⟩
    rw [map_mul, Module.End.mul_apply, hw, LinearMap.restrictScalars_apply, hz lam v hv,
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  choose u hu hu_eq using hexists
  refine ⟨MonoidHom.mk' u fun e f => ?_, hu⟩
  refine huniq (e * f) _ _ (hu (e * f)) (hmul _ _ _ _ (hu e) (hu f)) fun lam v hv => ?_
  rw [hu_eq _ lam v hv, map_mul φ (u e) (u f), Module.End.mul_apply, hu_eq f lam v hv,
    hu_eq e _ _ (hT f lam v hv), ← Module.End.mul_apply, ← map_mul, mul_smul,
    show y (e • f • lam) * (y (f • lam))⁻¹ * (y (f • lam) * (y lam)⁻¹) =
      y (e • f • lam) * (y lam)⁻¹ by group]

end IsHighestWeightModule

end Langlands.Algebra.HighestSpaceSplitting
