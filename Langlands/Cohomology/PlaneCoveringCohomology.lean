import Langlands.Cohomology.OpenMayerVietoris
import Langlands.Topology.PlaneCoveringSheets

/-! # Cohomology over sheeted opens in the complex plane -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Langlands.Cohomology.OpenMayerVietoris Langlands.Topology.PlaneCoveringSheets
open Langlands.Sheaf

set_option autoImplicit false

universe u

namespace Langlands.Cohomology.PlaneBranchedCover

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (I : InjectiveResolution (LocallyConstantFunctions.sheaf X R M))

section Degree0

/-- Degree-zero cohomology over `U` is finite exactly when there are finitely many locally
constant functions on `U`. -/
theorem finite_H0_iff (U : Opens X) : Finite (H I 0 U) ↔ Finite (LocallyConstant U M) :=
  (Equiv.ofBijective _ (φ_bijective I U)).finite_iff.symm

/-- There are finitely many locally constant functions on `U` if each of two open subsets
has finitely many and their union misses only points of a finite set. -/
theorem finite_lc_of_cover [Finite M] {U U₁ U₂ : Opens X} (h₁ : U₁ ≤ U) (h₂ : U₂ ≤ U)
    {D : Set X} (hD : D.Finite) (hcov : ∀ x ∈ U, x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ D)
    [Finite (LocallyConstant U₁ M)] [Finite (LocallyConstant U₂ M)] :
    Finite (LocallyConstant U M) := by
  classical
  have : Finite D := hD.to_subtype
  let Φ : LocallyConstant U M → LocallyConstant U₁ M × LocallyConstant U₂ M × (D → M) :=
    fun f => (f.comap (LocallyConstantFunctions.openInclusion (homOfLE h₁)),
      f.comap (LocallyConstantFunctions.openInclusion (homOfLE h₂)),
      fun d => if hd : d.1 ∈ U then f ⟨d.1, hd⟩ else 0)
  refine Finite.of_injective Φ fun f g hfg => ?_
  ext x
  rcases hcov x.1 x.2 with hx | hx | hx
  · exact congrArg (fun p => p.1 ⟨x.1, hx⟩) hfg
  · exact congrArg (fun p => p.2.1 ⟨x.1, hx⟩) hfg
  · have := congrArg (fun p => p.2.2 ⟨x.1, hx⟩) hfg
    simpa [Φ, x.2] using this

end Degree0

section MayerVietoris

/-- A class of positive degree over `U` vanishes if `U` is the union of two opens on which it
vanishes, and restriction from the first open to the intersection is surjective one degree
lower. -/
theorem eq_zero_of_le_sup {U A B : Opens X} (hA : A ≤ U) (hB : B ≤ U) (hU : U ≤ A ⊔ B)
    (n : ℕ) (c : H I (n + 1) U) (hcA : res I (n + 1) hA c = 0) (hcB : res I (n + 1) hB c = 0)
    (hsurj : Function.Surjective (res I n (inf_le_left : A ⊓ B ≤ A))) : c = 0 := by
  obtain rfl : U = A ⊔ B := le_antisymm hU (sup_le hA hB)
  refine eq_zero_of_res I A B n c hcA hcB fun d => ?_
  obtain ⟨a, rfl⟩ := hsurj d
  exact ⟨a, 0, by rw [map_zero, sub_zero]⟩

/-- Cohomology over `U` vanishes in degrees at least two and is finite in degrees zero and
one. -/
def Good (U : Opens X) : Prop :=
  (∀ n (c : H I (n + 1 + 1) U), c = 0) ∧ Finite (H I 1 U) ∧ Finite (H I 0 U)

/-- The Mayer–Vietoris step: the union of two good opens whose intersection has vanishing
cohomology in positive degrees and finite degree-zero cohomology is good. -/
theorem good_of_le_sup [Finite M] {U A B : Opens X} (hA : A ≤ U) (hB : B ≤ U) (hU : U ≤ A ⊔ B)
    (gA : Good I A) (gB : Good I B) (hAB : ∀ n (d : H I (n + 1) (A ⊓ B)), d = 0)
    (hAB0 : Finite (H I 0 (A ⊓ B))) : Good I U := by
  obtain rfl : U = A ⊔ B := le_antisymm hU (sup_le hA hB)
  refine ⟨fun n c => eq_zero_of_res I A B (n + 1) c (gA.1 n _) (gB.1 n _) fun d =>
    ⟨0, 0, by rw [hAB n d]; simp⟩, ?_, ?_⟩
  · have := gA.2.1
    have := gB.2.1
    exact finite_of_mv I A B 0
  · have hA0 := (finite_H0_iff I A).1 gA.2.2
    have hB0 := (finite_H0_iff I B).1 gB.2.2
    refine (finite_H0_iff I _).2 ?_
    exact finite_lc_of_cover le_sup_left le_sup_right Set.finite_empty fun x hx =>
      (Opens.mem_sup.1 hx).imp_right Or.inl

end MayerVietoris

section Sheeted

variable {Ψ : C(X, ℂ)} {S : Set ℂ}

theorem eq_bot_of_empty {U : Opens X} (hU : (U : Set X) = Ψ ⁻¹' S) (hS : S = ∅) : U = ⊥ := by
  apply SetLike.coe_injective
  rw [hU, hS, Set.preimage_empty, Opens.coe_bot]

theorem mem_of_coe_eq {U : Opens X} (hU : (U : Set X) = Ψ ⁻¹' S) {x : X} (hx : Ψ x ∈ S) :
    x ∈ U := by
  rw [← SetLike.mem_coe, hU]
  exact hx

theorem apply_mem_of_coe_eq {U : Opens X} (hU : (U : Set X) = Ψ ⁻¹' S) (x : U) : Ψ x ∈ S := by
  have := x.2
  rw [← SetLike.mem_coe, hU] at this
  exact this

variable (hS : IsSheeted (⇑Ψ) S)
include hS

/-- Over a sheeted set, cohomology of positive degree vanishes: the preimage is a finite
disjoint union of contractible open sheets. -/
theorem sheeted_eq_zero [T2Space X] (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite) {U : Opens X}
    (hU : (U : Set X) = Ψ ⁻¹' S) (n : ℕ) (c : H I (n + 1) U) : c = 0 := by
  classical
  rcases S.eq_empty_or_nonempty with hSe | ⟨a, ha⟩
  · exact (ModuleCat.subsingleton_of_isZero
      (isZero_H_of_eq_bot I (n + 1) (eq_bot_of_empty hU hSe))).elim _ _
  · let a₀ : S := ⟨a, ha⟩
    have : Finite (⇑Ψ ⁻¹' {(a₀ : ℂ)}) := (hfin a).to_subtype
    have : Fintype (⇑Ψ ⁻¹' {(a₀ : ℂ)}) := Fintype.ofFinite _
    let Wsh : (⇑Ψ ⁻¹' {(a₀ : ℂ)}) → Opens X := fun e => ⟨hS.sheet a₀ e, hS.isOpen_sheet a₀ e⟩
    refine eq_zero_of_res_of_pairwiseDisjoint I Wsh n Finset.univ ?_ ?_ c ?_
    · intro e _ e' _ hne
      exact Opens.coe_disjoint.1 (hS.sheet_disjoint a₀ hne)
    · intro x hx
      obtain ⟨e, he⟩ := hS.exists_mem_sheet a₀ (apply_mem_of_coe_eq hU ⟨x, hx⟩)
      exact Finset.le_sup (f := Wsh) (Finset.mem_univ e) he
    · intro e _
      have hset : ((U ⊓ Wsh e : Opens X) : Set X) = hS.sheet a₀ e := by
        rw [Opens.coe_inf, hU]
        exact Set.inter_eq_right.2 (hS.sheet_subset a₀ e)
      have : ContractibleSpace (hS.sheet a₀ e) := hS.contractibleSpace_sheet a₀ e
      have : ContractibleSpace (U ⊓ Wsh e : Opens X) := (Homeomorph.setCongr hset).contractibleSpace
      exact (ModuleCat.subsingleton_of_isZero
        (isZero_H_of_contractible R M I n (U ⊓ Wsh e))).elim _ _

omit [AddCommGroup M] in
/-- A locally constant function on the preimage of a preconnected `T ⊆ S` takes at a point of
a sheet the value it takes at the point of the fibre indexing that sheet. -/
theorem sheeted_lc_eq {T : Set ℂ} (hTS : T ⊆ S) (hT : IsPreconnected T) {V : Opens X}
    (hV : (V : Set X) = Ψ ⁻¹' T) (a₀ : S) (ha₀ : (a₀ : ℂ) ∈ T) (f : LocallyConstant V M)
    (e : ⇑Ψ ⁻¹' {(a₀ : ℂ)}) (x : V) (hx : x.1 ∈ hS.sheet a₀ e) :
    f x = f ⟨e.1, mem_of_coe_eq hV (by rw [show Ψ e.1 = a₀ from e.2]; exact ha₀)⟩ := by
  let g : (⇑Ψ ⁻¹' T) → M := fun y => f ⟨y.1, mem_of_coe_eq hV y.2⟩
  have hg : IsLocallyConstant g :=
    f.isLocallyConstant.comp_continuous (continuous_subtype_val.subtype_mk _)
  have key := hS.apply_eq_of_mem_sheet a₀ hTS hT g hg e ⟨x.1, apply_mem_of_coe_eq hV x⟩ hx
    ⟨a₀.1, ha₀⟩
  have hσ : hS.σ a₀ e ⟨a₀.1, hTS ha₀⟩ = e.1 := hS.σ_base a₀ e
  calc f x = g ⟨x.1, apply_mem_of_coe_eq hV x⟩ := rfl
    _ = _ := key
    _ = _ := congrArg f (Subtype.ext hσ)

/-- Over a sheeted set with finite fibres, degree-zero cohomology is finite. -/
theorem sheeted_finite_H0 [Finite M] (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite) {U : Opens X}
    (hU : (U : Set X) = Ψ ⁻¹' S) : Finite (H I 0 U) := by
  refine (finite_H0_iff I U).2 ?_
  rcases S.eq_empty_or_nonempty with hSe | ⟨a, ha⟩
  · have : IsEmpty U := ⟨fun x => by
      have := apply_mem_of_coe_eq hU x
      rw [hSe] at this
      exact this⟩
    exact Finite.of_injective _ DFunLike.coe_injective
  · let a₀ : S := ⟨a, ha⟩
    have : Finite (⇑Ψ ⁻¹' {(a₀ : ℂ)}) := (hfin a).to_subtype
    refine Finite.of_injective (fun (f : LocallyConstant U M) (e : ⇑Ψ ⁻¹' {(a₀ : ℂ)}) =>
      f ⟨e.1, mem_of_coe_eq hU (by rw [show Ψ e.1 = a₀ from e.2]; exact ha)⟩) ?_
    intro f g hfg
    ext x
    obtain ⟨e, he⟩ := hS.exists_mem_sheet a₀ (apply_mem_of_coe_eq hU x)
    rw [sheeted_lc_eq hS subset_rfl hS.isPreconnected hU a₀ ha f e x he,
      sheeted_lc_eq hS subset_rfl hS.isPreconnected hU a₀ ha g e x he]
    exact congrFun hfg e

/-- Restriction between preimages of nested sheeted sets is surjective in every degree. -/
theorem sheeted_res_surjective [T2Space X] (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite) {S' : Set ℂ}
    (hS' : IsSheeted (⇑Ψ) S') (hSS : S' ⊆ S) {U V : Opens X} (hU : (U : Set X) = Ψ ⁻¹' S)
    (hV : (V : Set X) = Ψ ⁻¹' S') (h : V ≤ U) (n : ℕ) : Function.Surjective (res I n h) := by
  classical
  intro d
  rcases n with _ | m
  swap
  · exact ⟨0, by rw [map_zero, sheeted_eq_zero I hS' hfin hV m d]⟩
  rcases S'.eq_empty_or_nonempty with hSe | ⟨a, ha⟩
  · exact ⟨0, (ModuleCat.subsingleton_of_isZero
      (isZero_H_of_eq_bot I 0 (eq_bot_of_empty hV hSe))).elim _ _⟩
  let a₀ : S := ⟨a, hSS ha⟩
  have : Finite (⇑Ψ ⁻¹' {(a₀ : ℂ)}) := (hfin a).to_subtype
  obtain ⟨f', rfl⟩ : ∃ f' : LocallyConstant V M, φ I V f' = d := (φ_bijective I V).2 d
  have hidx : ∀ x : U, ∃ e, x.1 ∈ hS.sheet a₀ e := fun x =>
    hS.exists_mem_sheet a₀ (apply_mem_of_coe_eq hU x)
  let idx : U → ⇑Ψ ⁻¹' {(a₀ : ℂ)} := fun x => (hidx x).choose
  have hmem : ∀ e : ⇑Ψ ⁻¹' {(a₀ : ℂ)}, e.1 ∈ V := fun e =>
    mem_of_coe_eq hV (by rw [show Ψ e.1 = a₀ from e.2]; exact ha)
  have hloc : IsLocallyConstant fun x : U => f' ⟨(idx x).1, hmem (idx x)⟩ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    have ho : IsOpen (Subtype.val ⁻¹' hS.sheet a₀ (idx x) : Set U) :=
      (hS.isOpen_sheet a₀ _).preimage continuous_subtype_val
    filter_upwards [ho.mem_nhds (hidx x).choose_spec] with y hy
    have hyx : idx y = idx x := hS.eq_of_mem_sheet a₀ (hidx y).choose_spec hy
    rw [hyx]
  let f : LocallyConstant U M := ⟨_, hloc⟩
  refine ⟨φ I U f, (φ_naturality I h f).trans ?_⟩
  refine congrArg (φ I V) (LocallyConstant.ext fun z => ?_)
  change f' ⟨(idx ⟨z.1, h z.2⟩).1, _⟩ = f' z
  exact (sheeted_lc_eq hS hSS hS'.isPreconnected hV a₀ ha f' _ z
    (hidx ⟨z.1, h z.2⟩).choose_spec).symm

/-- A preimage of a sheeted open has cohomology vanishing in positive degrees and finite
in degree zero. -/
theorem sheeted_good [T2Space X] [Finite M] (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite) {U : Opens X}
    (hU : (U : Set X) = Ψ ⁻¹' S) : Good I U := by
  have : Subsingleton (H I 1 U) :=
    ⟨fun c d => (sheeted_eq_zero I hS hfin hU 0 c).trans (sheeted_eq_zero I hS hfin hU 0 d).symm⟩
  exact ⟨fun n => sheeted_eq_zero I hS hfin hU (n + 1), inferInstance,
    sheeted_finite_H0 I hS hfin hU⟩

/-- In positive degrees a class on `U = A ⊔ B` vanishes if its restriction to `B` does,
provided `A` and `A ⊓ B` are preimages of nested sheeted opens. -/
theorem eq_zero_of_sheeted_left [T2Space X] (hfin : ∀ z, (⇑Ψ ⁻¹' {z}).Finite) {T : Set ℂ}
    (hT : IsSheeted (⇑Ψ) T) (hTS : T ⊆ S) {U A B : Opens X}
    (hA : (A : Set X) = Ψ ⁻¹' S) (hAB : ((A ⊓ B : Opens X) : Set X) = Ψ ⁻¹' T)
    (hAU : A ≤ U) (hBU : B ≤ U) (hU : U ≤ A ⊔ B) (n : ℕ) (c : H I (n + 1) U)
    (hc : res I (n + 1) hBU c = 0) : c = 0 :=
  eq_zero_of_le_sup I hAU hBU hU n c
    (sheeted_eq_zero I hS hfin hA n _) hc
    (sheeted_res_surjective I hS hfin hT hTS hA hAB inf_le_left n)

end Sheeted

end Langlands.Cohomology.PlaneBranchedCover
