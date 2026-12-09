import Langlands.Algebra.SimpleModuleIsolatedTrace
import Langlands.Shimura.LevelHeckeIsolatingElement

/-! # Isolating Hecke elements across an extension of coefficients

Let `B` be a finite-dimensional module over the algebraic level Hecke algebra `H` of a compact
open subgroup `K` over a field `k`, and `N` a module over the Hecke algebra `H_M` over an
extension field `M`, with a Hecke-compatible isomorphism `M ⊗_k B ≃ N`.

* `LevelHecke.smul_eq_zero_of_isolated_baseChange`: if `x ∈ H` acts on `N` (through `H → H_M`)
  by zero on every simple `H_M`-submodule not isomorphic to `P_M`, then `x` kills every simple
  `H`-submodule of `B` not isomorphic to `P`, where `P` is a simple `H`-module of finite
  dimension with a compatible model `M ⊗_k P ≃ P_M`.
* `LevelHecke.trace_changeCoefficientRing`: the trace of `x` on `N` is the image of its trace
  on `B`.
* `LevelHecke.trace_changeCoefficientRing_eq_mul_finrank`: for `P = π^K` with `π` admissible
  and absolutely irreducible over a field of characteristic zero and `B` semisimple, if `x`
  acts on `N` by zero on every simple submodule not isomorphic to `π_M^K` and has trace `c` on
  `π^K`, then its trace on `N` is `c · dim_M Hom_{H_M}(π_M^K, N)`.

See `LevelHeckeIsolationTransfer.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Cohomology (baseChangeRepresentation)
open Langlands.Algebra.SplitCyclicModule (postcompose)
open scoped TensorProduct

namespace Langlands.Shimura.LevelHecke

variable {k G : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : CompactOpenLevel G) {M : Type*} [Field M] [Algebra k M]
  {B : Type*} [AddCommGroup B] [Module k B] [Module (LevelHeckeAlgebra k K.subgroup) B]
  [IsScalarTower k (LevelHeckeAlgebra k K.subgroup) B]
  {N : Type*} [AddCommGroup N] [Module M N] [Module (LevelHeckeAlgebra M K.subgroup) N]
  [IsScalarTower M (LevelHeckeAlgebra M K.subgroup) N]
  (e : M ⊗[k] B ≃ₗ[M] N)
  (he : ∀ (a : LevelHeckeAlgebra k K.subgroup) (t : M ⊗[k] B),
    e ((DistribSMul.toLinearMap k B a).baseChange M t) =
      changeCoefficientRing K.subgroup (algebraMap k M) a • e t)

set_option hygiene false in
local notation "H" => LevelHeckeAlgebra k K.subgroup
set_option hygiene false in
local notation "H[" R "]" => LevelHeckeAlgebra R K.subgroup
set_option hygiene false in
local notation "chg" => changeCoefficientRing K.subgroup (algebraMap k M)

/-! ## The scalar extension of a Hecke submodule -/

section Submodule

variable (σ : Submodule H B)

/-- The `M`-linear map `M ⊗_k σ → N` induced by the inclusion of a Hecke submodule `σ ⊆ B`. -/
def baseChangeInclusion : M ⊗[k] σ →ₗ[M] N :=
  e.toLinearMap ∘ₗ (σ.subtype.restrictScalars k).baseChange M

omit [IsTopologicalGroup G] [IsScalarTower M (LevelHeckeAlgebra M K.subgroup) N] in
include he in
/-- The map `M ⊗_k σ → N` intertwines the extended action of `a ∈ H` with the action of its
image in `H_M`. -/
theorem changeCoefficientRing_smul_baseChangeInclusion (a : H) (t : M ⊗[k] σ) :
    chg a • (baseChangeInclusion K e σ t : N) =
      baseChangeInclusion K e σ ((DistribSMul.toLinearMap k σ a).baseChange M t) := by
  rw [baseChangeInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe, ← he,
    LinearMap.comp_apply, LinearEquiv.coe_coe, ← LinearMap.comp_apply
      ((DistribSMul.toLinearMap k B a).baseChange M), ← LinearMap.baseChange_comp,
    ← LinearMap.comp_apply ((σ.subtype.restrictScalars k).baseChange M),
    ← LinearMap.baseChange_comp]
  rfl

include he in
/-- The image `σ_M` of `M ⊗_k σ` in `N`, a Hecke submodule over `M`. -/
def baseChangeSubmodule : Submodule H[M] N where
  carrier := Set.range (baseChangeInclusion K e σ)
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, map_add _ s t⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨t, rfl⟩
    have hr : r ∈ Submodule.span M (Set.range chg) := by
      rw [span_range_changeCoefficientRing (algebraMap k M) K]
      exact Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨a, rfl⟩ := hr
      exact ⟨_, (changeCoefficientRing_smul_baseChangeInclusion K e he σ a t).symm⟩
    | zero => exact ⟨0, (map_zero _).trans (zero_smul _ _).symm⟩
    | add r r' _ _ hr hr' =>
      obtain ⟨s, hs⟩ := hr
      obtain ⟨s', hs'⟩ := hr'
      exact ⟨s + s', by rw [map_add, hs, hs', add_smul]⟩
    | smul m r _ hr =>
      obtain ⟨s, hs⟩ := hr
      exact ⟨m • s, by rw [map_smul, hs, smul_assoc]⟩

theorem mem_baseChangeSubmodule {v : N} :
    v ∈ baseChangeSubmodule K e he σ ↔ ∃ t, baseChangeInclusion K e σ t = v :=
  Iff.rfl

omit [IsTopologicalGroup G] [Module (LevelHeckeAlgebra M K.subgroup) N]
  [IsScalarTower M (LevelHeckeAlgebra M K.subgroup) N] in
/-- The map `M ⊗_k σ → N` is injective. -/
theorem baseChangeInclusion_injective : Function.Injective (baseChangeInclusion K e σ) := by
  refine (LinearEquiv.injective e).comp ?_
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

/-- The isomorphism `M ⊗_k σ ≃ σ_M`. -/
def baseChangeSubmoduleEquiv : M ⊗[k] σ ≃ₗ[M] baseChangeSubmodule K e he σ :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict ((baseChangeSubmodule K e he σ).restrictScalars M)
      (baseChangeInclusion K e σ) fun t => ⟨t, rfl⟩)
    ⟨fun _ _ hst => baseChangeInclusion_injective K e σ (congrArg Subtype.val hst),
      fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩

theorem coe_baseChangeSubmoduleEquiv (t : M ⊗[k] σ) :
    (baseChangeSubmoduleEquiv K e he σ t : N) = baseChangeInclusion K e σ t :=
  rfl

/-- The isomorphism `M ⊗_k σ ≃ σ_M` intertwines the double-coset operators. -/
theorem baseChangeSubmoduleEquiv_doubleCoset (g : G) (t : M ⊗[k] σ) :
    baseChangeSubmoduleEquiv K e he σ ((doubleCosetOperator k K σ g).baseChange M t) =
      (doubleCoset K g : H[M]) • (baseChangeSubmoduleEquiv K e he σ t :
        baseChangeSubmodule K e he σ) := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_baseChangeSubmoduleEquiv, coe_baseChangeSubmoduleEquiv,
    ← changeCoefficientRing_doubleCoset (algebraMap k M) K g,
    changeCoefficientRing_smul_baseChangeInclusion K e he σ]
  rfl

end Submodule

/-! ## Transfer of isolation -/

section Isolation

variable (P : Type*) [AddCommGroup P] [Module k P] [Module H P] [IsScalarTower k H P]
  [Module.Finite k P] [IsSimpleModule H P]
  {PM : Type*} [AddCommGroup PM] [Module M PM] [Module H[M] PM] [IsScalarTower M H[M] PM]
  (eP : M ⊗[k] P ≃ₗ[M] PM)
  (hP : ∀ g x, eP ((doubleCosetOperator k K P g).baseChange M x) =
    (doubleCoset K g : H[M]) • eP x)

include eP hP in
/-- If a simple submodule `σ ⊆ B` is not isomorphic to `P`, no simple submodule of `σ_M` is
isomorphic to `P_M`: a nonzero Hecke map `P_M → σ_M` would descend to a nonzero Hecke map
`P → σ` (`nontrivial_heckeHom_iff_of_baseChange`), an isomorphism of simple modules. -/
theorem isEmpty_equiv_map_of_isEmpty (σ : Submodule H B) [IsSimpleModule H σ]
    (hσ : IsEmpty (P ≃ₗ[H] σ)) (A : Submodule H[M] (baseChangeSubmodule K e he σ)) :
    IsEmpty (PM ≃ₗ[H[M]] A) := by
  refine ⟨fun ε => ?_⟩
  have hPM : Nontrivial PM := by
    have : Nontrivial (M ⊗[k] P) :=
      (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k M).mpr
        (IsSimpleModule.nontrivial H P)
    exact eP.injective.nontrivial
  let ψ : PM →ₗ[H[M]] baseChangeSubmodule K e he σ := A.subtype ∘ₗ ε.toLinearMap
  have hψ : ψ ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_ne (0 : PM)
    intro h0
    apply hu
    apply ε.injective
    apply Subtype.ext
    have := LinearMap.congr_fun h0 u
    rw [map_zero]
    exact this
  have hnt : Nontrivial (PM →ₗ[H[M]] baseChangeSubmodule K e he σ) := ⟨⟨ψ, 0, hψ⟩⟩
  have hnt' : Nontrivial (P →ₗ[H] σ) :=
    (nontrivial_heckeHom_iff_of_baseChange K eP (baseChangeSubmoduleEquiv K e he σ) hP
      (baseChangeSubmoduleEquiv_doubleCoset K e he σ)).mp hnt
  obtain ⟨ψ₀, hψ₀⟩ := exists_ne (0 : P →ₗ[H] σ)
  exact hσ.false (LinearEquiv.ofBijective ψ₀ (LinearMap.bijective_of_ne_zero hψ₀))

variable [Module.Finite k B]

include e he eP hP in
/-- **Transfer of isolation to the model.** Let `x ∈ H` act on `N`, through
`changeCoefficientRing`, by zero on every simple `H_M`-submodule not isomorphic to `P_M`.
Then `x` kills every simple `H`-submodule `σ ⊆ B` not isomorphic to `P`.

Take a simple submodule `S` of `σ_M ≅ M ⊗_k σ`; it is not isomorphic to `P_M`, so `x` lies in
the two-sided ideal of `a ∈ H` whose image kills `S`. This ideal contains the annihilator of
`σ` and not `1`, so it kills `σ` (`Langlands.Algebra.SimpleModuleIsolation.smul_eq_zero_of_mem`). -/
theorem smul_eq_zero_of_isolated_baseChange (x : H)
    (hx : ∀ S : Submodule H[M] N, IsSimpleModule H[M] S → IsEmpty (PM ≃ₗ[H[M]] S) →
      ∀ v ∈ S, chg x • v = 0)
    (σ : Submodule H B) [IsSimpleModule H σ] (hσ : IsEmpty (P ≃ₗ[H] σ)) :
    ∀ v ∈ σ, x • v = 0 := by
  let σM := baseChangeSubmodule K e he σ
  have : Module.Finite k σ :=
    Module.Finite.of_injective (σ.subtype.restrictScalars k) Subtype.val_injective
  have : Module.Finite M σM := Module.Finite.equiv (baseChangeSubmoduleEquiv K e he σ)
  have : IsArtinian H[M] σM := isArtinian_of_tower M inferInstance
  have : Nontrivial σM := by
    have : Nontrivial (M ⊗[k] σ) :=
      (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k M).mpr
        (IsSimpleModule.nontrivial H σ)
    exact (baseChangeSubmoduleEquiv K e he σ).injective.nontrivial
  -- a simple submodule `A` of `σ_M`
  obtain ⟨A, hA, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule H[M] σM)).resolve_left
    top_ne_bot
  have : IsSimpleModule H[M] A := isSimpleModule_iff_isAtom.mpr hA
  let S : Submodule H[M] N := A.map σM.subtype
  let eA : A ≃ₗ[H[M]] S := Submodule.equivMapOfInjective σM.subtype Subtype.val_injective A
  have : IsSimpleModule H[M] S := IsSimpleModule.congr eA.symm
  have hS : IsEmpty (PM ≃ₗ[H[M]] S) :=
    ⟨fun ε => (isEmpty_equiv_map_of_isEmpty K e he P eP hP σ hσ A).false (ε.trans eA.symm)⟩
  have hSσ : ∀ v ∈ S, v ∈ σM := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  -- the ideal of elements whose image kills `S`
  let I : TwoSidedIdeal H := TwoSidedIdeal.mk' {a | ∀ v ∈ S, chg a • v = 0}
    (fun v _ => by rw [map_zero, zero_smul])
    (fun {a b} ha hb v hv => by rw [map_add, add_smul, ha v hv, hb v hv, add_zero])
    (fun {a} ha v hv => by rw [map_neg, neg_smul, ha v hv, neg_zero])
    (fun {a b} hb v hv => by rw [map_mul, mul_smul, hb v hv, smul_zero])
    (fun {a b} ha v hv => by rw [map_mul, mul_smul]; exact ha _ (S.smul_mem _ hv))
  have hmem : ∀ a, a ∈ I ↔ ∀ v ∈ S, chg a • v = 0 := fun a =>
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hann : ∀ a : H, (∀ v : σ, a • v = 0) → a ∈ I := by
    intro a ha
    rw [hmem]
    intro v hv
    obtain ⟨t, ht⟩ := (mem_baseChangeSubmodule K e he σ).mp (hSσ v hv)
    rw [← ht, changeCoefficientRing_smul_baseChangeInclusion K e he σ a t]
    have h0 : DistribSMul.toLinearMap k σ a = 0 := LinearMap.ext fun w => ha w
    rw [h0, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
  have hone : (1 : H) ∉ I := by
    rw [hmem]
    intro h1
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((isSimpleModule_iff_isAtom (R := H[M]) (m := S)).mp inferInstance).1
    have := h1 v hv
    rw [map_one, one_smul] at this
    exact hv0 this
  have hxI : x ∈ I := (hmem x).mpr (hx S inferInstance hS)
  intro v hv
  have h := Langlands.Algebra.SimpleModuleIsolation.smul_eq_zero_of_mem (k := k) (σ := σ) I
    hann hone x hxI ⟨v, hv⟩
  exact congrArg Subtype.val h

end Isolation

/-! ## Traces -/

section Trace

variable [Module.Finite k B]

omit [IsTopologicalGroup G] in
include he in
/-- The trace of the image of `a ∈ H` on `N ≅ M ⊗_k B` is the image of the trace of `a` on
`B`. -/
theorem trace_changeCoefficientRing (a : H) :
    LinearMap.trace M N (DistribSMul.toLinearMap M N (chg a)) =
      algebraMap k M (LinearMap.trace k B (DistribSMul.toLinearMap k B a)) := by
  rw [← LinearMap.trace_baseChange, ← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun v => ?_
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply]
  rfl

variable [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] (π : Representation k G V)

/-- The `K`-fixed vectors of an admissible representation, irreducible over `k̄`, with a
nonzero `K`-fixed vector, are a simple module over the Hecke algebra over `k`. -/
theorem isSimpleModule_fixedVectors_of_absolute (hadm : IsAdmissible π)
    (hirr : Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) π))
    (hfix : fixedVectors π K.subgroup ≠ ⊥) :
    IsSimpleModule H (fixedVectors π K.subgroup) := by
  have : Module.Finite k (fixedVectors π K.subgroup) := hadm.2 K.openSubgroup
  have hsurj := surjective_hecke_action_of_absolute K π hadm.1 hirr hfix
  have : Nontrivial (fixedVectors π K.subgroup) := Submodule.nontrivial_iff_ne_bot.mpr hfix
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, fun w hw x => ?_⟩
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hw
  obtain ⟨a, ha⟩ := hsurj (l.smulRight x)
  refine ⟨a, ?_⟩
  have h := LinearMap.congr_fun ha w
  rw [LinearMap.smulRight_apply, hl, one_smul] at h
  exact h

variable [IsSemisimpleModule H B]

include he in
/-- **Trace of an isolated Hecke element through a semisimple model.** Let `π` be an admissible
representation of `G` over a field `k` of characteristic zero, irreducible over `k̄`, with a
nonzero `K`-fixed vector, and let `B` be a finite-dimensional semisimple Hecke module with a
Hecke-compatible model `M ⊗_k B ≃ N`. If `x ∈ H` has trace `c` on `π^K` and its image kills
every simple Hecke submodule of `N` not isomorphic to `π_M^K`, then
`tr(x | N) = c · dim_M Hom_{H_M}(π_M^K, N)`.

The isolating element `h₀` of `isolatingLevelHeckeElement` has trace `1` on `π^K`, kills the
same submodules, and `tr(h₀ | N) = dim_M Hom_{H_M}(π_M^K, N)`. Both `x` and `h₀` kill every
simple submodule of `B` not isomorphic to `π^K` (`smul_eq_zero_of_isolated_baseChange`), so
`tr(x | B) = c · tr(h₀ | B)` (`Langlands.Algebra.SimpleModuleIsolation.trace_eq_mul_trace_of_isolated`). -/
theorem trace_changeCoefficientRing_eq_mul_finrank (hadm : IsAdmissible π)
    (hirr : Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) π))
    (hfix : fixedVectors π K.subgroup ≠ ⊥) (x : H) (c : k)
    (hxP : LinearMap.trace k (fixedVectors π K.subgroup)
      (DistribSMul.toLinearMap k (fixedVectors π K.subgroup) x) = c)
    (hx : ∀ S : Submodule H[M] N, IsSimpleModule H[M] S →
      IsEmpty (fixedVectors (baseChangeRepresentation M π) K.subgroup ≃ₗ[H[M]] S) →
      ∀ v ∈ S, chg x • v = 0) :
    LinearMap.trace M N (DistribSMul.toLinearMap M N (chg x)) =
      algebraMap k M c *
        Module.finrank M (fixedVectors (baseChangeRepresentation M π) K.subgroup →ₗ[H[M]] N) := by
  have : Module.Finite k (fixedVectors π K.subgroup) := hadm.2 K.openSubgroup
  have : IsSimpleModule H (fixedVectors π K.subgroup) :=
    isSimpleModule_fixedVectors_of_absolute K π hadm hirr hfix
  obtain ⟨h₀, htr, hiso⟩ := isolatingLevelHeckeElement K π (fun _ : Unit => B) hadm hirr hfix
    (fun _ => inferInstance) (fun _ => inferInstance)
  obtain ⟨⟨hfinHom, htrace⟩, hkill⟩ := hiso M () N e he
  have hkill' : ∀ S : Submodule H[M] N, IsSimpleModule H[M] S →
      IsEmpty (fixedVectors (baseChangeRepresentation M π) K.subgroup ≃ₗ[H[M]] S) →
      ∀ v ∈ S, chg h₀ • v = 0 := by
    intro S hS hE v hv
    have : Nontrivial S := IsSimpleModule.nontrivial H[M] S
    have hne : S.subtype ≠ 0 := by
      obtain ⟨w, hw⟩ := exists_ne (0 : S)
      intro h0
      exact hw (Subtype.ext (LinearMap.congr_fun h0 w))
    exact congrArg Subtype.val (hkill S S.subtype hne hE ⟨v, hv⟩)
  let eP := fixedVectorsBaseChangeEquiv M π hadm.1 K.subgroup
  have hP := fixedVectorsBaseChangeEquiv_doubleCoset M π hadm.1 K
  have hB : LinearMap.trace k B (DistribSMul.toLinearMap k B x) =
      c * LinearMap.trace k B (DistribSMul.toLinearMap k B h₀) := by
    refine Langlands.Algebra.SimpleModuleIsolation.trace_eq_mul_trace_of_isolated
      (P := fixedVectors π K.subgroup)
      x h₀ c (by rw [hxP, htr, mul_one]) fun σ hσ hE v hv => ⟨?_, ?_⟩
    · exact smul_eq_zero_of_isolated_baseChange K e he _
        (PM := fixedVectors (baseChangeRepresentation M π) K.subgroup) eP hP x hx σ hE v hv
    · exact smul_eq_zero_of_isolated_baseChange K e he _
        (PM := fixedVectors (baseChangeRepresentation M π) K.subgroup) eP hP h₀ hkill' σ hE v hv
  have hid := htrace LinearMap.id
  have hpost : postcompose (k := M)
      (P := fixedVectors (baseChangeRepresentation M π) K.subgroup)
      (LinearMap.id : N →ₗ[H[M]] N) = LinearMap.id :=
    LinearMap.ext fun φ => LinearMap.id_comp φ
  rw [hpost, LinearMap.trace_id] at hid
  rw [trace_changeCoefficientRing K e he, hB, map_mul, ← trace_changeCoefficientRing K e he, ← hid]
  rfl

include he in
/-- **Isolating element times a scalar operator.** In the setting of
`trace_changeCoefficientRing_eq_mul_finrank`, let `x ∈ H` have trace `1` on `π^K` and let its
image kill every simple Hecke submodule of `N` not isomorphic to `π_M^K`, and let `y ∈ H` act
on `π^K` as the scalar `c`. Then `tr(xy | N) = c · dim_M Hom_{H_M}(π_M^K, N)`.

The product `xy` acts on `π^K` as `c · x`, so has trace `c`. Its image kills every simple
submodule of `N` that the image of `x` kills, because the image of `y` preserves that
submodule. -/
theorem trace_changeCoefficientRing_mul_eq_mul_finrank (hadm : IsAdmissible π)
    (hirr : Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) π))
    (hfix : fixedVectors π K.subgroup ≠ ⊥) (x y : H) (c : k)
    (hxP : LinearMap.trace k (fixedVectors π K.subgroup)
      (DistribSMul.toLinearMap k (fixedVectors π K.subgroup) x) = 1)
    (hy : ∀ v : fixedVectors π K.subgroup, y • v = c • v)
    (hx : ∀ S : Submodule H[M] N, IsSimpleModule H[M] S →
      IsEmpty (fixedVectors (baseChangeRepresentation M π) K.subgroup ≃ₗ[H[M]] S) →
      ∀ v ∈ S, chg x • v = 0) :
    LinearMap.trace M N (DistribSMul.toLinearMap M N (chg (x * y))) =
      algebraMap k M c *
        Module.finrank M (fixedVectors (baseChangeRepresentation M π) K.subgroup →ₗ[H[M]] N) := by
  refine trace_changeCoefficientRing_eq_mul_finrank K e he π hadm hirr hfix (x * y) c ?_ ?_
  · have hxy : DistribSMul.toLinearMap k (fixedVectors π K.subgroup) (x * y) =
        c • DistribSMul.toLinearMap k (fixedVectors π K.subgroup) x := by
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.smul_apply, DistribSMul.toLinearMap_apply, DistribSMul.toLinearMap_apply,
        mul_smul, hy v]
      exact (DistribSMul.toLinearMap k (fixedVectors π K.subgroup) x).map_smul c v
    rw [hxy, map_smul, hxP, smul_eq_mul, mul_one]
  · intro S hS hE v hv
    rw [map_mul, mul_smul]
    exact hx S hS hE _ (S.smul_mem _ hv)

end Trace

end Langlands.Shimura.LevelHecke
