import Langlands.Representation.RealReductive.CompactCentreTemperedProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.UnitaryGlobalizationStatement

/-!
# Restriction to `⁰G` and the Harish-Chandra module of a unitary representation
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)

include hR in
/-- If `A_G` acts by scalars, an irreducible representation of `G` stays irreducible on `⁰G`:
`G = ⁰G A_G`, so a closed `⁰G`-stable subspace is `G`-stable. -/
theorem isIrreducible_restrict_zeroGroup (π : HilbertRepresentation.{v, w} G)
    (hirr : π.IsIrreducible) (c : R.splitComponent → ℂ)
    (hscal : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = c a • x) :
    (π.restrict R.zeroGroup).IsIrreducible := by
  refine ⟨hirr.1, fun W hW hinv => hirr.2 W hW fun g x hx => ?_⟩
  rw [← R.zeroProjection_mul_splitProjection hR g, map_mul]
  change π.action _ (π.action _ x) ∈ W
  rw [hscal]
  exact hinv (R.zeroProjection hR g) _ (W.smul_mem _ hx)

/-- A representation unitary on `⁰G` restricts to a unitary representation of `⁰G`. -/
theorem isUnitary_restrict_zeroGroup (π : HilbertRepresentation.{v, w} G)
    (hU : IsUnitaryOnZeroGroup R π) : (π.restrict R.zeroGroup).IsUnitary :=
  fun g x y => hU g x y

/-- The inclusion of the maximal compact subgroup of `⁰G` into that of `G`. -/
def zeroMaximalCompactHom : (R.zeroReductive hR).maximalCompact →* R.maximalCompact where
  toFun k := ⟨((k : R.zeroGroup) : G), Subgroup.mem_subgroupOf.mp (by
    rw [← R.zeroReductive_maximalCompact hR]
    exact k.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_zeroMaximalCompactHom : Continuous (R.zeroMaximalCompactHom hR) :=
  ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

/-- Admissibility of the restriction to `⁰G` gives admissibility on `G`: an intertwiner from a
representation `τ` of `K` is an intertwiner from `τ` composed with `K₀ → K`. -/
theorem isAdmissible_of_isAdmissible_restrict (π : HilbertRepresentation.{v, w} G)
    (h : Archimedean.IsAdmissible (π.restrict R.zeroGroup).action (R.zeroReductive hR).maximalCompact) :
    Archimedean.IsAdmissible π.action R.maximalCompact := by
  intro d τ hτ
  have hfin : FiniteDimensional ℂ (intertwiners (π.restrict R.zeroGroup).action
      (R.zeroReductive hR).maximalCompact d (τ.comp (R.zeroMaximalCompactHom hR))) :=
    h d _ (hτ.comp (R.continuous_zeroMaximalCompactHom hR))
  have hle : intertwiners π.action R.maximalCompact d τ ≤
      intertwiners (π.restrict R.zeroGroup).action (R.zeroReductive hR).maximalCompact d
        (τ.comp (R.zeroMaximalCompactHom hR)) :=
    fun T hT k x => hT (R.zeroMaximalCompactHom hR k) x
  exact @Submodule.finiteDimensional_of_le ℂ _ _ _ _ _ _ hfin hle

include hR in
/-- An irreducible representation of `G` on which `A_G` acts by scalars and which is unitary
on `⁰G` is admissible. -/
theorem isAdmissible_of_isIrreducible_of_scalar (π : HilbertRepresentation.{v, w} G)
    (hirr : π.IsIrreducible) (hU : IsUnitaryOnZeroGroup R π) (c : R.splitComponent → ℂ)
    (hscal : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = c a • x) :
    Archimedean.IsAdmissible π.action R.maximalCompact :=
  R.isAdmissible_of_isAdmissible_restrict hR π
    ((R.zeroReductive hR).isAdmissible_of_isIrreducible_isUnitary (π.restrict R.zeroGroup)
      (R.isIrreducible_restrict_zeroGroup hR π hirr c hscal)
      (R.isUnitary_restrict_zeroGroup π hU))

end RealReductiveGroup

omit [IsTopologicalGroup G] in
/-- A representation of `K` on a subspace of an admissible representation, by the restricted
operators, is an admissible `(𝔤, K)`-module representation. -/
theorem isAdmissibleGKModule_of_submodule_of_isAdmissibleLC
    {π : FrechetRepresentation.{v, w} G} {K : Subgroup G} {F : Submodule ℂ π.Space}
    (ρ : Representation ℂ K F)
    (hρ : ∀ (k : K) (x : F), (ρ k x : π.Space) = π.action (k : G) x)
    (hadm : IsAdmissibleLC π.action K) : IsAdmissibleGKModule ρ := by
  intro d τ hτ
  let ρ₀ := π.linearRepresentation.comp K.subtype
  let P := gkIntertwiners ρ d τ
  let Q := gkIntertwiners ρ₀ d τ
  have : FiniteDimensional ℂ Q := hadm d τ hτ
  let j : P →ₗ[ℂ] Q :=
    LinearMap.codRestrict Q ((LinearMap.llcomp ℂ _ _ _ F.subtype).comp P.subtype) fun f => by
      intro k x
      change (f.val (τ k *ᵥ x) : π.Space) = π.action (k : G) (f.val x)
      rw [f.prop k x, hρ]
  refine FiniteDimensional.of_injective j fun f g h => ?_
  exact Subtype.ext (LinearMap.ext fun x =>
    Subtype.val_injective (congrArg (fun q : Q => q.val x) h))

section Skew

variable {R : RealReductiveGroup 𝔸 G} {H : HilbertRepresentation.{v, w} G}

/-- A derivative `dπ(Y) v = v'` in the sense of `HasLieDerivativeFrechet` is the derivative at
`0` of the curve `t ↦ H(exp (t • Y)) v`. -/
theorem hasDerivAt_action_exp_zero {Y : R.lieAlgebra} {v v' : H.Space}
    (h : HasLieDerivativeFrechet R H.toFrechet Y v v') :
    HasDerivAt (fun t : ℝ => H.action (R.exp (t • Y)) v) v' 0 := by
  refine hasDerivAt_iff_tendsto_slope_zero.mpr (Tendsto.congr (fun t => ?_) h)
  simp only [zero_add, zero_smul, RealReductiveGroup.exp_zero, map_one]
  rfl

/-- **Infinitesimal unitarity.** For a unitary Hilbert representation and derivatives
`dπ(Y) v = v'`, `dπ(Y) w = w'`, `⟪v', w⟫ + ⟪v, w'⟫ = 0`: differentiate
`⟪H(exp (t • Y)) v, H(exp (t • Y)) w⟫ = ⟪v, w⟫` at `t = 0`. -/
theorem inner_add_inner_eq_zero_of_hasLieDerivativeFrechet (hU : H.IsUnitary)
    {Y : R.lieAlgebra} {v v' w w' : H.Space} (hv : HasLieDerivativeFrechet R H.toFrechet Y v v')
    (hw : HasLieDerivativeFrechet R H.toFrechet Y w w') : ⟪v', w⟫_ℂ + ⟪v, w'⟫_ℂ = 0 := by
  have hd := (hasDerivAt_action_exp_zero hv).inner ℂ (hasDerivAt_action_exp_zero hw)
  have hconst : (fun t : ℝ => ⟪H.action (R.exp (t • Y)) v, H.action (R.exp (t • Y)) w⟫_ℂ) =
      fun _ => ⟪v, w⟫_ℂ := by
    funext t
    exact hU _ _ _
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) ⟪v, w⟫_ℂ)
  simp only [zero_smul, RealReductiveGroup.exp_zero, map_one] at h0
  rw [add_comm]
  exact h0

end Skew

section GKModule

variable {K : Type*} [Group K] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An irreducible `(𝔤, K)`-module is finitely generated, by any nonzero vector. -/
theorem isFinitelyGeneratedGKModule_of_isIrreducibleGKModule {ρ : Representation ℂ K V}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (h : IsIrreducibleGKModule ρ π) :
    IsFinitelyGeneratedGKModule ρ π := by
  have : Nontrivial V := h.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨{v}, Set.finite_singleton v, fun W hsub hK hL => ?_⟩
  rcases h.2 W hK hL with hW | hW
  · exact absurd ((Submodule.mem_bot ℂ).1 (hW ▸ hsub (Set.mem_singleton v))) hv
  · exact hW

end GKModule

section HilbertHarishChandraModule

variable (R : RealReductiveGroup 𝔸 G) (H : HilbertRepresentation.{v, w} G)

/-- The inclusion of the Harish-Chandra space of `H` into the Hilbert space of `H`. -/
def hcSubtype : harishChandraSpace R H.toFrechet →ₗ[ℂ] H.Space :=
  (harishChandraSpace R H.toFrechet).subtype

theorem hcSubtype_apply (x : harishChandraSpace R H.toFrechet) :
    hcSubtype R H x = (x : H.toFrechet.Space) :=
  rfl

theorem hcSubtype_injective : Function.Injective (hcSubtype R H) :=
  Subtype.val_injective

variable {R H}

/-- The inner product of a unitary Hilbert representation, restricted to its Harish-Chandra
space, is a positive definite form invariant under any `K`-action that agrees with `H`. -/
def hilbertForm (hU : H.IsUnitary)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R H.toFrechet)}
    (hρ : ∀ (k : R.maximalCompact) (x : harishChandraSpace R H.toFrechet),
      (ρ k x : H.toFrechet.Space) = H.toFrechet.action (k : G) x) :
    Langlands.InvariantPositiveForm ρ where
  inner x y := ⟪hcSubtype R H x, hcSubtype R H y⟫_ℂ
  conj_inner_symm x y := inner_conj_symm _ _
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by
    change ⟪hcSubtype R H (x + y), hcSubtype R H z⟫_ℂ = _
    rw [map_add, inner_add_left]
  smul_left x y c := by
    change ⟪hcSubtype R H (c • x), hcSubtype R H y⟫_ℂ = _
    rw [map_smul, inner_smul_left]
  definite x hx := hcSubtype_injective R H <| by
    rw [map_zero]
    exact inner_self_eq_zero.mp hx
  invariant k x y := by
    change ⟪hcSubtype R H (ρ k x), hcSubtype R H (ρ k y)⟫_ℂ = ⟪hcSubtype R H x, hcSubtype R H y⟫_ℂ
    rw [hcSubtype_apply, hcSubtype_apply, hρ, hρ]
    exact hU _ _ _

theorem hilbertForm_inner (hU : H.IsUnitary)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R H.toFrechet)}
    (hρ : ∀ (k : R.maximalCompact) (x : harishChandraSpace R H.toFrechet),
      (ρ k x : H.toFrechet.Space) = H.toFrechet.action (k : G) x)
    (x y : harishChandraSpace R H.toFrechet) :
    (hilbertForm hU hρ).inner x y = ⟪hcSubtype R H x, hcSubtype R H y⟫_ℂ :=
  rfl

variable {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R H.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R H.toFrechet)}

/-- The operators `dπ(1 ⊗ Y)` of the Harish-Chandra module of a unitary representation are
skew for its inner product. -/
theorem hilbertForm_skew (hU : H.IsUnitary) (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dπ)
    (Y : R.lieAlgebra) (x y : harishChandraSpace R H.toFrechet) :
    (hilbertForm hU hHC.1).inner (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y +
      (hilbertForm hU hHC.1).inner x (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0 :=
  inner_add_inner_eq_zero_of_hasLieDerivativeFrechet hU
    (RealReductiveGroup.hasLieDerivativeFrechet_dπ hHC Y x)
    (RealReductiveGroup.hasLieDerivativeFrechet_dπ hHC Y y)

/-- The Harish-Chandra module of an admissible Hilbert representation is admissible. -/
theorem isAdmissibleGKModule_of_isHarishChandraModuleOf
    (hadm : Archimedean.IsAdmissible H.action R.maximalCompact)
    (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dπ) : IsAdmissibleGKModule ρ :=
  isAdmissibleGKModule_of_submodule_of_isAdmissibleLC ρ hHC.1 hadm

/-- The Harish-Chandra module of an irreducible admissible Hilbert representation is
irreducible. -/
theorem isIrreducibleGKModule_of_isHarishChandraModuleOf
    (hadm : Archimedean.IsAdmissible H.action R.maximalCompact) (hirr : H.IsIrreducible)
    (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dπ) : IsIrreducibleGKModule ρ dπ :=
  (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (R := R) (π := H.toFrechet) hadm
    hHC).1 hirr

end HilbertHarishChandraModule

end Langlands.RealReductive
