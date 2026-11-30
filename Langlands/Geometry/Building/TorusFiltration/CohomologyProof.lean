import Langlands.Geometry.Building.TorusFiltration.GaloisStatements
import Langlands.Geometry.Building.TorusFiltration.Lie
import Langlands.Geometry.Building.TorusFiltration.ConnectedModelProof
import Langlands.Geometry.Building.TorusFiltration.OrderProof
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent
import Langlands.GroupScheme.LocalUnramifiedLevelPoints
import Langlands.Galois.Local.SeparableUnramifiedFrobenius
import Langlands.GaloisCohomology.Field.AdditiveHilbert90
import Langlands.Cohomology.CyclicCompleteFiltration
import Langlands.Geometry.Building.TorusFiltration.GaloisStability

/-! # Cohomology of the minimal congruent filtration of a torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped ValuativeRel NNReal CategoryTheory.MonObj
open Langlands.LocalGalois.Separable Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.ProfiniteCohomology

namespace Langlands.Geometry.Building

namespace MinimalCongruentCohomology

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  [IsAffine (torusUnramifiedBaseChange F T).X.left] (hT : IsTorus T.toGrp)

local notation "K" => inertiaFixedField F
local notation "Γ" => (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
local notation "Tₖ" => torusUnramifiedBaseChange F T
local notation "P" => minimalCongruentPoints F Tₖ (IsTorus.baseChange hT)

/-- A smooth model over `𝒪[F]` with connected special fibre whose unramified base change has
integral points `P s` and congruence subgroups `P (s + k)`. -/
structure DescendedModel (s : ℝ≥0) where
  /-- The model over `𝒪[F]`. -/
  M : IntegralModel 𝒪[F] F T.toGrp
  smooth : M.IsSmooth
  conn : ConnectedSpace
    ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] (ResidueField 𝒪[F]))).obj M.group).X.left
  points : M.baseChangeUnramified.integralPoints = P s
  congr : ∀ k : ℕ+, M.baseChangeUnramified.congruenceSubgroupAt k = P (s + (k : ℕ))

local instance cohomologyIntegerScalarTower :
    IsScalarTower 𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

set_option maxHeartbeats 800000 in
theorem nonempty_descendedModel (s : ℝ≥0) (h : MinimalCongruentGaloisStable F T hT s) :
    Nonempty (DescendedModel F T hT s) := by
  obtain ⟨N, hN, hconnN, hPts⟩ :=
    minimalCongruentConnectedModel F Tₖ (IsTorus.baseChange hT) s
  obtain ⟨M, hM, ⟨e⟩, -⟩ := exists_descendedMinimalCongruentModel F T hT s h N hN hPts
  have hpts : M.baseChangeUnramified.integralPoints = P s := e.integralPoints_eq.trans hPts
  have hsm : M.baseChangeUnramified.IsSmooth :=
    M.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) hM
  have hconn := M.hasConnectedSpecialFibre_of_unramified_iso e
    (N.hasConnectedFibres_of_geometricallyConnected hconnN)
  exact ⟨⟨M, hM, hconn, hpts, fun k =>
    congruenceSubgroupAt_eq_minimalCongruentPoints F Tₖ (IsTorus.baseChange hT) s k hsm hpts⟩⟩

section Level

set_option synthInstance.maxHeartbeats 200000

variable (hstab : ∀ s, MinimalCongruentGaloisStable F T hT s) (r : ℝ≥0)
  (U : OpenNormalSubgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F))

/-- The finite-level module of `U`-invariants. -/
abbrev levelModule : Rep (ULift.{u} ℤ) (Γ ⧸ (U : Subgroup Γ)) :=
  (minimalCongruentGaloisModule F T hT r (hstab r)).quotientToInvariants (U : Subgroup Γ)

/-- The carrier of the finite-level module. -/
abbrev levelCarrier : Type u :=
  Representation.invariants
    ((minimalCongruentGaloisModule F T hT r (hstab r)).ρ.comp (U : Subgroup Γ).subtype)

instance levelCarrierAddCommGroup : AddCommGroup (levelCarrier F T hT hstab r U) :=
  Submodule.addCommGroup _

/-- The underlying points of invariants, as an additive map. -/
def ptHom : levelCarrier F T hT hstab r U →+ Additive (rationalPoints (Tₖ).toGrp) :=
  (MonoidHom.toAdditive (P r).subtype).comp
    (Representation.invariants
      ((minimalCongruentGaloisModule F T hT r (hstab r)).ρ.comp
        (U : Subgroup Γ).subtype)).subtype.toAddMonoidHom

/-- The point of `T(K)` underlying an invariant. -/
def pt (v : levelCarrier F T hT hstab r U) : rationalPoints (Tₖ).toGrp :=
  Additive.toMul (ptHom F T hT hstab r U v)

theorem pt_mem (v : levelCarrier F T hT hstab r U) : pt F T hT hstab r U v ∈ P r :=
  (Additive.toMul (v : minimalCongruentGaloisModule F T hT r (hstab r))).property

theorem pt_add (v w : levelCarrier F T hT hstab r U) :
    pt F T hT hstab r U (v + w) = pt F T hT hstab r U v * pt F T hT hstab r U w := by
  simp only [pt, map_add, toMul_add]

theorem pt_neg (v : levelCarrier F T hT hstab r U) :
    pt F T hT hstab r U (-v) = (pt F T hT hstab r U v)⁻¹ := by
  simp only [pt, map_neg, toMul_neg]

theorem pt_zero : pt F T hT hstab r U 0 = 1 := by
  simp only [pt, map_zero, toMul_zero]

theorem pt_sub (v w : levelCarrier F T hT hstab r U) :
    pt F T hT hstab r U (v - w) = pt F T hT hstab r U v * (pt F T hT hstab r U w)⁻¹ := by
  simp only [pt, map_sub, toMul_sub, div_eq_mul_inv]

theorem pt_injective : Function.Injective (pt F T hT hstab r U) := by
  intro v w h
  apply Subtype.val_injective
  apply Additive.toMul.injective
  exact Subtype.val_injective h

theorem pt_ρ (σ : Γ) (v : levelCarrier F T hT hstab r U) :
    pt F T hT hstab r U ((levelModule F T hT hstab r U).ρ (σ : Γ ⧸ (U : Subgroup Γ)) v) =
      rationalConjugate F K T.toGrp σ (pt F T hT hstab r U v) := rfl

theorem pt_fixed (v : levelCarrier F T hT hstab r U) (σ : Γ) (hσ : σ ∈ U) :
    rationalConjugate F K T.toGrp σ (pt F T hT hstab r U v) = pt F T hT hstab r U v := by
  have := congrArg (fun w => ((Additive.toMul w : P r) : rationalPoints (Tₖ).toGrp))
    (v.property ⟨σ, hσ⟩)
  exact this

/-- An invariant with prescribed underlying point. -/
def ofPoint (x : rationalPoints (Tₖ).toGrp) (hx : x ∈ P r)
    (hfix : ∀ σ ∈ U, rationalConjugate F K T.toGrp σ x = x) : levelCarrier F T hT hstab r U :=
  ⟨Additive.ofMul ⟨x, hx⟩, fun σ => by
    apply Additive.toMul.injective
    exact Subtype.ext (hfix σ σ.property)⟩

@[simp] theorem pt_ofPoint (x : rationalPoints (Tₖ).toGrp) (hx : x ∈ P r)
    (hfix : ∀ σ ∈ U, rationalConjugate F K T.toGrp σ x = x) :
    pt F T hT hstab r U (ofPoint F T hT hstab r U x hx hfix) = x := rfl

/-- The filtration of the invariants by the deeper subgroups `P (r + n)`. -/
def filtration (n : ℕ) : Submodule (ULift.{u} ℤ) (levelCarrier F T hT hstab r U) :=
  { (Subgroup.toAddSubgroup (P (r + n))).comap (ptHom F T hT hstab r U) with
    smul_mem' := fun c v hv => by
      have h : c • v = c.down • v := rfl
      rw [h]
      exact AddSubgroup.zsmul_mem _ hv _ }

theorem mem_filtration (n : ℕ) (v : levelCarrier F T hT hstab r U) :
    v ∈ filtration F T hT hstab r U n ↔ pt F T hT hstab r U v ∈ P (r + n) := Iff.rfl

theorem filtration_stable (n : ℕ) (q : Γ ⧸ (U : Subgroup Γ)) :
    filtration F T hT hstab r U n ≤
      (filtration F T hT hstab r U n).comap ((levelModule F T hT hstab r U).ρ q) := by
  induction q using QuotientGroup.induction_on with
  | H σ =>
    intro v hv
    rw [Submodule.mem_comap, mem_filtration, pt_ρ]
    exact hstab (r + n) σ _ hv

theorem filtration_zero : filtration F T hT hstab r U 0 = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  rw [mem_filtration, Nat.cast_zero, add_zero]
  exact pt_mem F T hT hstab r U v

theorem filtration_separated (v : levelCarrier F T hT hstab r U)
    (hv : ∀ n, v ∈ filtration F T hT hstab r U n) : v = 0 := by
  obtain ⟨hanti, hbot, -⟩ := minimalCongruentOrder F Tₖ (IsTorus.baseChange hT)
  apply pt_injective F T hT hstab r U
  rw [pt_zero, ← Subgroup.mem_bot, ← hbot, Subgroup.mem_iInf]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hanti (hn.trans le_add_self) (hv n)

section Bridge

set_option synthInstance.maxHeartbeats 200000

local notation "B" => LocalUnramified.integers F (LocalUnramified.openLevel F U)

/-- The chosen descended model at depth `s`. -/
def descended (s : ℝ≥0) : DescendedModel F T hT s :=
  (nonempty_descendedModel F T hT s (hstab s)).some

instance (s : ℝ≥0) : Smooth (descended F T hT hstab s).M.group.X.hom :=
  (descended F T hT hstab s).smooth

/-- Level points of the descended model at depth `s`, as points of `T(K)`. -/
abbrev lp (s : ℝ≥0) :
    (descended F T hT hstab s).M.group.affinePoints (CommAlgCat.of 𝒪[F] B) →*
      rationalPoints (Tₖ).toGrp :=
  LocalUnramified.levelPoint F U (descended F T hT hstab s).M

theorem lp_mem (s : ℝ≥0) (y : (descended F T hT hstab s).M.group.affinePoints
    (CommAlgCat.of 𝒪[F] B)) :
    lp F T hT hstab U s y ∈ P s ∧
      ∀ σ ∈ U, rationalConjugate F K T.toGrp σ (lp F T hT hstab U s y) =
        lp F T hT hstab U s y := by
  have h := (LocalUnramified.mem_range_levelPoint_iff_fixed F U (descended F T hT hstab s).M
    (lp F T hT hstab U s y)).mp ⟨y, rfl⟩
  rw [(descended F T hT hstab s).points] at h
  exact h

theorem exists_lp_eq (s : ℝ≥0) (x : rationalPoints (Tₖ).toGrp) (hx : x ∈ P s)
    (hfix : ∀ σ ∈ U, rationalConjugate F K T.toGrp σ x = x) :
    ∃ y, lp F T hT hstab U s y = x := by
  have h := (LocalUnramified.mem_range_levelPoint_iff_fixed F U (descended F T hT hstab s).M
    x).mpr ⟨by rw [(descended F T hT hstab s).points]; exact hx, hfix⟩
  exact h

set_option maxHeartbeats 2000000 in
theorem lp_mul_inv_mem_iff (s : ℝ≥0) (k : ℕ+)
    (y₁ y₂ : (descended F T hT hstab s).M.group.affinePoints (CommAlgCat.of 𝒪[F] B)) :
    lp F T hT hstab U s y₁ * (lp F T hT hstab U s y₂)⁻¹ ∈ P (s + (k : ℕ)) ↔
      ResidueCocycle.powReduction (descended F T hT hstab s).M.group (maximalIdeal B) k y₁ =
        ResidueCocycle.powReduction (descended F T hT hstab s).M.group (maximalIdeal B) k y₂ := by
  have h := LocalUnramified.levelPoint_mul_inv_mem_congruenceSubgroupAt_iff F U
    (descended F T hT hstab s).M k y₁ y₂
  rw [(descended F T hT hstab s).congr k] at h
  exact h

set_option maxHeartbeats 2000000 in
theorem lp_mul_inv_mem_iff_residue (s : ℝ≥0)
    (y₁ y₂ : (descended F T hT hstab s).M.group.affinePoints (CommAlgCat.of 𝒪[F] B)) :
    lp F T hT hstab U s y₁ * (lp F T hT hstab U s y₂)⁻¹ ∈ P (s + ((1 : ℕ+) : ℕ)) ↔
      (descended F T hT hstab s).M.group.affinePointMap
          (CommAlgCat.ofHom (ResidueCocycle.residueAlgHom 𝒪[F] B)) y₁ =
        (descended F T hT hstab s).M.group.affinePointMap
          (CommAlgCat.ofHom (ResidueCocycle.residueAlgHom 𝒪[F] B)) y₂ := by
  rw [lp_mul_inv_mem_iff]
  exact ResidueCocycle.powReduction_one_eq_iff _ y₁ y₂

theorem lp_action (s : ℝ≥0) (σ : Γ)
    (y : (descended F T hT hstab s).M.group.affinePoints (CommAlgCat.of 𝒪[F] B)) :
    lp F T hT hstab U s (GaloisRingCover.conjugate (descended F T hT hstab s).M.group
        (LocalUnramified.openLevelAction F U (σ : Γ ⧸ (U : Subgroup Γ))) y) =
      rationalConjugate F K T.toGrp σ (lp F T hT hstab U s y) :=
  LocalUnramified.levelPoint_action F U _ σ y

end Bridge

section Steps

set_option synthInstance.maxHeartbeats 200000

local notation "B" => LocalUnramified.integers F (LocalUnramified.openLevel F U)

theorem succ_index (n : ℕ) : r + ((n + 1 : ℕ) : ℝ≥0) = r + (n : ℝ≥0) + ((1 : ℕ+) : ℕ) := by
  push_cast
  ring

theorem points_le (s : ℝ≥0) (n : ℕ) : P (s + (n : ℝ≥0)) ≤ P s :=
  (minimalCongruentOrder F Tₖ (IsTorus.baseChange hT)).1 le_self_add

set_option maxHeartbeats 4000000 in
/-- **The graded cocycle step.** A cocycle of `Γ / U` with values in `P(r + n)^U` modulo
`P(r + n + 1)^U` is a coboundary of an element of `P(r + n)^U` modulo `P(r + n + 1)^U`, by
Lang's theorem on the special fibre of the descended model at depth `r + n`. -/
theorem cocycleApprox (n : ℕ) :
    Langlands.Cohomology.CyclicFiltration.CocycleApprox (levelModule F T hT hstab r U)
      (filtration F T hT hstab r U n) (filtration F T hT hstab r U (n + 1)) := by
  intro f hf hcoc
  have hidx := succ_index r n
  choose c hc using fun q => exists_lp_eq F T hT hstab U (r + (n : ℝ≥0))
    (pt F T hT hstab r U (f q)) (hf q) (fun σ hσ => pt_fixed F T hT hstab r U (f q) σ hσ)
  have hcr : ∀ q q', (descended F T hT hstab (r + (n : ℝ≥0))).M.group.affinePointMap
      (CommAlgCat.ofHom (ResidueCocycle.residueAlgHom 𝒪[F] B)) (c (q * q')) =
      (descended F T hT hstab (r + (n : ℝ≥0))).M.group.affinePointMap
      (CommAlgCat.ofHom (ResidueCocycle.residueAlgHom 𝒪[F] B))
        (c q * GaloisRingCover.conjugate _ (LocalUnramified.openLevelAction F U q) (c q')) := by
    intro q q'
    induction q using QuotientGroup.induction_on with
    | H σ =>
      rw [← lp_mul_inv_mem_iff_residue F T hT hstab U (r + (n : ℝ≥0)), map_mul, lp_action,
        hc, hc, hc]
      have h := hcoc σ q'
      rw [mem_filtration, pt_sub, pt_add, pt_ρ, hidx] at h
      rwa [mul_comm (rationalConjugate F K T.toGrp σ _)] at h
  obtain ⟨f₀, hf₀⟩ := ResidueCocycle.exists_reduction_coboundary
    (descended F T hT hstab (r + (n : ℝ≥0))).M.group
    (descended F T hT hstab (r + (n : ℝ≥0))).conn (LocalUnramified.openLevelAction F U)
    (LocalUnramified.natCard_quotient_eq_finrank F U)
    (LocalUnramified.openLevelAction_faithful F U) c hcr
  have hmem := lp_mem F T hT hstab U (r + (n : ℝ≥0)) f₀⁻¹
  refine ⟨ofPoint F T hT hstab r U _ (points_le F T hT r n hmem.1) hmem.2, hmem.1, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H σ =>
    rw [mem_filtration, pt_sub, pt_sub, pt_ρ, pt_ofPoint, hidx, ← hc, ← lp_action,
      ← map_inv (lp F T hT hstab U (r + (n : ℝ≥0))) f₀⁻¹, ← map_mul, lp_mul_inv_mem_iff_residue]
    have e : f₀ * (GaloisRingCover.conjugate _
          (LocalUnramified.openLevelAction F U (σ : Γ ⧸ (U : Subgroup Γ))) f₀)⁻¹ =
        GaloisRingCover.conjugate _
          (LocalUnramified.openLevelAction F U (σ : Γ ⧸ (U : Subgroup Γ))) f₀⁻¹ * f₀⁻¹⁻¹ := by
      apply (show Function.Injective (lp F T hT hstab U (r + (n : ℝ≥0))) from
        LocalUnramified.levelPoint_injective F U _)
      simp only [map_mul, map_inv, inv_inv]
      exact mul_comm _ _
    rw [← e]
    exact hf₀ σ

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
theorem finite_quotient_of_map {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (W : Submodule R M) {Y : Type*} [Finite Y] (φ : M → Y)
    (hφ : ∀ x y, φ x = φ y → x - y ∈ W) : Finite (M ⧸ W) := by
  refine Finite.of_injective (fun c : M ⧸ W => φ (Quotient.out c)) fun c d h => ?_
  rw [← Quotient.out_eq c, ← Quotient.out_eq d]
  exact (Submodule.Quotient.eq W).mpr (hφ _ _ h)

set_option maxHeartbeats 4000000 in
/-- The graded pieces are finite: they embed into the residue-field points of the descended
model at depth `r + n`. -/
theorem finite_graded (n : ℕ) :
    Finite (filtration F T hT hstab r U n ⧸
      (filtration F T hT hstab r U (n + 1)).submoduleOf (filtration F T hT hstab r U n)) := by
  have hidx := succ_index r n
  choose y hy using fun v : filtration F T hT hstab r U n =>
    exists_lp_eq F T hT hstab U (r + (n : ℝ≥0)) (pt F T hT hstab r U v) v.property
      (fun σ hσ => pt_fixed F T hT hstab r U v σ hσ)
  have : Finite ((descended F T hT hstab (r + (n : ℝ≥0))).M.group.affinePoints
      (CommAlgCat.of 𝒪[F] (ResidueField B))) :=
    ResidueCocycle.finite_affinePoints _ _
  refine finite_quotient_of_map _
    (fun v => (descended F T hT hstab (r + (n : ℝ≥0))).M.group.affinePointMap
      (CommAlgCat.ofHom (ResidueCocycle.residueAlgHom 𝒪[F] B)) (y v)) fun v w hvw => ?_
  change ((v - w : filtration F T hT hstab r U n) : levelCarrier F T hT hstab r U) ∈
    filtration F T hT hstab r U (n + 1)
  rw [Submodule.coe_sub, mem_filtration, pt_sub, ← hy v, ← hy w, hidx,
    lp_mul_inv_mem_iff_residue]
  exact hvw

set_option maxHeartbeats 4000000 in
/-- **Completeness.** Partial sums of a sequence with `n`-th term in `P(r + n)^U` converge: the
descended model at depth `r` has `P(r + n)` as its `n`-th congruence subgroup, and its points
over the complete ring `B` are limits of compatible families. -/
theorem filtration_complete (b : ℕ → levelCarrier F T hT hstab r U)
    (hb : ∀ n, b n ∈ filtration F T hT hstab r U n) :
    ∃ S, ∀ n, S - ∑ i ∈ Finset.range n, b i ∈ filtration F T hT hstab r U n := by
  choose y hy using fun i => exists_lp_eq F T hT hstab U r (pt F T hT hstab r U (b i))
    (points_le F T hT r i (hb i)) (fun σ hσ => pt_fixed F T hT hstab r U (b i) σ hσ)
  have hred : ∀ i, ResidueCocycle.powReduction (descended F T hT hstab r).M.group
      (maximalIdeal B) i (y i) = 1 := by
    intro i
    cases i with
    | zero => exact ResidueCocycle.powReduction_zero _ _ _
    | succ k =>
      have h := (lp_mul_inv_mem_iff F T hT hstab U r ⟨k + 1, k.succ_pos⟩ (y (k + 1)) 1).mp (by
        rw [map_one, inv_one, mul_one, hy]
        exact hb (k + 1))
      exact h.trans (map_one _)
  let p : ℕ → (descended F T hT hstab r).M.group.affinePoints (CommAlgCat.of 𝒪[F] B) :=
    fun m => Nat.rec 1 (fun k pk => pk * y k) m
  obtain ⟨s₀, hs₀⟩ := ResidueCocycle.exists_limit_partialProd (descended F T hT hstab r).M.group
    (maximalIdeal B) y hred p (fun m => rfl)
  have hp : ∀ m, lp F T hT hstab U r (p m) = pt F T hT hstab r U (∑ i ∈ Finset.range m, b i) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_zero, pt_zero]
      exact map_one _
    | succ m ih =>
      rw [Finset.sum_range_succ, pt_add, ← ih, ← hy]
      exact map_mul _ _ _
  have hm := lp_mem F T hT hstab U r s₀
  refine ⟨ofPoint F T hT hstab r U _ hm.1 hm.2, fun m => ?_⟩
  rw [mem_filtration, pt_sub, pt_ofPoint, ← hp m]
  cases m with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact (P r).mul_mem hm.1 ((P r).inv_mem (lp_mem F T hT hstab U r (p 0)).1)
  | succ k =>
    exact (lp_mul_inv_mem_iff F T hT hstab U r ⟨k + 1, k.succ_pos⟩ s₀ (p (k + 1))).mpr
      (hs₀ (k + 1))

omit [IsAffine (torusUnramifiedBaseChange F T).X.left] in
theorem isCyclic_quotient : IsCyclic (Γ ⧸ (U : Subgroup Γ)) := by
  obtain ⟨φ, hφ, -⟩ := exists_fixedField_arithmeticFrobenius F
  refine ⟨⟨(φ : Γ ⧸ (U : Subgroup Γ)), fun q => ?_⟩⟩
  induction q using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨n, hn⟩ := hφ (IntermediateField.fixedField (U : Subgroup Γ)) inferInstance σ
    rw [Langlands.GaloisCohomology.fixingSubgroup_fixedField_openNormalSubgroup] at hn
    refine ⟨n, ?_⟩
    change (φ : Γ ⧸ (U : Subgroup Γ)) ^ n = σ
    rw [← QuotientGroup.mk_zpow]
    exact ((QuotientGroup.eq).mpr hn).symm

end Steps

section Vanishing

set_option synthInstance.maxHeartbeats 200000

set_option maxHeartbeats 1000000 in
/-- **Vanishing at a finite level.** The positive-degree cohomology of the finite cyclic group
`Γ / U` with coefficients in `P(r)^U` vanishes. -/
theorem subsingleton_groupCohomology_level (i : ℕ) (hi : 0 < i) :
    Subsingleton (groupCohomology (levelModule F T hT hstab r U) i) := by
  have := isCyclic_quotient F U
  exact Langlands.Cohomology.CyclicFiltration.subsingleton_groupCohomology_of_completeFiltration
    (levelModule F T hT hstab r U) (filtration F T hT hstab r U)
    (fun n q => filtration_stable F T hT hstab r U n q) (filtration_zero F T hT hstab r U)
    (filtration_separated F T hT hstab r U) (filtration_complete F T hT hstab r U)
    (finite_graded F T hT hstab r U) (cocycleApprox F T hT hstab r U) i hi

end Vanishing

end Level

section Profinite

variable (hstab : ∀ s, MinimalCongruentGaloisStable F T hT s) (r : ℝ≥0)

set_option synthInstance.maxHeartbeats 200000 in
/-- **Vanishing of the profinite cohomology.** Assuming Galois stability of every subgroup of the
filtration, the positive-degree cohomology of `Gal(K/F)` with coefficients in the discrete module
`P(r)` vanishes. -/
theorem subsingleton_cohomology (n : ℕ) (hn : 0 < n) :
    letI := minimalCongruentGaloisModule_isSmooth F T hT r (hstab r)
    Subsingleton (cohomology (minimalCongruentGaloisModule F T hT r (hstab r)) n) := by
  let := minimalCongruentGaloisModule_isSmooth F T hT r (hstab r)
  apply ModuleCat.subsingleton_of_isZero
  apply Langlands.GaloisCohomology.isZero_cohomology_of_forall_isZero
  intro U
  have := subsingleton_groupCohomology_level F T hT hstab r U n hn
  exact ModuleCat.isZero_of_subsingleton _

end Profinite

end MinimalCongruentCohomology

/-- Corrected KP Corollary B.10.14 from Galois stability of every subgroup of the minimal
congruent filtration: the positive-degree cohomology vanishes at every depth, including depth
zero, so the residue-field dimension hypothesis is not needed. -/
theorem minimalCongruentCohomology_of_stable
    (hstab : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
      [IsAffine (torusUnramifiedBaseChange F T).X.left] (hT : IsTorus T.toGrp) (r : ℝ≥0),
      MinimalCongruentGaloisStable F T hT r) :
    MinimalCongruentCohomologyStatement.{u} := by
  intro F _ _ _ _ T _ hT r _
  exact ⟨hstab F T hT r, fun n hn =>
    MinimalCongruentCohomology.subsingleton_cohomology F T hT (hstab F T hT) r n hn⟩

/-- Corrected KP Corollary B.10.14 over nonarchimedean local fields. -/
theorem minimalCongruentCohomology : MinimalCongruentCohomologyStatement.{u} :=
  minimalCongruentCohomology_of_stable fun F _ _ _ _ T _ hT r =>
    minimalCongruentGaloisStable F T hT r

end Langlands.Geometry.Building
