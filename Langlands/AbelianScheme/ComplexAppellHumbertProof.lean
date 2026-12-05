import Langlands.AbelianScheme.ComplexAppellHumbertStatement
import Langlands.AbelianScheme.ComplexExponentialObjects
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundleFrame
import Langlands.AlgebraicGeometry.Picard.OpenImmersionIdealLocalFreeness
import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Analysis.SeveralComplex.PeriodicCocycleFactor

/-! # Appell–Humbert coordinates of line bundles on complex abelian schemes

This module proves `ComplexAppellHumbertExistenceStatement`. For a complex abelian scheme `A`,
a complex exponential `u` with period lattice `Λ` and a line bundle `L` on `A`, the local
frames of `L` give, along the exponential, a holomorphic cocycle on a `Λ`-periodic open cover of
`ℂ^d` with `Λ`-periodic transition functions (`AppellHumbert.periodicCocycle`). The analytic
theorem `PeriodicCocycle.exists_appellHumbert` trivializes this cocycle by functions with
Mumford's canonical factor of automorphy, and the trivialization assigns to each algebraic
local section of `L` its coordinate function (`AppellHumbert.coordOf`). -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Topology Filter Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.PointManifold
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Analysis.PeriodicFourier Langlands.Analysis.SeveralComplex

namespace AppellHumbert

variable {A : AbelianScheme ComplexBase} (u : ComplexExponential A)

/-! ## Values of local functions along the exponential -/

/-- The value of a local regular function at the point `exp z`. -/
abbrev val (U : A.X.left.Opens) (a : Γ(A.X.left, U)) (z : Fin u.dimension → ℂ) : ℂ :=
  complexLocalValue A (u.exp z) U a

theorem val_add (U : A.X.left.Opens) (a a' : Γ(A.X.left, U)) (z : Fin u.dimension → ℂ) :
    val u U (a + a') z = val u U a z + val u U a' z := by
  simp only [val, complexLocalValue_eq, localValue_add]

theorem val_mul (U : A.X.left.Opens) (a a' : Γ(A.X.left, U)) (z : Fin u.dimension → ℂ) :
    val u U (a * a') z = val u U a z * val u U a' z := by
  simp only [val, complexLocalValue_eq, localValue_mul]

theorem val_res {U V : A.X.left.Opens} (h : V ≤ U) (a : Γ(A.X.left, U))
    {z : Fin u.dimension → ℂ} (hz : u.expPoint z ∈ V) :
    val u V (A.X.left.presheaf.map (homOfLE h).op a) z = val u U a z := by
  simp only [val, complexLocalValue_eq]
  exact localValue_res h a hz

theorem val_one {U : A.X.left.Opens} {z : Fin u.dimension → ℂ} (hz : u.expPoint z ∈ U) :
    val u U 1 z = 1 := by
  simp only [val, complexLocalValue_eq]
  rw [localValue_of_mem _ hz, map_one, map_one]

theorem val_ne_zero_of_isUnit {U : A.X.left.Opens} {a : Γ(A.X.left, U)} (ha : IsUnit a)
    {z : Fin u.dimension → ℂ} (hz : u.expPoint z ∈ U) : val u U a z ≠ 0 := by
  obtain ⟨a, rfl⟩ := ha
  intro h0
  have h := val_mul u U (a : Γ(A.X.left, U)) (↑a⁻¹ : Γ(A.X.left, U)) z
  rw [Units.mul_inv, val_one u hz, h0, zero_mul] at h
  exact one_ne_zero h

theorem exp_add_of_mem {l : Fin u.dimension → ℂ} (hl : l ∈ u.periodLattice)
    (z : Fin u.dimension → ℂ) : u.exp (z + l) = u.exp z := by
  have h : u.exp l = 0 := hl
  rw [map_add, h, add_zero]

theorem val_add_of_mem (U : A.X.left.Opens) (a : Γ(A.X.left, U)) {l : Fin u.dimension → ℂ}
    (hl : l ∈ u.periodLattice) (z : Fin u.dimension → ℂ) : val u U a (z + l) = val u U a z := by
  simp only [val, exp_add_of_mem u hl z]

theorem expPoint_add_of_mem {l : Fin u.dimension → ℂ} (hl : l ∈ u.periodLattice)
    (z : Fin u.dimension → ℂ) : u.expPoint (z + l) = u.expPoint z := by
  simp only [ComplexExponential.expPoint, exp_add_of_mem u hl z]

theorem isOpen_setOf_expPoint_mem (U : A.X.left.Opens) :
    IsOpen {z : Fin u.dimension → ℂ | u.expPoint z ∈ U} := by
  let := complexPointTopology A
  have h : IsOpen {p : ComplexPoints A | p.toMul.left (IsLocalRing.closedPoint ℂ) ∈ U} :=
    isOpen_setOf_mem (X := A.X) U
  exact u.quotient.continuous.isOpen_preimage _ h

theorem analyticAt_val {U : A.X.left.Opens} (a : Γ(A.X.left, U)) {z : Fin u.dimension → ℂ}
    (hz : u.expPoint z ∈ U) : AnalyticAt ℂ (val u U a) z :=
  u.analyticAt z U a hz

/-! ## The period lattice as the lattice of a real basis -/

instance : Module.Free ℤ u.periodLattice := ZLattice.module_free ℝ u.periodLattice

instance : Module.Finite ℤ u.periodLattice := ZLattice.module_finite ℝ u.periodLattice

/-- The index type of a basis of the period lattice. -/
abbrev PeriodIndex : Type := Fin (Module.finrank ℤ u.periodLattice)

/-- A `ℤ`-basis of the period lattice. -/
abbrev periodBasis : Module.Basis (PeriodIndex u) ℤ u.periodLattice :=
  Module.finBasis ℤ u.periodLattice

/-- The same basis, as a real basis of `ℂ^d`. -/
abbrev realBasis : Module.Basis (PeriodIndex u) ℝ (Fin u.dimension → ℂ) :=
  (periodBasis u).ofZLatticeBasis ℝ u.periodLattice

theorem latticePoint_eq (m : PeriodIndex u → ℤ) :
    latticePoint (realBasis u) m = ((∑ j, m j • periodBasis u j : u.periodLattice) :
      Fin u.dimension → ℂ) := by
  simp only [latticePoint, Module.Basis.ofZLatticeBasis_apply, Submodule.coe_sum,
    Submodule.coe_smul, Int.cast_smul_eq_zsmul]

theorem latticePoint_mem (m : PeriodIndex u → ℤ) : latticePoint (realBasis u) m ∈ u.periodLattice := by
  rw [latticePoint_eq]
  exact Submodule.coe_mem _

theorem latticePoint_repr (l : u.periodLattice) :
    latticePoint (realBasis u) (fun j => (periodBasis u).repr l j) = (l : Fin u.dimension → ℂ) := by
  rw [latticePoint_eq, (periodBasis u).sum_repr l]

/-! ## Frames and the transition cocycle -/

variable (L : LineBundle A.X.left)

/-- Local frames of `L`: an open set together with a frame of `L` on it. -/
def FrameIndex : Type :=
  {p : (T : A.X.left.Opens) × Γ(L.obj, T) // Scheme.Modules.IsFrameOn p.2 p.1}

variable {L}

/-- The open set of a local frame. -/
abbrev FrameIndex.T (i : FrameIndex L) : A.X.left.Opens := i.1.1

/-- The frame itself. -/
abbrev FrameIndex.e (i : FrameIndex L) : Γ(L.obj, i.T) := i.1.2

theorem FrameIndex.isFrameOn (i : FrameIndex L) : Scheme.Modules.IsFrameOn i.e i.T := i.2

variable (L)

theorem exists_frameIndex (x : A.X.left) : ∃ i : FrameIndex L, x ∈ i.T := by
  obtain ⟨T, hxT, e, he⟩ := OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne
    L.property x
  exact ⟨⟨⟨T, e⟩, he⟩, hxT⟩

variable {L}

/-- The transition functions: `e j = transition i j • e i` on `T i ⊓ T j`. -/
abbrev transition (i j : FrameIndex L) : (Γ(A.X.left, i.T ⊓ j.T))ˣ :=
  CocycleGluing.frameCocycle (T := fun k : FrameIndex L => k.T) (fun k => k.e)
    (fun k => k.isFrameOn) i j

theorem isTransition :
    CocycleGluing.IsTransition (T := fun k : FrameIndex L => k.T) (fun k => k.e)
      (transition (L := L)) :=
  CocycleGluing.isTransition_frameCocycle (fun k => k.isFrameOn)

theorem isCocycle_transition :
    CocycleGluing.IsCocycle (T := fun k : FrameIndex L => k.T) (transition (L := L)) :=
  CocycleGluing.isCocycle_of_isTransition (fun k => k.isFrameOn) isTransition

variable (L)

/-- The holomorphic cocycle on `ℂ^d` defined by the frames of `L` along the exponential. -/
def periodicCocycle : PeriodicCocycle (realBasis u) (FrameIndex L) where
  W i := {z | u.expPoint z ∈ i.T}
  G i j z := val u (i.T ⊓ j.T) (transition i j : Γ(A.X.left, i.T ⊓ j.T)) z
  isOpen_W i := isOpen_setOf_expPoint_mem u i.T
  mem_W_add i m z := by
    simp only [Set.mem_ofPred_eq, expPoint_add_of_mem u (latticePoint_mem u m)]
  exists_mem_W z := exists_frameIndex L (u.expPoint z)
  differentiableOn_G i j z hz :=
    (analyticAt_val u (U := i.T ⊓ j.T) _ ⟨hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
  G_ne_zero i j z hi hj := val_ne_zero_of_isUnit u (transition i j).isUnit ⟨hi, hj⟩
  G_mul i j k z hi hj hk := by
    have h := congrArg (fun a => val u (i.T ⊓ j.T ⊓ k.T) a z) (isCocycle_transition i j k)
    simp only [val_mul] at h
    have hz : u.expPoint z ∈ i.T ⊓ j.T ⊓ k.T := ⟨⟨hi, hj⟩, hk⟩
    rwa [val_res u _ _ hz, val_res u _ _ hz, val_res u _ _ hz] at h
  isPeriodic_G i j m z := val_add_of_mem u _ _ (latticePoint_mem u m) z

/-! ## Coordinates of local sections -/

/-- The coefficient of a section `s` of `L` over `U` with respect to the frame `i`, on
`U ⊓ T i`. -/
abbrev coeff (i : FrameIndex L) {U : A.X.left.Opens} (s : Γ(L.obj, U)) : Γ(A.X.left, U ⊓ i.T) :=
  CocycleGluing.frameCoeff i.isFrameOn inf_le_right
    (L.obj.presheaf.map (homOfLE (inf_le_left : U ⊓ i.T ≤ U)).op s)

variable {L}

/-- The coefficients with respect to two frames differ by the transition function. -/
theorem val_coeff_eq (i j : FrameIndex L) {U : A.X.left.Opens} (s : Γ(L.obj, U))
    {z : Fin u.dimension → ℂ} (hU : u.expPoint z ∈ U) (hi : u.expPoint z ∈ i.T)
    (hj : u.expPoint z ∈ j.T) :
    val u (U ⊓ i.T) (coeff L i s) z =
      val u (i.T ⊓ j.T) (transition i j : Γ(A.X.left, i.T ⊓ j.T)) z * val u (U ⊓ j.T) (coeff L j s) z := by
  set W : A.X.left.Opens := U ⊓ i.T ⊓ j.T with hW
  have hWi : W ≤ U ⊓ i.T := inf_le_left
  have hWj : W ≤ U ⊓ j.T := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hWij : W ≤ i.T ⊓ j.T := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hz : u.expPoint z ∈ W := ⟨⟨hU, hi⟩, hj⟩
  -- on `W`, the restriction of `coeff i s` is `transition i j * coeff j s`
  have key : A.X.left.presheaf.map (homOfLE hWi).op (coeff L i s) =
      A.X.left.presheaf.map (homOfLE hWij).op (transition i j : Γ(A.X.left, i.T ⊓ j.T)) *
        A.X.left.presheaf.map (homOfLE hWj).op (coeff L j s) := by
    rw [CocycleGluing.res_frameCoeff, CocycleGluing.mres_mres]
    refine CocycleGluing.frameCoeff_eq i.isFrameOn _ ?_
    have ht := (isTransition (L := L)).res (V := W) (i := i) (j := j)
      (hWij.trans inf_le_left) (hWij.trans inf_le_right)
    have hs := CocycleGluing.frameCoeff_smul_frame j.isFrameOn (inf_le_right : U ⊓ j.T ≤ j.T)
      (L.obj.presheaf.map (homOfLE (inf_le_left : U ⊓ j.T ≤ U)).op s)
    have hs' := congrArg (fun x => L.obj.presheaf.map (homOfLE hWj).op x) hs
    simp only [Scheme.Modules.map_smul, CocycleGluing.mres_mres] at hs'
    rw [mul_comm, mul_smul, ← ht]
    exact hs'
  have := congrArg (fun a => val u W a z) key
  simp only [val_mul] at this
  rwa [val_res u _ _ hz, val_res u _ _ hz, val_res u _ _ hz] at this

theorem coeff_add (i : FrameIndex L) {U : A.X.left.Opens} (s s' : Γ(L.obj, U)) :
    coeff L i (s + s') = coeff L i s + coeff L i s' := by
  simp only [coeff, map_add, CocycleGluing.frameCoeff_add]

theorem coeff_smul (i : FrameIndex L) {U : A.X.left.Opens} (a : Γ(A.X.left, U))
    (s : Γ(L.obj, U)) :
    coeff L i (a • s) =
      A.X.left.presheaf.map (homOfLE (inf_le_left : U ⊓ i.T ≤ U)).op a * coeff L i s := by
  simp only [coeff, Scheme.Modules.map_smul, CocycleGluing.frameCoeff_smul]

theorem coeff_res (i : FrameIndex L) {U V : A.X.left.Opens} (h : V ≤ U) (s : Γ(L.obj, U)) :
    coeff L i (L.obj.presheaf.map (homOfLE h).op s) =
      A.X.left.presheaf.map (homOfLE (inf_le_inf_right i.T h)).op (coeff L i s) := by
  simp only [coeff, CocycleGluing.res_frameCoeff, CocycleGluing.mres_mres]

theorem coeff_frame (i : FrameIndex L) : coeff L i i.e = 1 :=
  CocycleGluing.frameCoeff_frame i.isFrameOn _

variable (L)

/-- A chosen local frame at the image of each point under the exponential. -/
def idx (z : Fin u.dimension → ℂ) : FrameIndex L :=
  (exists_frameIndex L (u.expPoint z)).choose

theorem mem_idx (z : Fin u.dimension → ℂ) : u.expPoint z ∈ (idx u L z).T :=
  (exists_frameIndex L (u.expPoint z)).choose_spec

/-- The coordinate of a section `s` of `L` over `U` at `z`, for trivializing functions `c i` of the
frames: the coefficient of `s` with respect to a frame `e i` near `exp z`, times `c i z`. -/
def coordOf (c : FrameIndex L → (Fin u.dimension → ℂ) → ℂ) (U : A.X.left.Opens)
    (s : Γ(L.obj, U)) (z : Fin u.dimension → ℂ) : ℂ :=
  val u (U ⊓ (idx u L z).T) (coeff L (idx u L z) s) z * c (idx u L z) z

variable {L}

/-- The coordinate may be computed with any frame near `exp z`. -/
theorem coordOf_eq (c : FrameIndex L → (Fin u.dimension → ℂ) → ℂ)
    (hc : ∀ i j : FrameIndex L, ∀ z, u.expPoint z ∈ i.T → u.expPoint z ∈ j.T →
      c j z = val u (i.T ⊓ j.T) (transition i j : Γ(A.X.left, i.T ⊓ j.T)) z * c i z)
    (i : FrameIndex L) {U : A.X.left.Opens} (s : Γ(L.obj, U)) {z : Fin u.dimension → ℂ}
    (hU : u.expPoint z ∈ U) (hi : u.expPoint z ∈ i.T) :
    coordOf u L c U s z = val u (U ⊓ i.T) (coeff L i s) z * c i z := by
  unfold coordOf
  rw [val_coeff_eq u i (idx u L z) s hU hi (mem_idx u L z), hc i (idx u L z) z hi (mem_idx u L z)]
  ring

/-- The exponential coordinate defined by trivializing functions `c i` of the frames. -/
def exponentialCoordinate (c : FrameIndex L → (Fin u.dimension → ℂ) → ℂ)
    (hcd : ∀ i : FrameIndex L, DifferentiableOn ℂ (c i) {z | u.expPoint z ∈ i.T})
    (hc0 : ∀ i : FrameIndex L, ∀ z, u.expPoint z ∈ i.T → c i z ≠ 0)
    (hc : ∀ i j : FrameIndex L, ∀ z, u.expPoint z ∈ i.T → u.expPoint z ∈ j.T →
      c j z = val u (i.T ⊓ j.T) (transition i j : Γ(A.X.left, i.T ⊓ j.T)) z * c i z) :
    ExponentialCoordinate u L where
  coord := coordOf u L c
  add U s s' z hz := by
    simp only [coordOf, coeff_add, val_add]
    ring
  smul U a s z hz := by
    have hz' : u.expPoint z ∈ U ⊓ (idx u L z).T := ⟨hz, mem_idx u L z⟩
    simp only [coordOf, coeff_smul, val_mul]
    rw [val_res u _ _ hz']
    ring
  restrict U V h s z hz := by
    have hz' : u.expPoint z ∈ V ⊓ (idx u L z).T := ⟨hz, mem_idx u L z⟩
    simp only [coordOf, coeff_res]
    rw [val_res u _ _ hz']
  analyticAt U s z hz := by
    set i := idx u L z
    have hi : u.expPoint z ∈ i.T := mem_idx u L z
    have hci : AnalyticAt ℂ (c i) z :=
      analyticAt_of_differentiableOn (isOpen_setOf_expPoint_mem u i.T) (hcd i) hi
    refine ((analyticAt_val u (coeff L i s) ⟨hz, hi⟩).mul hci).congr ?_
    filter_upwards [(isOpen_setOf_expPoint_mem u (U ⊓ i.T)).mem_nhds ⟨hz, hi⟩] with w hw
    exact (coordOf_eq u c hc i s hw.1 hw.2).symm
  nondegenerate z := by
    refine ⟨(idx u L z).T, (idx u L z).e, mem_idx u L z, ?_⟩
    simp only [coordOf, coeff_frame]
    rw [val_one u (U := (idx u L z).T ⊓ (idx u L z).T) ⟨mem_idx u L z, mem_idx u L z⟩, one_mul]
    exact hc0 _ z (mem_idx u L z)

end AppellHumbert

/-! ## Integral forms -/

section IntegralForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {Λ : Submodule ℤ V}

theorem round_cast_of_integral (h : ∀ v w : Λ, ∃ n : ℤ, B v w = n) (v w : Λ) :
    ((round (B v w) : ℤ) : ℝ) = B v w := by
  obtain ⟨n, hn⟩ := h v w
  rw [hn, round_intCast]

variable (B Λ) in
/-- The integral bilinear form on `Λ` with the values of a real bilinear form `B` that takes
integer values on `Λ × Λ`. -/
def integralFormOf (h : ∀ v w : Λ, ∃ n : ℤ, B v w = n) : LinearMap.BilinForm ℤ Λ :=
  LinearMap.mk₂ ℤ (fun v w => round (B v w))
    (fun v v' w => Int.cast_injective (α := ℝ) <| by
      rw [Int.cast_add, round_cast_of_integral h, round_cast_of_integral h,
        round_cast_of_integral h, Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun c v w => Int.cast_injective (α := ℝ) <| by
      rw [smul_eq_mul, Int.cast_mul, round_cast_of_integral h, round_cast_of_integral h,
        Submodule.coe_smul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul])
    (fun v w w' => Int.cast_injective (α := ℝ) <| by
      rw [Int.cast_add, round_cast_of_integral h, round_cast_of_integral h,
        round_cast_of_integral h, Submodule.coe_add, map_add])
    (fun c v w => Int.cast_injective (α := ℝ) <| by
      rw [smul_eq_mul, Int.cast_mul, round_cast_of_integral h, round_cast_of_integral h,
        Submodule.coe_smul, map_zsmul, zsmul_eq_mul])

theorem integralFormOf_apply (h : ∀ v w : Λ, ∃ n : ℤ, B v w = n) (v w : Λ) :
    ((integralFormOf B Λ h v w : ℤ) : ℝ) = B v w :=
  round_cast_of_integral h v w

end IntegralForm

/-! ## The theorem -/

/-- **Appell–Humbert existence.** Every line bundle on a complex abelian scheme has a
trivialization along the exponential whose coordinate functions transform under the periods by
Mumford's canonical factor of automorphy, for an integral alternating form invariant under `i`
and a unitary `α`. -/
theorem complexAppellHumbertExistence : ComplexAppellHumbertExistenceStatement := by
  intro A u L
  open AppellHumbert in
  obtain ⟨c, E, hcd, hc0, hcG, hEalt, hEI, hint, hfac⟩ :=
    (periodicCocycle u L).exists_appellHumbert
  choose a ha hlaw using hfac
  set B : LinearMap.BilinForm ℝ (Fin u.dimension → ℂ) := E.toLinearMap₁₂ with hB
  have hBint : ∀ v w : u.periodLattice, ∃ n : ℤ, B v w = n := by
    intro v w
    obtain ⟨n, hn⟩ := hint (fun j => (AppellHumbert.periodBasis u).repr v j)
      (fun j => (AppellHumbert.periodBasis u).repr w j)
    rw [AppellHumbert.latticePoint_repr, AppellHumbert.latticePoint_repr] at hn
    exact ⟨n, hn⟩
  let F : ComplexIntegralAlternatingForm u.periodLattice :=
    { integralForm := integralFormOf B u.periodLattice hBint
      realForm := B
      integral_agreement := fun v w => (integralFormOf_apply hBint v w).symm
      alternating := hEalt
      complex_invariant := hEI }
  let α : u.periodLattice → ℂ := fun l => a (fun j => (AppellHumbert.periodBasis u).repr l j)
  refine ⟨F, α, AppellHumbert.exponentialCoordinate u c hcd hc0 hcG, fun l => ha _, ?_⟩
  intro U s l z hz
  set m : AppellHumbert.PeriodIndex u → ℤ := fun j => (AppellHumbert.periodBasis u).repr l j
  have hm : latticePoint (AppellHumbert.realBasis u) m = l := AppellHumbert.latticePoint_repr u l
  set i := AppellHumbert.idx u L z
  have hi : u.expPoint z ∈ i.T := AppellHumbert.mem_idx u L z
  have hl : (l : Fin u.dimension → ℂ) ∈ u.periodLattice := l.2
  have hzl : u.expPoint (z + l) = u.expPoint z := AppellHumbert.expPoint_add_of_mem u hl z
  change AppellHumbert.coordOf u L c U s (z + l) =
    appellHumbertFactor B α l z * AppellHumbert.coordOf u L c U s z
  rw [AppellHumbert.coordOf_eq u c hcG i s (hzl ▸ hz) (hzl ▸ hi),
    AppellHumbert.coordOf_eq u c hcG i s hz hi, AppellHumbert.val_add_of_mem u _ _ hl]
  have hlaw' := hlaw m i z hi
  rw [hm] at hlaw'
  rw [hlaw']
  simp only [appellHumbertFactor, appellHumbertHermitian, hermitianOfImag, hB,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, α]
  ring

end Langlands.AbelianScheme
