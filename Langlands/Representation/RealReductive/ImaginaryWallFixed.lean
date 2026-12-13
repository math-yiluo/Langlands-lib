import Langlands.Representation.RealReductive.CayleyTransformCartan
import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.RankOneCentralizerMeasureStatement

/-! # The fixed Lie algebra on a single imaginary root wall -/

set_option autoImplicit false
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A normalized imaginary plane at a point where only its two roots are singular. -/
structure ImaginaryWall (R : RealReductiveGroup A G) (s : R.zeroGroup) where
  h : LieSubalgebra ℝ R.lieAlgebra
  hh : R.IsThetaStableCartan h
  α : h →ₗ[ℝ] ℂ
  ha : R.IsImaginaryCartanRoot h α
  T : h
  U : R.lieAlgebra
  V : R.lieAlgebra
  ht : (α T).im = 1
  plane : R.IsNoncompactCartanRootPlane α U V
  uv : ⁅U, V⁆ = (T : R.lieAlgebra)
  hs : s ∈ R.cartanSubgroup h
  singular : (R.cartanRootCharacter h α ⟨s, hs⟩ : ℂ) = 1
  single : ∀ β, R.IsCartanRoot h β → (R.cartanRootCharacter h β ⟨s, hs⟩ : ℂ) = 1 →
    β = α ∨ β = -α

namespace ImaginaryWall

variable {s : R.zeroGroup} (d : R.ImaginaryWall s)
local notation "L" => R.complexLieAlgebra
local notation "T₀" => (d.T : R.lieAlgebra)

theorem tu : ⁅T₀, d.U⁆ = -d.V := by rw [(d.plane.2.2.2.1 d.T).1, d.ht, neg_smul, one_smul]
theorem tv : ⁅T₀, d.V⁆ = d.U := by rw [(d.plane.2.2.2.1 d.T).2, d.ht, one_smul]

theorem fixedT : R.adjoint (s : G) T₀ = T₀ := d.hs _ d.T.property

theorem fixedUV : R.adjoint (s : G) d.U = d.U ∧ R.adjoint (s : G) d.V = d.V := by
  have e := complexAdjoint_eq_cartanRootCharacter_smul d.hh d.ha.1 ⟨s, d.hs⟩
    (rootPlane_mem_cartanRootSpace d.ha d.plane.2.2.2.1)
  rw [d.singular, one_smul, map_add, complexAdjoint_tmul, complexAdjoint_tmul] at e
  exact ⟨by simpa using congrArg R.complexRe e, by simpa using congrArg R.complexIm e⟩

open private exists_smul_of_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed

set_option maxHeartbeats 900000 in
theorem fixed_mem {X : R.lieAlgebra} (hX : R.adjoint (s : G) X = X) :
    X ∈ d.h.toSubmodule ⊔ Submodule.span ℝ ({d.U, d.V} : Set R.lieAlgebra) := by
  let h := d.h
  let b : R.cartanSubgroup h := ⟨s, d.hs⟩
  have hh : R.IsThetaStableCartan h := d.hh
  classical
  obtain ⟨B⟩ := (R.isSplitCartan_complexified splitCartanOfReductive h hh.1).nonempty_weightBasis
  let e := (complexifiedLieSubalgebraEquiv h).toLinearEquiv
  let β (i : Fin B.n) : h →ₗ[ℝ] ℂ :=
    ((B.w i).comp e.toLinearMap).restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ h 1
  have hroot (i : Fin B.n) : B.b i ∈ R.cartanRootSpace h (β i) := by
    apply (R.mem_cartanRootSpace h).mpr
    intro Y
    exact (LieModule.mem_weightSpace _ _).mp (B.mem i) (e (1 ⊗ₜ[ℝ] Y))
  have hβ (i : Fin B.n) (hi : β i ≠ 0) : R.IsCartanRoot h (β i) :=
    ⟨hi, fun h => B.b.ne_zero i (by simpa [h] using hroot i)⟩
  let c (i : Fin B.n) : ℂ := if β i = 0 then 1 else R.cartanRootCharacter h (β i) b
  have hdiag (i : Fin B.n) : R.complexAdjoint (b : G) (B.b i) = c i • B.b i := by
    by_cases hi : β i = 0
    · simpa only [c, ite_eq_left hi, one_smul] using
        complexAdjoint_eq_self_of_mem_zeroRootSpace hh.1 b (hi ▸ hroot i)
    · simpa only [c, ite_eq_right hi] using
        complexAdjoint_eq_cartanRootCharacter_smul hh (hβ i hi) b (hroot i)
  let x : L := (1 : ℂ) ⊗ₜ[ℝ] X
  have hxf : R.complexAdjoint (b : G) x = x := by rw [show x = _ from rfl, R.complexAdjoint_tmul, hX]
  let hre := R.complexRe
  let W := h.toSubmodule ⊔ Submodule.span ℝ ({d.U, d.V} : Set R.lieAlgebra)
  have hterm (i : Fin B.n) : hre (B.b.repr x i • B.b i) ∈ W := by
    by_cases hz : B.b.repr x i = 0
    · simp [hz]
    have hcoord : (B.b.coord i).comp (R.complexAdjoint (b : G)).toLinearEquiv.toLinearMap =
        c i • (B.b.coord i) := by
      apply B.b.ext
      intro j
      change B.b.coord i (R.complexAdjoint (b : G) (B.b j)) = _
      rw [hdiag j, map_smul]
      by_cases hj : j = i
      · subst j
        rfl
      · simp [Module.Basis.coord_apply, Ne.symm hj]
    have hce := LinearMap.congr_fun hcoord x
    change B.b.repr (R.complexAdjoint (b : G) x) i = c i * B.b.repr x i at hce
    rw [hxf] at hce
    have hci : c i = 1 := mul_right_cancel₀ hz ((hce.symm).trans (one_mul _).symm)
    by_cases hi : β i = 0
    · have hZ := (R.cartanRootSpace h 0).smul_mem (B.b.repr x i) (hi ▸ hroot i)
      obtain ⟨U, V, hUV⟩ := R.exists_cartan_parts_of_mem_zeroRootSpace hh.1 hZ
      have he : hre (B.b.repr x i • B.b i) = (U : R.lieAlgebra) := by
        rw [hUV]
        simp [hre]
      rw [he]
      exact (le_sup_left : h.toSubmodule ≤ W) U.property
    · have hχ : (R.cartanRootCharacter h (β i) b : ℂ) = 1 := by simpa [c, hi] using hci
      have hline (Y : R.lieAlgebra) (hy : Y = d.V ∨ Y = -d.V)
          (hm : (1 : ℂ) ⊗ₜ[ℝ] d.U + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h (β i)) :
          hre (B.b.repr x i • B.b i) ∈ W := by
        have hn : (1 : ℂ) ⊗ₜ[ℝ] d.U + Complex.I ⊗ₜ[ℝ] Y ≠ 0 := fun e =>
          d.plane.2.2.1 (by simpa using congrArg R.complexRe e)
        obtain ⟨z, hz⟩ := exists_smul_of_mem_rootSpace hh (hβ i hi)
          (hroot i) hm hn
        have hu : d.U ∈ W := (le_sup_right : Submodule.span ℝ ({d.U, d.V} : Set R.lieAlgebra) ≤ W)
          (Submodule.subset_span (by simp))
        have hv : d.V ∈ W := (le_sup_right : Submodule.span ℝ ({d.U, d.V} : Set R.lieAlgebra) ≤ W)
          (Submodule.subset_span (by simp))
        have hy' : Y ∈ W := by rcases hy with rfl | rfl; exact hv; exact W.neg_mem hv
        rw [← hz, smul_smul]
        simp only [hre, complexRe_smul, map_add, complexRe_tmul, complexIm_tmul,
          Complex.one_re, Complex.I_re, Complex.one_im, Complex.I_im, one_smul, zero_smul,
          add_zero, zero_add]
        exact W.sub_mem (W.smul_mem _ hu) (W.smul_mem _ hy')
      rcases d.single _ (hβ i hi) hχ with hp | hn
      · apply hline d.V (.inl rfl)
        rw [hp]
        exact rootPlane_mem_cartanRootSpace d.ha d.plane.2.2.2.1
      · apply hline (-d.V) (.inr rfl)
        rw [hn]
        have ha : R.IsImaginaryCartanRoot h (-d.α) := by
          refine ⟨hn ▸ hβ i hi, fun Z => ?_⟩
          simp [d.ha.2 Z]
        apply rootPlane_mem_cartanRootSpace ha
        intro Z
        simp [(d.plane.2.2.2.1 Z).1, (d.plane.2.2.2.1 Z).2]
  have hsum : ∑ i, hre (B.b.repr x i • B.b i) ∈ W := Submodule.sum_mem _ (fun i _ => hterm i)
  rw [← map_sum, B.b.sum_repr] at hsum
  simpa [x, hre] using hsum

open Filter _root_.Topology
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

set_option quotPrecheck false
local notation "C" => Subgroup.centralizer ({s} : Set R.zeroGroup)
local notation "D" => ↥(R.cartanDescentGroup s)
local notation "B" => R.lieAlgebraTraceForm
local notation "E" => ℝ × ℂ
open Langlands.Shimura.KottwitzReal

/-- The natural inclusion into the ambient group. -/
abbrev inc (s : R.zeroGroup) : R.cartanDescentGroup s →* G :=
  R.zeroGroup.subtype.comp (R.cartanDescentGroup s).subtype

theorem commutes (g : D) : inc s g * (s : G) = s * inc s g := by
  obtain ⟨k, _, hk⟩ := Subgroup.mem_map.mp g.property
  have h : (g : R.zeroGroup) ∈ C := hk ▸ k.property
  exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp h)

theorem adjoint_kernel (g : D) (Z : d.h) (hz : d.α Z = 0) :
    R.adjoint (inc s g) Z = (Z : R.lieAlgebra) := by
  let S : Subgroup C := {
    carrier := {k | R.adjoint (k.val : G) Z = Z}
    one_mem' := by change R.adjoint 1 Z = _; rw [map_one]; rfl
    mul_mem' := by
      intro a b ha hb
      change R.adjoint ((a.val : G) * b.val) Z = _
      rw [map_mul, LinearEquiv.mul_apply, show R.adjoint (b.val : G) Z = Z from hb]
      exact ha
    inv_mem' := by
      intro a ha
      change R.adjoint (a.val : G)⁻¹ Z = _
      exact (congrArg (R.adjoint (a.val : G)⁻¹) (show R.adjoint (a.val : G) Z = Z from ha)).symm.trans
        (adjoint_inv_adjoint _ _) }
  have he : (1 : G) ∈ (R.expChart 1).source := R.expChartedSpace.mem_chart_source 1
  have h0 : R.expChart 1 1 = 0 := R.isExpLieAlgebra.chart_self (R.rangeEquiv 1)
  have ht := (R.expChart 1).map_source he
  rw [h0] at ht
  have hc : Continuous (fun k : C => (k.val : G)) := continuous_subtype_val.comp continuous_subtype_val
  have hlog : Tendsto (fun k : C => R.expChart 1 (k.val : G)) (𝓝 1) (𝓝 0) := by
    rw [← h0]
    exact ((R.expChart 1).continuousAt he).tendsto.comp hc.continuousAt
  have had : Tendsto (fun k : C => R.adjoint (s : G) (R.expChart 1 (k.val : G))) (𝓝 1) (𝓝 0) := by
    have e := ((R.adjoint (s : G)).toLinearMap.continuous_of_finiteDimensional
      |>.tendsto 0).comp hlog
    rw [map_zero] at e
    exact e
  have hnh : (S : Set C) ∈ 𝓝 (1 : C) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds ((R.expChart 1).open_source.mem_nhds he),
      had.eventually ((R.expChart 1).open_target.mem_nhds ht)] with k hk ha
    let X := R.expChart 1 (k.val : G)
    have hx : R.exp X = (k.val : G) := by
      simpa only [X, expChart_symm_apply, one_mul] using (R.expChart 1).left_inv hk
    have hX : R.adjoint (s : G) X = X := by
      apply (R.expChart 1).symm.injOn ha ((R.expChart 1).map_source hk)
      change (R.expChart 1).symm (R.adjoint (s : G) X) = (R.expChart 1).symm X
      have hks : (k.val : G) * s = s * (k.val : G) := congrArg Subtype.val
        (Subgroup.mem_centralizer_singleton_iff.mp k.property)
      rw [expChart_symm_apply, expChart_symm_apply, exp_adjoint_eq, hx, ← hks, mul_inv_cancel_right]
    have hzX : ⁅(Z : R.lieAlgebra), X⁆ = 0 := by
      obtain ⟨Y,hY,W,hW,hxw⟩ := Submodule.mem_sup.mp (d.fixed_mem hX)
      obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hW
      rw [← hxw]
      simp only [lie_add, lie_smul, lie_eq_zero_of_isCartanSubalgebra d.hh.1 Z.2 hY,
        (d.plane.2.2.2.1 Z).1, (d.plane.2.2.2.1 Z).2, hz, Complex.zero_im, neg_zero,
        zero_smul, smul_zero, add_zero]
    have hcom : Commute ((Z : R.lieAlgebra) : A) (X : A) := sub_eq_zero.mp
      (congrArg (fun y : R.lieAlgebra => (y : A)) hzX)
    change R.adjoint (k.val : G) Z = _
    rw [← hx, R.adjoint_eq_self_iff_commute, coe_toUnits_exp]
    exact hcom.symm.exp_left
  have ho := Subgroup.isOpen_of_mem_nhds S hnh
  obtain ⟨k,hk,hkg⟩ := Subgroup.mem_map.mp g.property
  change R.adjoint ((g.val : R.zeroGroup) : G) Z = _
  rw [← hkg]
  exact IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen S ho, ho⟩ S.one_mem hk

/-- The elliptic coordinate is axial and the split axis is real. -/
def j : E →ₗ[ℝ] R.lieAlgebra :=
  (LinearMap.fst ℝ ℝ ℂ).smulRight T₀ +
  (Complex.reLm ∘ₗ LinearMap.snd ℝ ℝ ℂ).smulRight d.V +
  (Complex.imLm ∘ₗ LinearMap.snd ℝ ℝ ℂ).smulRight d.U

theorem j_apply (p : E) : d.j p = p.1 • T₀ + p.2.re • d.V + p.2.im • d.U := rfl

@[simp] theorem jT : d.j (1, 0) = T₀ := by simp [j_apply]
@[simp] theorem jV : d.j (0, 1) = d.V := by simp [j_apply]
@[simp] theorem jU : d.j (0, Complex.I) = d.U := by simp [j_apply]

theorem bpos : 0 < B d.U d.U := by
  have e : R.daggerLie d.U = d.U := Subtype.ext (R.mem_pSpace.mp d.plane.1)
  simpa only [e] using R.lieAlgebraTraceForm_daggerLie_pos d.plane.2.2.1

set_option maxHeartbeats 600000 in
theorem pairing (p q : E) : B (d.j p) (d.j q) =
    B d.U d.U * (-p.1 * q.1 + p.2.re * q.2.re + p.2.im * q.2.im) := by
  have tv := R.lieAlgebraTraceForm_lie_left T₀ d.U T₀
  have tu := R.lieAlgebraTraceForm_lie_left T₀ d.V T₀
  have uv := R.lieAlgebraTraceForm_lie_left T₀ d.V d.V
  have vv := R.lieAlgebraTraceForm_lie_left T₀ d.V d.U
  have tt := R.lieAlgebraTraceForm_lie_left d.U d.V T₀
  have ut : ⁅d.U,T₀⁆ = d.V := by rw [← lie_skew, d.tu, neg_neg]
  simp only [ut, d.tu, d.tv, d.uv, lie_self, map_neg, LinearMap.neg_apply, map_zero,
    neg_zero, neg_eq_zero, neg_neg, R.lieAlgebraTraceForm_symmetric d.V d.U] at tv tu uv vv tt
  have h : B d.U d.V = 0 := by linarith
  simp only [j_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    R.lieAlgebraTraceForm_symmetric T₀ d.U, R.lieAlgebraTraceForm_symmetric T₀ d.V,
    R.lieAlgebraTraceForm_symmetric d.V d.U, tv, tu, h, tt, ← vv]
  ring

theorem injective : Function.Injective d.j := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h (q : E) := d.pairing p q
  have hx := h (1,0)
  have hy := h (0,1)
  have hz := h (0,Complex.I)
  simp [hp, d.bpos.ne'] at hx hy hz
  exact Prod.ext hx (Complex.ext hy hz)

theorem bracket_mem_range {X Y : R.lieAlgebra} (hx : R.adjoint (s : G) X = X)
    (hy : R.adjoint (s : G) Y = Y) : ⁅X,Y⁆ ∈ LinearMap.range d.j := by
  obtain ⟨W,hW,P,hP,rfl⟩ := Submodule.mem_sup.mp (d.fixed_mem hx)
  obtain ⟨Z,hZ,Q,hQ,rfl⟩ := Submodule.mem_sup.mp (d.fixed_mem hy)
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hP
  obtain ⟨c,e,rfl⟩ := Submodule.mem_span_pair.mp hQ
  let M := LinearMap.range d.j
  have ht : T₀ ∈ M := ⟨_, d.jT⟩
  have hu : d.U ∈ M := ⟨_, d.jU⟩
  have hv : d.V ∈ M := ⟨_, d.jV⟩
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self,
    lie_eq_zero_of_isCartanSubalgebra d.hh.1 hW hZ, d.uv, ← lie_skew d.V d.U,
    ← lie_skew d.U Z, ← lie_skew d.V Z,
    show ⁅W,d.U⁆ = _ from (d.plane.2.2.2.1 ⟨W,hW⟩).1,
    show ⁅W,d.V⁆ = _ from (d.plane.2.2.2.1 ⟨W,hW⟩).2,
    show ⁅Z,d.U⁆ = _ from (d.plane.2.2.2.1 ⟨Z,hZ⟩).1,
    show ⁅Z,d.V⁆ = _ from (d.plane.2.2.2.1 ⟨Z,hZ⟩).2]
  repeat' first | exact ht | exact hu | exact hv | exact M.zero_mem | apply M.add_mem |
    apply M.smul_mem | apply M.neg_mem

theorem adjoint_mem (g : D) (p : E) : R.adjoint (inc s g) (d.j p) ∈ LinearMap.range d.j := by
  have hf {X : R.lieAlgebra} (hx : R.adjoint (s : G) X = X) :
      R.adjoint (s : G) (R.adjoint (inc s g) X) = R.adjoint (inc s g) X := by
    rw [← LinearEquiv.mul_apply, ← map_mul, ← commutes g, map_mul, LinearEquiv.mul_apply, hx]
  have hb {X Y : R.lieAlgebra} (hx : R.adjoint (s : G) X = X)
      (hy : R.adjoint (s : G) Y = Y) := d.bracket_mem_range (hf hx) (hf hy)
  have ht := hb d.fixedUV.1 d.fixedUV.2
  have hu := hb d.fixedT d.fixedUV.2
  have hv := hb d.fixedT d.fixedUV.1
  rw [← R.adjoint_lie, d.uv] at ht
  rw [← R.adjoint_lie, d.tv] at hu
  rw [← R.adjoint_lie, d.tu, map_neg, neg_mem_iff] at hv
  rw [j_apply, map_add, map_add, map_smul, map_smul, map_smul]
  let M := LinearMap.range d.j
  exact M.add_mem (M.add_mem (M.smul_mem _ ht) (M.smul_mem _ hv)) (M.smul_mem _ hu)

/-- Adjoint action in the coordinates of the derived algebra. -/
def act (g : D) : E →ₗ[ℝ] E :=
  (LinearMap.exists_leftInverse_of_injective d.j (LinearMap.ker_eq_bot.mpr d.injective)).choose ∘ₗ
    (R.adjoint (inc s g)).toLinearMap ∘ₗ d.j

theorem j_act (g : D) (p : E) : d.j (d.act g p) = R.adjoint (inc s g) (d.j p) := by
  let h := LinearMap.exists_leftInverse_of_injective d.j (LinearMap.ker_eq_bot.mpr d.injective)
  change d.j (h.choose (R.adjoint (inc s g) (d.j p))) = _
  obtain ⟨q,hq⟩ := d.adjoint_mem g p
  rw [← hq, show h.choose (d.j q) = q from LinearMap.congr_fun h.choose_spec q]

@[simp] theorem act_one (p : E) : d.act 1 p = p := by
  apply d.injective
  rw [j_act, map_one, map_one]
  rfl

theorem act_mul (g k : D) (p : E) : d.act (g*k) p = d.act g (d.act k p) := by
  apply d.injective
  rw [j_act, map_mul, map_mul, LinearEquiv.mul_apply, j_act, j_act]

def equiv (g : D) : E ≃ₗ[ℝ] E :=
  { d.act g with
    invFun := d.act g⁻¹
    left_inv := fun p => by simp [← act_mul]
    right_inv := fun p => by simp [← act_mul] }

theorem quadratic (g : D) (p : E) :
    rankOneQuadraticForm (-1) (d.act g p) = rankOneQuadraticForm (-1) p := by
  have h := R.lieAlgebraTraceForm_adjoint (inc s g) (d.j p) (d.j p)
  rw [← d.j_act, d.pairing, d.pairing] at h
  have he := mul_left_cancel₀ d.bpos.ne' h
  simp only [rankOneQuadraticForm, Complex.normSq_apply]
  linarith

theorem continuous_act : Continuous (fun x : D × E => d.act x.1 x.2) := by
  let h := LinearMap.exists_leftInverse_of_injective d.j (LinearMap.ker_eq_bot.mpr d.injective)
  have hc : Continuous (fun x : D × E => R.toUnits (inc s x.1)) :=
    R.isEmbedding.continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  exact h.choose.continuous_of_finiteDimensional.comp
    ((((Units.continuous_val.comp hc).mul (continuous_subtype_val.comp
      (d.j.continuous_of_finiteDimensional.comp continuous_snd))).mul
        (Units.continuous_coe_inv.comp hc)).subtype_mk _)

theorem stabilizerT (g : D) : g ∈ R.cartanDescentSubgroup s d.h ↔ d.act g (1,0) = (1,0) := by
  rw [← d.injective.eq_iff, j_act, jT]
  constructor
  · intro hg
    exact R.mem_cartanSubgroup.mp (show g.val ∈ R.cartanSubgroup d.h from hg) _ d.T.2
  · intro hg
    change g.val ∈ R.cartanSubgroup d.h
    apply R.mem_cartanSubgroup.mpr
    intro X hx
    have e := d.adjoint_kernel g _ (root_sub_im_smul_eq_zero d.ha d.ht ⟨X,hx⟩)
    change R.adjoint (inc s g) (X - _ • T₀) = X - _ • T₀ at e
    rw [map_sub, map_smul, hg] at e
    exact sub_left_inj.mp e

theorem stabilizerV (h' : LieSubalgebra ℝ R.lieAlgebra)
    (hh' : ∀ X : R.lieAlgebra, X ∈ h' ↔
      ∃ Z : d.h, d.α Z = 0 ∧ ∃ b : ℝ, X = (Z : R.lieAlgebra) + b • d.V) (g : D) :
    g ∈ R.cartanDescentSubgroup s h' ↔ d.act g (0,1) = (0,1) := by
  rw [← d.injective.eq_iff, j_act, jV]
  change g.val ∈ R.cartanSubgroup h' ↔ _
  rw [R.mem_cartanSubgroup]
  constructor
  · intro hg
    exact hg _ ((hh' _).mpr ⟨0,map_zero _,1,by simp⟩)
  · intro hg X hx
    obtain ⟨Z,hz,b,rfl⟩ := (hh' X).mp hx
    change R.adjoint (inc s g) _ = _
    rw [map_add, map_smul, hg, d.adjoint_kernel g Z hz]

end ImaginaryWall
end Langlands.RealReductive.RealReductiveGroup
