import Langlands.Endoscopy.Cover.EndoscopicSL2Aux

/-! # The elliptic SL₂ matrix extension as a kernel inside the auxiliary L-group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open Data.SL2EllipticTorus Parameter
open scoped Classical
attribute [local instance] auxiliaryTopology

variable {W : Type} [Group W] [TopologicalSpace W] (U : Subgroup W) (hU : U.index = 2)
  {r : W → ℂˣ × ℂˣ} (hr : IsAuxiliaryCocycle U hU r)
local notation "B" => AuxiliaryLGroup U hU
local notation "H" => endoscopicGroup U hU
local notation "A" => inducedAction U hU
local notation "n" => weylHom U hU

/-- Remove the twisting cocycle from the dual coordinates. -/
def untwist (r : W → ℂˣ × ℂˣ) (g : B) : ℂˣ × ℂˣ := g.left / r g.right

include hr in
theorem untwist_continuous : Continuous (untwist U hU r) := by
  have hc : Continuous (fun x : B => (x.left, x.right)) := continuous_induced_dom
  exact hc.fst.div' (hr.1.comp hc.snd)

include hr in
theorem untwist_mul (g h : B) : untwist U hU r (g * h) =
    untwist U hU r g * A g.right (untwist U hU r h) := by
  change (g.left * A g.right h.left) / r (g.right * h.right) =
    g.left / r g.right * A g.right (h.left / r h.right)
  rw [hr.2.2, map_div, div_mul_div_comm]

/-- Projection onto the dual of the central kernel of the auxiliary extension. -/
def auxiliaryProjection : B →ₜ* ℂˣ where
  toMonoidHom := MonoidHom.mk' (fun g : B => (untwist U hU r g).1 * (untwist U hU r g).2) (by
    intro g h
    rw [untwist_mul U hU hr]
    by_cases hg : g.right ∈ U <;> simp [inducedAction, hg] <;> ac_rfl)
  continuous_toFun := (untwist_continuous U hU hr).fst.mul (untwist_continuous U hU hr).snd

theorem auxiliaryProjection_surjective : Function.Surjective (auxiliaryProjection U hU hr) := by
  intro z
  refine ⟨⟨(z, 1), 1⟩, ?_⟩
  change ((z, (1 : ℂˣ)) / r 1).1 * ((z, (1 : ℂˣ)) / r 1).2 = z
  simp [hr.2.1]

local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (auxiliaryProjection U hU hr))

theorem untwist_kernel (g : K) :
    dualHilbert (untwist U hU r g.val).1 = untwist U hU r g.val := by
  have h : (untwist U hU r g.val).1 * (untwist U hU r g.val).2 = 1 := g.property
  exact Prod.ext rfl (inv_eq_of_mul_eq_one_right h)

/-- Recover the matrix from a point of the kernel. -/
def auxiliaryRecover : K →* H :=
  MonoidHom.mk' (fun g : K => ⟨(torus (untwist U hU r g.val).1 * n g.val.right, g.val.right),
    ⟨(untwist U hU r g.val).1, (mul_inv_cancel_right _ _).symm⟩⟩) (by
    intro g h
    refine Subtype.ext (Prod.ext ?_ rfl)
    change torus (untwist U hU r (g.val * h.val)).1 * n (g.val.right * h.val.right) =
      torus (untwist U hU r g.val).1 * n g.val.right *
        (torus (untwist U hU r h.val).1 * n h.val.right)
    have he : torus (A g.val.right (untwist U hU r h.val)).1 =
        n g.val.right * torus (untwist U hU r h.val).1 * (n g.val.right)⁻¹ := by
      rw [weylHom_apply]
      by_cases hg : g.val.right ∈ U
      · simp [hg, inducedAction]
      · have hs : (untwist U hU r h.val).1⁻¹ = (untwist U hU r h.val).2 :=
          congrArg Prod.snd (untwist_kernel U hU hr h)
        simp [hg, inducedAction, weyl_conj_torus, hs]
    rw [untwist_mul U hU hr, Prod.fst_mul, map_mul, he, map_mul]
    group)

theorem auxiliaryRecover_bijective : Function.Bijective (auxiliaryRecover U hU hr) := by
  constructor
  · intro g h he
    have hw : g.val.right = h.val.right := congrArg (fun x : H => x.val.2) he
    have hm : torus (untwist U hU r g.val).1 * n g.val.right =
        torus (untwist U hU r h.val).1 * n h.val.right := congrArg (fun x : H => x.val.1) he
    rw [hw] at hm
    have ht : (untwist U hU r g.val).1 = (untwist U hU r h.val).1 :=
      Units.ext (congrArg (fun x : ComplexGL 3 => x.val 0 0) (mul_right_cancel hm))
    have hc := congrArg dualHilbert ht
    rw [untwist_kernel U hU hr g, untwist_kernel U hU hr h, untwist, untwist, hw] at hc
    exact Subtype.ext (SemidirectProduct.ext (div_left_injective hc) hw)
  · intro g
    obtain ⟨z, hz⟩ := g.property
    have he : torus z * n g.val.2 = g.val.1 := by rw [hz, inv_mul_cancel_right]
    let y : B := ⟨dualHilbert z * r g.val.2, g.val.2⟩
    have hy : untwist U hU r y = dualHilbert z := mul_div_cancel_right _ _
    have hk : y ∈ K := by
      change (untwist U hU r y).1 * (untwist U hU r y).2 = 1
      rw [hy]
      exact mul_inv_cancel z
    refine ⟨⟨y, hk⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    change torus (untwist U hU r y).1 * n g.val.2 = _
    rw [hy]
    exact he

variable [IsTopologicalGroup W] (ho : IsOpen (U : Set W))

/-- The untwisted first coordinate gives a homeomorphism of the kernel with
the matrix endoscopic group. -/
def auxiliaryKernelHomeo : K ≃ₜ* H where
  toMulEquiv := MulEquiv.ofBijective _ (auxiliaryRecover_bijective U hU hr)
  continuous_toFun := by
    have hc : Continuous (fun x : B => (x.left, x.right)) := continuous_induced_dom
    have hw := hc.snd.comp (continuous_subtype_val (p := fun x => x ∈ K))
    exact (((continuous_torus.comp ((untwist_continuous U hU hr).fst.comp continuous_subtype_val)).mul
      ((continuous_weylHom U hU ho).comp hw)).prodMk hw).subtype_mk _
  continuous_invFun := by
    let e := MulEquiv.ofBijective _ (auxiliaryRecover_bijective U hU hr)
    have he (g : H) : (torus (untwist U hU r (e.symm g).val).1 * n (e.symm g).val.right,
        (e.symm g).val.right) = g.val := congrArg Subtype.val (e.apply_symm_apply g)
    have hw (g : H) : (e.symm g).val.right = g.val.2 := congrArg Prod.snd (he g)
    have ht : Continuous (fun g : H => torus (untwist U hU r (e.symm g).val).1) := by
      have he' (g : H) : torus (untwist U hU r (e.symm g).val).1 = g.val.1 * (n g.val.2)⁻¹ := by
        rw [← he g, mul_inv_cancel_right]
      simp_rw [he']
      exact continuous_subtype_val.fst.mul
        ((continuous_weylHom U hU ho).comp continuous_subtype_val.snd).inv
    have hc : Continuous (fun g : H => (untwist U hU r (e.symm g).val).1) :=
      Units.continuous_iff.mpr ⟨(Units.continuous_val.comp ht).matrix_elem 0 0,
        (Units.continuous_val.comp ht).matrix_elem 2 2⟩
    have hl (g : H) : (e.symm g).val.left =
        dualHilbert (untwist U hU r (e.symm g).val).1 * r g.val.2 := by
      rw [untwist_kernel U hU hr, untwist, hw, div_mul_cancel]
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun g : H => ((e.symm g).val.left, (e.symm g).val.right))
    simp_rw [hl, hw]
    exact ((hc.prodMk hc.inv).mul (hr.1.comp continuous_subtype_val.snd)).prodMk
      continuous_subtype_val.snd

/-- The continuous embedding determined by the auxiliary cocycle. -/
def auxiliaryEmbedding : H →ₜ* B where
  toFun g := ((auxiliaryKernelHomeo U hU hr ho).symm g).val
  map_one' := congrArg Subtype.val (map_one (auxiliaryKernelHomeo U hU hr ho).symm)
  map_mul' g h := congrArg Subtype.val (map_mul (auxiliaryKernelHomeo U hU hr ho).symm g h)
  continuous_toFun := continuous_subtype_val.comp (auxiliaryKernelHomeo U hU hr ho).symm.continuous

theorem auxiliaryEmbedding_spec :
    IsAuxiliaryEmbedding U hU r (auxiliaryEmbedding U hU hr ho) := by
  let e := auxiliaryKernelHomeo U hU hr ho
  refine ⟨fun _ _ h => e.symm.injective (Subtype.ext h), ?_⟩
  intro g z hz
  let y : B := ⟨dualHilbert z * r g.val.2, g.val.2⟩
  have hy : untwist U hU r y = dualHilbert z := mul_div_cancel_right _ _
  have hk : y ∈ K := by
    change (untwist U hU r y).1 * (untwist U hU r y).2 = 1
    rw [hy]
    exact mul_inv_cancel z
  suffices he : e ⟨y, hk⟩ = g from congrArg Subtype.val (e.symm_apply_eq.mpr he.symm)
  refine Subtype.ext (Prod.ext ?_ rfl)
  change torus (untwist U hU r y).1 * n g.val.2 = _
  rw [hy]
  exact hz.symm

theorem auxiliaryEmbedding_unique (j : H →ₜ* B) (hj : IsAuxiliaryEmbedding U hU r j) :
    j = auxiliaryEmbedding U hU hr ho := by
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨z, hz⟩ := g.property
  have he : g.val.1 = torus z * n g.val.2 := by rw [hz, inv_mul_cancel_right]
  exact (hj.2 g z he).trans ((auxiliaryEmbedding_spec U hU hr ho).2 g z he).symm

theorem auxiliaryEmbedding_range : Set.range (auxiliaryEmbedding U hU hr ho) = (K : Set B) := by
  let e := auxiliaryKernelHomeo U hU hr ho
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact (e.symm g).property
  · intro hy
    exact ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩

theorem auxiliaryEmbedding_isClosedEmbedding :
    Topology.IsClosedEmbedding (auxiliaryEmbedding U hU hr ho) := by
  refine ⟨Topology.IsEmbedding.subtypeVal.comp
    (auxiliaryKernelHomeo U hU hr ho).symm.toHomeomorph.isEmbedding, ?_⟩
  rw [auxiliaryEmbedding_range]
  exact isClosed_eq (auxiliaryProjection U hU hr).continuous continuous_const

end Langlands.Endoscopy.Cover.EndoscopicSL2
