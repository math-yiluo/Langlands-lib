import Langlands.BushnellKutzko.SplitTypeJacquet.LayerCoordinates
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction

/-! # Reduction of a period-one order in coordinates adapted to a finer chain -/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  (L M : LatticeChain 𝒪[F] F V) (hM : M.period = 1) (h0 : M.lattice 0 = L.lattice 0)
  {d : Fin L.period → ℕ}
  (b : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[F] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ)
  {m : ℕ} (ν : Fin (m + 1) ≃ Σ i : Fin L.period, Fin (d i))

include hM h0

private theorem mem_lattice_coarsening_iff {s : ℕ} (hs : s ≤ 1) (v : V) :
    v ∈ M.lattice (s : ℤ) ↔
      ∀ i, valuation F ((coordBasis L b hϖ ν).repr v i) ≤ 1 ∧
        (s = 1 → valuation F ((coordBasis L b hϖ ν).repr v i) < 1) := by
  have hl : M.lattice (s : ℤ) = L.lattice ((s * L.period : ℕ) : ℤ) := by
    interval_cases s
    · simpa using h0
    · have hm := M.lattice_add_period 0
      have hl := L.lattice_add_period 0
      rw [hM, h0] at hm
      simpa using hm.trans hl.symm
  have hbound : s * L.period ≤ L.period := by
    interval_cases s <;> simp
  rw [hl, mem_lattice_iff_repr L b hϖ hbound]
  simp only [coordBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    Equiv.forall_congr_left ν]
  have hcut (i : (j : Fin L.period) × Fin (d j)) :
      (i.1 : ℕ) < s * L.period ↔ s = 1 := by
    interval_cases s <;> simp [i.1.isLt]
  simp only [hcut, Equiv.apply_symm_apply]

private theorem toLin_mem_coarsening_iff {s : ℕ} (hs : s ≤ 1)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Matrix.toLin (coordBasis L b hϖ ν) (coordBasis L b hϖ ν) X ∈ M.endFiltration (s : ℤ) ↔
      ∀ i j, valuation F (X i j) ≤ 1 ∧ (s = 1 → valuation F (X i j) < 1) := by
  let c := coordBasis L b hϖ ν
  let f := Matrix.toLin c c X
  have hentry (i j : Fin (m + 1)) : c.repr (f (c j)) i = X i j := by
    rw [← LinearMap.toMatrix_apply, show f = Matrix.toLin c c X from rfl,
      LinearMap.toMatrix_toLin]
  have hc (j : Fin (m + 1)) : c j ∈ M.lattice 0 := by
    rw [h0, coordBasis_apply]
    exact L.antitone (by positivity) (liftVec_mem L b (ν j))
  constructor
  · intro hf i j
    have hj : f (c j) ∈ M.lattice (s : ℤ) := by
      simpa only [zero_add] using hf 0 _ (hc j)
    have hi := (mem_lattice_coarsening_iff L M hM h0 b hϖ ν hs _).mp hj i
    change valuation F (c.repr (f (c j)) i) ≤ 1 ∧
      (s = 1 → valuation F (c.repr (f (c j)) i) < 1) at hi
    simpa only [hentry] using hi
  · intro hX
    apply mem_endFiltration_of_lt_period M hϖ
    intro j hj v hv
    have hj0 : j = 0 := by omega
    subst j
    change f v ∈ M.lattice (0 + (s : ℤ))
    rw [zero_add]
    have hv' := (mem_lattice_coarsening_iff L M hM h0 b hϖ ν (Nat.zero_le 1) v).mp hv
    have hcol (j : Fin (m + 1)) : f (c j) ∈ M.lattice (s : ℤ) := by
      apply (mem_lattice_coarsening_iff L M hM h0 b hϖ ν hs _).mpr
      intro i
      change valuation F (c.repr (f (c j)) i) ≤ 1 ∧
        (s = 1 → valuation F (c.repr (f (c j)) i) < 1)
      simpa only [hentry] using hX i j
    have hsum : f v = ∑ j, c.repr v j • f (c j) := by
      conv_lhs => rw [← c.sum_repr v]
      rw [map_sum]
      simp only [map_smul]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => integral_smul_mem M (hv' j).1 (hcol j)

theorem stdToAut_mem_maximalUnits_iff (g : GL (Fin (m + 1)) F) :
    stdToAut L b hϖ ν g ∈ M.unitFiltration 0 ↔ g ∈ Kint F m := by
  rw [LatticeChain.mem_unitFiltration_zero, ← map_inv, coe_stdToAut, coe_stdToAut,
    LatticeChain.mem_order_iff_mem_endFiltration, LatticeChain.mem_order_iff_mem_endFiltration,
    show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    toLin_mem_coarsening_iff L M hM h0 b hϖ ν (Nat.zero_le 1),
    toLin_mem_coarsening_iff L M hM h0 b hϖ ν (Nat.zero_le 1), mem_Kint_iff]
  simp

/-- Coordinates of the period-one unit group, using the basis of the finer chain. -/
def maximalUnitCoordinates : M.unitFiltration 0 ≃* Kint F m := by
  let e := stdToAut L b hϖ ν
  have h : (Kint F m).map e.toMonoidHom = M.unitFiltration 0 := by
    ext g
    rw [Subgroup.mem_map_equiv]
    have hg := (stdToAut_mem_maximalUnits_iff L M hM h0 b hϖ ν (e.symm g)).symm
    change e.symm g ∈ Kint F m ↔ e (e.symm g) ∈ M.unitFiltration 0 at hg
    simpa only [e.apply_symm_apply] using hg
  exact ((e.subgroupMap (Kint F m)).trans (MulEquiv.subgroupCongr h)).symm

@[simp] theorem coe_maximalUnitCoordinates (g : M.unitFiltration 0) :
    (maximalUnitCoordinates L M hM h0 b hϖ ν g : GL (Fin (m + 1)) F) =
      (stdToAut L b hϖ ν).symm g := rfl

/-- Reduction of the period-one unit group in the basis adapted to the finer chain. -/
def maximalReduction : M.unitFiltration 0 →* GeneralLinear (m + 1) 𝓀[F] :=
  (red F m).comp (maximalUnitCoordinates L M hM h0 b hϖ ν).toMonoidHom

theorem maximalReduction_surjective :
    Function.Surjective (maximalReduction L M hM h0 b hϖ ν) :=
  (IntegralReduction.reduction_surjective _ _).comp
    (maximalUnitCoordinates L M hM h0 b hϖ ν).surjective

/-- The determinant of maximal reduction is the residue of the integral determinant. -/
theorem maximalReduction_det (g : M.unitFiltration 0) :
    ∃ a : 𝒪[F]ˣ, ((a : 𝒪[F]) : F) = LinearMap.det (g.val : Module.End F V) ∧
      Matrix.GeneralLinearGroup.det (maximalReduction L M hM h0 b hϖ ν g) =
        Units.map (IsLocalRing.residue 𝒪[F]) a := by
  let x := maximalUnitCoordinates L M hM h0 b hϖ ν g
  let z := (IntegralReduction.integralEquiv 𝒪[F] m).symm x
  refine ⟨Matrix.GeneralLinearGroup.det z, ?_, ?_⟩
  · have hm : (𝒪[F].subtype).mapMatrix z.val =
        LinearMap.toMatrix (coordBasis L b hϖ ν) (coordBasis L b hϖ ν) (g.val : Module.End F V) := by
      have hg : g.val = stdToAut L b hϖ ν x := ((stdToAut L b hϖ ν).apply_symm_apply _).symm
      rw [hg, coe_stdToAut, LinearMap.toMatrix_toLin]
      ext i j
      exact IntegralReduction.integralEquiv_symm_apply_val 𝒪[F] m x i j
    change (𝒪[F].subtype) z.val.det = _
    rw [RingHom.map_det, hm, LinearMap.det_toMatrix]
  · apply Units.ext
    change ((IsLocalRing.residue 𝒪[F]).mapMatrix z.val).det =
      IsLocalRing.residue 𝒪[F] z.val.det
    exact (RingHom.map_det _ _).symm

theorem maximalReduction_ker :
    (maximalReduction L M hM h0 b hϖ ν).ker =
      (M.unitFiltration 1).subgroupOf (M.unitFiltration 0) := by
  ext g
  let x := maximalUnitCoordinates L M hM h0 b hϖ ν g
  have hg : (g : (Module.End F V)ˣ) = stdToAut L b hϖ ν x :=
    ((stdToAut L b hϖ ν).apply_symm_apply _).symm
  have hsub : (g.val : Module.End F V) - 1 =
      Matrix.toLin (coordBasis L b hϖ ν) (coordBasis L b hϖ ν)
        (((x : GL (Fin (m + 1)) F) : Matrix _ _ F) - 1) := by
    rw [hg, coe_stdToAut, map_sub, Matrix.toLin_one]
    rfl
  change red F m x = 1 ↔ g.val ∈ M.unitFiltration 1
  rw [red_eq_one_iff, LatticeChain.mem_unitFiltration, hsub,
    toLin_mem_coarsening_iff L M hM h0 b hϖ ν le_rfl]
  simp only [Matrix.sub_apply, true_implies]
  exact ⟨fun h => ⟨g.property.1, g.property.2.1, fun i j => ⟨(h i j).le, h i j⟩⟩,
    fun h i j => (h.2.2 i j).2⟩

theorem maximalReduction_mem_parabolic_iff {B : BlockShape (m + 1)}
    (hB : ∀ i j, ((ν i).1 : ℕ) < ((ν j).1 : ℕ) ↔ blkOf B j < blkOf B i)
    (g : M.unitFiltration 0) :
    maximalReduction L M hM h0 b hϖ ν g ∈ B.parabolic 𝓀[F] ↔
      g.val ∈ L.unitFiltration 0 := by
  let x := maximalUnitCoordinates L M hM h0 b hϖ ν g
  change red F m x ∈ B.parabolic 𝓀[F] ↔ _
  rw [red_mem_parabolic_iff, ← stdToAut_mem_unitFiltration_zero_iff L b hϖ ν hB,
    show stdToAut L b hϖ ν x = g.val from (stdToAut L b hϖ ν).apply_symm_apply _]

/-- Changing the fine chain and its basis at the same zeroth lattice changes the maximal
reduction by an inner automorphism. -/
theorem maximalReduction_conjugate (L' : LatticeChain 𝒪[F] F V)
    (h0' : M.lattice 0 = L'.lattice 0) {d' : Fin L'.period → ℕ}
    (b' : ∀ i : Fin L'.period, Module.Basis (Fin (d' i)) 𝓀[F] (L'.Layer ((i : ℕ) : ℤ)))
    (ν' : Fin (m + 1) ≃ Σ i : Fin L'.period, Fin (d' i)) :
    ∃ t : GeneralLinear (m + 1) 𝓀[F], ∀ g : M.unitFiltration 0,
      maximalReduction L' M hM h0' b' hϖ ν' g =
        t⁻¹ * maximalReduction L M hM h0 b hϖ ν g * t := by
  let c := coordBasis L b hϖ ν
  let c' := coordBasis L' b' hϖ ν'
  let w := c.equivFun.trans c'.equivFun.symm
  let u : (Module.End F V)ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv w
  have hu (v : V) : w v ∈ M.lattice 0 ↔ v ∈ M.lattice 0 := by
    change w v ∈ M.lattice ((0 : ℕ) : ℤ) ↔ v ∈ M.lattice ((0 : ℕ) : ℤ)
    rw [mem_lattice_coarsening_iff L' M hM h0' b' hϖ ν' (Nat.zero_le 1),
      mem_lattice_coarsening_iff L M hM h0 b hϖ ν (Nat.zero_le 1)]
    have hc (i : Fin (m + 1)) : c'.repr (w v) i = c.repr v i := by
      change c'.equivFun (c'.equivFun.symm (c.equivFun v)) i = c.equivFun v i
      rw [LinearEquiv.apply_symm_apply]
    simp only [c, c'] at hc
    simp only [hc]
  have hmem : u ∈ M.unitFiltration 0 := by
    rw [LatticeChain.mem_unitFiltration_zero, LatticeChain.mem_order_iff_mem_endFiltration,
      LatticeChain.mem_order_iff_mem_endFiltration]
    constructor
    · apply mem_endFiltration_of_lt_period M hϖ
      intro j hj v hv
      have hj0 : j = 0 := by omega
      subst j
      exact (hu v).mpr hv
    · apply mem_endFiltration_of_lt_period M hϖ
      intro j hj v hv
      have hj0 : j = 0 := by omega
      subst j
      change w.symm v ∈ M.lattice 0
      apply (hu _).mp
      rwa [LinearEquiv.apply_symm_apply]
  have hstd (x : GL (Fin (m + 1)) F) :
      stdToAut L' b' hϖ ν' x = u * stdToAut L b hϖ ν x * u⁻¹ := by
    apply Units.ext
    rw [coe_stdToAut L', Units.val_mul, Units.val_mul, coe_stdToAut L]
    ext v
    change Matrix.toLin c' c' (x : Matrix _ _ F) v =
      w (Matrix.toLin c c (x : Matrix _ _ F) (w.symm v))
    apply c'.equivFun.injective
    have hw (v : V) : c'.equivFun (w v) = c.equivFun v :=
      c'.equivFun.apply_symm_apply _
    have hw' : c.equivFun (w.symm v) = c'.equivFun v :=
      c.equivFun.apply_symm_apply _
    rw [hw, Matrix.toLin_apply, Matrix.toLin_apply]
    simp only [← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
    let X : Matrix (Fin (m + 1)) (Fin (m + 1)) F := x
    change X.mulVec (c'.equivFun v) = X.mulVec (c.equivFun (w.symm v))
    rw [hw']
  let a : M.unitFiltration 0 := ⟨u, hmem⟩
  refine ⟨maximalReduction L M hM h0 b hϖ ν a, fun g => ?_⟩
  have hcoord : maximalUnitCoordinates L' M hM h0' b' hϖ ν' g =
      maximalUnitCoordinates L M hM h0 b hϖ ν (a⁻¹ * g * a) := by
    apply Subtype.ext
    apply (stdToAut L b hϖ ν).injective
    rw [coe_maximalUnitCoordinates, coe_maximalUnitCoordinates, MulEquiv.apply_symm_apply]
    have hx := hstd ((stdToAut L' b' hϖ ν').symm g.val)
    rw [MulEquiv.apply_symm_apply] at hx
    change _ = u⁻¹ * g.val * u
    calc
      _ = u⁻¹ * (u * stdToAut L b hϖ ν ((stdToAut L' b' hϖ ν').symm g.val) * u⁻¹) * u := by
        group
      _ = _ := by rw [← hx]
  change red F m (maximalUnitCoordinates L' M hM h0' b' hϖ ν' g) = _
  rw [hcoord]
  change maximalReduction L M hM h0 b hϖ ν (a⁻¹ * g * a) = _
  rw [map_mul, map_mul, map_inv]

end Langlands.BushnellKutzko.SplitTypeJacquet
