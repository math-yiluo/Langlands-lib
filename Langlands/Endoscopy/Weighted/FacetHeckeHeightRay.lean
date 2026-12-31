import Langlands.Endoscopy.Weighted.FacetHeckeGradeTransport
import Langlands.Endoscopy.Weighted.FacetHeckeRayParabolic
import Langlands.Endoscopy.Weighted.FacetHeckeRay
import Langlands.Endoscopy.Weighted.FacetFixerSegment
import Langlands.Endoscopy.Weighted.FacetFaceLeviProof
import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof

/-! # The height and base-vertex comparisons for compatible rays -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Inherited

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y r u w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 15000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {t : Transport R k} {v v₀ p c₀ : ToralPoint D ℚ} {W : Words I} {N : ℕ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {Y : Inherited t S W v₀ e P} {Z : Residual t v}

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "gmUnit" => Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))

omit [FiniteDimensional ℝ V] in
/-- A parabolic element in a compact subgroup translates heights by zero.
Indeed, a positive power lies in the base compact. -/
theorem Parabolic.heightVector_of_compact (J : Y.Parabolic T q)
    (L : Subgroup (rationalPoints Y.C.G))
    (hL : @IsCompact _ (rationalPointTopology F Y.C.G.X) (L : Set (rationalPoints Y.C.G)))
    {y : rationalPoints Y.C.G} (hy : y ∈ L) (hQ : y ∈ (rationalPoints.map J.Q.p).range)
    (g : rationalPoints Y.C.G) : J.heightVector (y * g) = J.heightVector g := by
  let : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
  let : IsTopologicalGroup (rationalPoints Y.C.G) := rationalPoint_isTopologicalGroup F Y.C.G
  have hfin := HarishChandraSchwartz.relIndex_ne_zero_of_open_compact _
    Y.base.model.isOpen_integralPoints_localField L hL
  obtain ⟨n, hn, -, hy'⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hfin hy
  have hmul (x) : J.heightVector (y * x) = J.heightVector y + J.heightVector x := by
    obtain ⟨z, rfl⟩ := hQ
    exact J.heightVector_map_mul z x
  have hpow (m : ℕ) : J.heightVector (y ^ m) = m • J.heightVector y + J.heightVector 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', hmul, ih, succ_nsmul,
        add_comm (m • J.heightVector y) (J.heightVector y), add_assoc]
  have he : J.heightVector (y ^ n) = J.heightVector 1 := by
    unfold Parabolic.heightVector
    rw [show J.Q.height (y ^ n) = J.Q.height 1 from by
      simpa only [one_mul] using J.Q.height_mul_of_mem_integralPoints 1 hy'.1]
  have hz : n • J.heightVector y = 0 := by
    refine add_right_cancel (show _ + J.heightVector 1 = _ + J.heightVector 1 from ?_)
    rw [← hpow, he, zero_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hz
  rw [hmul, (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hn.ne'), zero_add]

variable (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
  (hLift : ∀ m : t.iwahoriWeyl v₀, ∃ y, Y.C.Lifts t m y)
  (hind : ∀ (m : t.iwahoriWeyl v₀) y, Y.C.Lifts t m y →
    (((Y.C.alcoveFixer t c₀).map (MulAut.conj y).toMonoidHom).relIndex
      (Y.C.alcoveFixer t c₀) : ℝ) = t.param c₀ m)

include hN hD hLift hind

omit [FiniteDimensional ℝ V] in
/-- In an alcove facing the base chamber, left translation has the same
height effect as left translation by an element of the grade kernel. -/
theorem Parabolic.heightVector_grade_move (J : Y.Parabolic T q)
    (hc : t.Adapted v₀ c₀ q) (hv : t.Position v) (hp : t.Regular p) (hvp : t.InClosure v p)
    {b : t.iwahoriWeyl v₀} (hbp : t.SameAlcove (b.val c₀) p)
    (hneg : ∀ j : R, t.Occurs v 0 j → (c₀ - v₀) (D.datum.root j) < 0 →
      (p - v) (D.datum.root j) < 0)
    {g : rationalPoints Y.C.G} (hg : g ∈ Y.C.alcoveFixer t p) :
    ∃ k ∈ Y.f.gradeKernel (fun d => Y.realizes.leading_range d hv Y.f),
      ∀ x, J.heightVector (g * x) = J.heightVector (k * x) := by
  let : TopologicalSpace (rationalPoints Y.C.G) := rationalPointTopology F Y.C.G.X
  let : T2Space F := BruhatTits.localField_t2Space F
  let L := Y.C.alcoveFixer t p
  obtain ⟨ν, w, u, s, l, a, hν, hu, he, hl, ha, hx, hdir, hpar⟩ := J.exists_ray hc
  have hL := Chart.isCompact_alcoveFixer hN hD Y.words Y.realizes hp Y.f
  obtain ⟨k, hk, y, hy, heq⟩ := Chart.factor_grade_ray hN hD Y.words Y.realizes Y.f hc.1
    hLift hind hv hp hvp hbp hν hl ha hx (fun j hj h => hneg j hj (hdir j h)) (L.inv_mem hg)
  have hyL : y ∈ L := by simpa using hy 0
  have hyQ := hpar y (HeckeRays.mem_parabolic_of_compact ν u hu hL (x := y) (fun m => by
    rw [he, inv_pow, inv_inv]
    exact hy m))
  refine ⟨k⁻¹, Subgroup.inv_mem _ hk, fun x => ?_⟩
  have hg' : g = y⁻¹ * k⁻¹ := by rw [← mul_inv_rev, ← heq, inv_inv]
  rw [hg', mul_assoc]
  exact J.heightVector_of_compact L hL (L.inv_mem hyL) (Subgroup.inv_mem _ hyQ) _

omit [FiniteDimensional ℝ V] in
/-- In a lower alcove, the full fixer has the same orbit of the base
vertex as the grade kernel at the incident position. -/
theorem At.lower_factor (U : Y.At Z) (h₀ : t.Position v₀) (hc : t.Regular c₀)
    (hv : t.Position v) (hp : t.LowerAlcove v₀ v p)
    {b : t.iwahoriWeyl v₀} (hbp : t.SameAlcove (b.val c₀) p)
    {g : rationalPoints Y.C.G} (hg : g ∈ Y.C.alcoveFixer t p) :
    ∃ k ∈ U.gradeKernel, ∃ z ∈ Y.base.model.integralPoints, g = k * z := by
  obtain ⟨d, hd, hd'⟩ := Y.realizes.exists_direction_sub h₀ hv
  obtain ⟨M, hM, w, hw⟩ := SpecialTame.exists_int_multiple d
  have hfix (τ) (χ) : w (t.weight τ χ) = w χ := by
    apply Int.cast_injective (α := ℚ)
    rw [hw, hw, hd τ χ]
  obtain ⟨ν, hν⟩ := Y.realizes.exists_inApartment w hfix
  obtain ⟨u, hu⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd (-1))
  let s : rationalPoints (GmF).toGrp := (gmUnit).symm u
  have hs : (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd = -1 := by
    rw [show gmUnit s = u from MulEquiv.apply_symm_apply _ _, hu]
    rfl
  obtain ⟨l, a, hl, ha, hx⟩ := ApartmentTranslation.exists_lift Y.realizes hν s hs v₀
  have hl' (j : R) : l (D.datum.root j) = M * (v₀ - v) (D.datum.root j) := by
    rw [hl, hw, hd' j]
  have hm : (1 : ℚ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
  have hm' : (0 : ℚ) < M := by linarith
  have hdir (j : R) (hj : t.Occurs v 0 j) (h : l (D.datum.root j) < 0) :
      (p - v) (D.datum.root j) < 0 := by
    rw [hl' j] at h
    exact hp.2.2 j hj (neg_of_mul_neg_right h hm'.le)
  obtain ⟨k, hk, y, hy, heq⟩ := Chart.factor_grade_ray hN hD Y.words Y.realizes Y.f hc
    hLift hind hv hp.1 hp.2.1 hbp hν hl ha hx hdir hg
  rw [U.gradeKernel_eq_coordinates hv]
  refine ⟨k, hk, y, (Y.base.points y).mpr ?_, heq⟩
  have hle := Y.C.alcoveFixer_le_fixer hv hp.1 hp.2.1
  have hyv : y ∈ Y.C.fixer v := hle (by simpa using hy 0)
  have hy' := (hx v hv).conjugate_fixer (hle (hy 1))
  rw [ha v hv, pow_one] at hy'
  have hyl : y ∈ Y.C.fixer (v + l) := by simpa [mul_assoc] using hy'
  let z := v + (M : ℚ)⁻¹ • l
  have hz : z ∈ segment ℚ v (v + l) :=
    ⟨1 - (M : ℚ)⁻¹, (M : ℚ)⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hm),
      (inv_pos.mpr hm').le, by ring, by unfold z; module⟩
  have hyz : Y.C.Fixes z y := Y.C.fixer_inf_le_of_segment hz ⟨hyv, hyl⟩
  have hroot (j : R) : z (D.datum.root j) = v₀ (D.datum.root j) := by
    unfold z
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hl' j,
      inv_mul_cancel_left₀ hm'.ne', LinearMap.sub_apply]
    ring
  refine ⟨hyz.1, fun d X => ?_⟩
  simpa only [Chart.splitBound, rootDepth, hroot] using hyz.2 d X

end Langlands.Endoscopy.Weighted.Facet.Inherited
