import Langlands.Stabilization.Descent.PGL2Endoscopy
import Langlands.Stabilization.Ordinary.Local.PermutationWeilDetectionProof
import Langlands.Endoscopy.Data.Out
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Langlands.Shimura.Unitary.SignatureDetOneExponential

/-! # The elliptic dual subgroups for split PGL₂ and its torus -/

noncomputable section
namespace Langlands.Stabilization.Descent

open GeometricCoefficients Endoscopy.Data Endoscopy.Parameter
open Global Global.CompletionPadic Endoscopy.TwistedConjugacy

namespace PGL2Involution

set_option maxHeartbeats 1600000 in
/-- A single trivial permutation coordinate detects the global character. -/
private theorem detect {S : Endoscopy.Global.Setting ℚ} (M : S.WeilModel)
    (χ : S.W → ℂˣ) (hc : Continuous χ) (hm : ∀ x y, χ (x * y) = χ x * χ y)
    (hl : ∀ (v : FinitePlace ℚ) w, χ (S.localization (.inr v) w) = 1) :
    ∀ w, χ w = 1 := by
  choose e he using M.finite
  let θ (v : FinitePlace ℚ) : Weil.Local.localWeilGroup (padicField v) →ₜ* M.system.WeilGroup :=
    (ContinuousMonoidHom.toContinuousMonoidHom M.identify).comp
      ((S.localization (.inr v)).comp (ContinuousMonoidHom.toContinuousMonoidHom (e v)))
  let K : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ) := ⊥
  let A := Unit → ℂˣ
  let := trivialAction M.system.WeilGroup A
  let := trivialAction (K ≃ₐ[ℚ] K) A
  let := trivialAction (K ≃ₐ[ℚ] K) Unit
  let z : Cocycle M.system.WeilGroup A := ⟨fun x _ => χ (M.identify.symm x), by
    intro x y
    funext i
    exact (congrArg χ (map_mul M.identify.symm x y)).trans (hm _ _)⟩
  have hz : Continuous z.val := continuous_pi fun _ => hc.comp M.identify.symm.continuous
  have ht : Quotient.mk (cohomologySetoid M.system.WeilGroup A) z = neutral M.system.WeilGroup A := by
    apply (Ordinary.Local.permutationWeilDetection M.classes ℚ (AlgebraicClosure ℚ)
      M.restriction M.system M.surjective θ (fun v => (he v).2) K A Unit
      (ContinuousMulEquiv.refl A) (fun _ _ _ => rfl) (fun _ _ => rfl) z hz).1.mp
    refine Filter.Eventually.of_forall fun v _ => ⟨1, fun g => ?_⟩
    change z.val (θ v g) = (1 : A)⁻¹ * 1
    rw [inv_mul_cancel]
    funext i
    change χ (M.identify.symm (M.identify (S.localization (.inr v) (e v g)))) = 1
    rw [M.identify.symm_apply_apply, hl]
  rw [eq_comm, neutral, Quotient.eq] at ht
  obtain ⟨a, ha⟩ := ht
  intro w
  have h : z.val (M.identify w) = a⁻¹ * 1 * a := ha _
  rw [mul_one, inv_mul_cancel] at h
  have h' : χ (M.identify.symm (M.identify w)) = 1 := congrFun h ()
  rwa [M.identify.symm_apply_apply] at h'

variable {X : Triplet ℚ}

private theorem identity_lift (hX : SplitDual X) (w : X.base.W) :
    (1, w) ∈ X.L.group :=
  (hX.2.2.2 _).mpr Matrix.det_one

/-- Transvections in the dual group force a central matrix to be scalar. -/
private theorem central_scalar (hX : SplitDual X) (z : ComplexGL X.L.n)
    (hz : z ∈ center X.L.toMatrixLGroup) (i : Fin X.L.n) :
    Matrix.scalar (Fin X.L.n) (z.val i i) = z.val := by
  have hs : z.val ∈ Set.range (Matrix.scalar (Fin X.L.n)) := by
    apply Matrix.mem_range_scalar_of_commute_transvectionStruct
    intro t
    let g : ComplexGL X.L.n := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩
    have hg : g ∈ X.L.dual := (hX.2.2.2 (g, 1)).mpr t.det
    exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp hz.2 g hg)
  obtain ⟨a, ha⟩ := hs
  simp [← ha]

set_option maxHeartbeats 1000000 in
private theorem split_cocycle (hX : SplitDual X) (M : X.base.WeilModel) (D : X.Datum) :
    D.cocycle = 1 := by
  have hc : IsCocycle X.L.toMatrixLGroup D.cocycle := D.cocycle_eq ▸ D.datum.isCocycle
  have hm (x y : X.base.W) : D.cocycle (x * y) = D.cocycle x * D.cocycle y := by
    simpa using hc.2.2 (1, x) (identity_lift hX x) y
  have hl (v : FinitePlace ℚ) (w : X.base.Wv (.inr v)) :
      D.cocycle (X.base.localization (.inr v) w) = 1 := by
    obtain ⟨z, _, hz⟩ := D.locallyCohomologous (.inr v)
    have he := hz (1, w) (identity_lift hX (X.base.localization (.inr v) w))
    simpa [hX.2.1] using! he
  let i : Fin X.L.n := ⟨0, by rw [hX.2.2.1]; decide⟩
  let r (w : X.base.W) := (D.cocycle w).val i i
  have hr (w) : Matrix.scalar (Fin X.L.n) (r w) = (D.cocycle w).val :=
    central_scalar hX _ (hc.2.1 w) i
  have hn (w) : r w ≠ 0 := by
    have hd : (D.cocycle w).val.det = 1 :=
      (hX.2.2.2 (D.cocycle w, 1)).mp (hc.2.1 w).1
    rw [← hr, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hX.2.2.1] at hd
    exact fun h => by simp [h] at hd
  let χ (w) := Units.mk0 (r w) (hn w)
  have hcont : Continuous χ := Units.isEmbedding_val₀.continuous_iff.mpr
    ((Units.continuous_val.comp hc.1).matrix_elem i i)
  have hmul (x y) : χ (x * y) = χ x * χ y := by
    apply Units.ext
    change r (x * y) = r x * r y
    let : Nonempty (Fin X.L.n) := ⟨i⟩
    apply (Matrix.scalar_inj (n := Fin X.L.n)).mp
    rw [map_mul, hr, hr, hr, hm, Units.val_mul]
  have hloc (v : FinitePlace ℚ) w : χ (X.base.localization (.inr v) w) = 1 := by
    apply Units.ext
    change (D.cocycle (X.base.localization (.inr v) w)).val i i = 1
    rw [hl, Units.val_one, Matrix.one_apply_eq]
  funext w
  have hw : r w = 1 := congrArg Units.val (detect M χ hcont hmul hloc w)
  apply Units.ext
  rw [← hr, hw, map_one]
  rfl

private theorem full_dual (D : X.Datum) (h : ∀ g ∈ X.L.dual, D.datum.s * g = g * D.datum.s) :
    D.datum.dual = X.L.dual := by
  refine le_antisymm D.datum.dual_le fun g hg => D.datum.mem_dual_iff.mpr ?_
  have hc : IsConnected (X.L.dual : Set (ComplexGL X.L.n)) := X.L.connected
  refine hc.isPreconnected.subset_connectedComponentIn X.L.dual.one_mem ?_ hg
  exact fun a ha => ⟨ha, h a ha⟩

open LinearLieGroup NormedSpace
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 1000000 in
/-- The trace-zero part of `s` exponentiates in the fixed centre of the datum.
Ellipticity forces its derivative to centralize the ambient dual. -/
private theorem split_dual (hX : SplitDual X) (D : X.Datum) (hc : D.cocycle = 1)
    (he : D.datum.IsElliptic) : D.datum.dual = X.L.dual := by
  let s := D.datum.s
  let a := s.val.trace / 2
  let Y := s.val - a • (1 : Matrix (Fin X.L.n) (Fin X.L.n) ℂ)
  have hy : Y.trace = 0 := by
    simp only [Y, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      hX.2.2.1, Nat.cast_ofNat, smul_eq_mul, a]
    ring
  let f : ℝ → ComplexGL X.L.n := fun t => expUnit _ (t • Y)
  have hf : Continuous f := (continuous_expUnit _).comp (continuous_id.smul continuous_const)
  have h1 : 1 ∈ Set.range f := ⟨0, Units.ext (by change exp ((0 : ℝ) • Y) = 1; simp)⟩
  have comm (g : ComplexGL X.L.n) (hg : g * s = s * g) (t : ℝ) : g * f t = f t * g := by
    have hgs : Commute g.val s.val := congrArg Units.val hg
    have hgy : Commute g.val Y := hgs.sub_right ((Commute.one_right _).smul_right a)
    exact Units.ext (hgy.smul_right t).exp_right.eq
  have hd (t : ℝ) : f t ∈ D.datum.dual := by
    apply D.datum.mem_dual_iff.mpr
    refine (isPreconnected_range hf).subset_connectedComponentIn h1 ?_ (Set.mem_range_self t)
    rintro _ ⟨u, rfl⟩
    refine ⟨(hX.2.2.2 (f u, 1)).mpr ?_, comm s rfl u⟩
    exact Shimura.det_exp_eq_one_of_trace_eq_zero (u • Y) (by rw [Matrix.trace_smul, hy, smul_zero])
  have hz (t : ℝ) : f t ∈ center X.L.toMatrixLGroup := by
    apply he
    refine (isPreconnected_range hf).subset_connectedComponentIn h1 ?_ (Set.mem_range_self t)
    rintro _ ⟨u, rfl⟩
    refine ⟨hd u, fun x hx => Prod.ext ?_ (show 1 * x.2 = x.2 * 1 by simp)⟩
    have hx' := D.datum.conj x hx
    rw [D.cocycle_eq.trans hc, Pi.one_apply, Prod.mk_one_one, one_mul,
      mul_inv_eq_iff_eq_mul] at hx'
    exact (comm x.1 (congrArg Prod.fst hx').symm u).symm
  apply full_dual D
  intro g hg
  have hgY : Commute g.val Y := by
    apply commute_of_forall_commute_exp
    intro t
    exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp (hz t).2 g hg)
  have hgs := hgY.add_right ((Commute.one_right g.val).smul_right a)
  unfold Y at hgs
  rw [sub_add_cancel] at hgs
  exact Units.ext hgs.symm.eq

end PGL2Involution

open PGL2Involution

/-- A split datum has trivial cocycle and, if elliptic, full dual.
For the torus every datum has full dual. -/
theorem pgl2Endoscopy : PGL2EndoscopyStatement := by
  constructor
  · rintro X hX ⟨M⟩ D
    have hc := split_cocycle hX M D
    exact ⟨hc, split_dual hX D hc⟩
  · intro X hX D
    have hs := D.datum.s_mem
    have ht : X.L.twist = 1 := hX.1
    rw [ht, inv_one, mul_one] at hs
    exact full_dual D fun g hg => (hX.2.2 _ hs g hg).eq

end Langlands.Stabilization.Descent
