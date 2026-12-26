import Langlands.Endoscopy.MW.EllipticExtension
import Langlands.Endoscopy.MW.DualProductProof
import Langlands.Endoscopy.Data.OutProof
import Langlands.Group.Mostow.LieAlgebra
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Existence of an elliptic central translate -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data Data.OutKernel
open Langlands.Group.AlgebraicMatrixPowers Langlands.Group.Mostow
open Langlands.LinearLieGroup NormedSpace
open scoped Matrix Matrix.Norms.Operator _root_.Topology

universe u
namespace EllipticExtension

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

open _root_.Polynomial in
open scoped Matrix.Norms.L2Operator in
private theorem normal_semisimple (A : Matrix (Fin n) (Fin n) ℂ)
    (h : IsStarNormal A) : Module.End.IsSemisimple (Matrix.toLin' A) := by
  classical
  let S := (Matrix.finite_spectrum A).toFinset
  let p : ℂ[X] := ∏ z ∈ S, (X - C z)
  have hp : p.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ e => e)
  have he : aeval A p = 0 := by
    rw [← cfc_polynomial p A h, ← cfc_const_zero ℂ A]
    apply cfc_congr
    intro x hx
    have hx' : x ∈ S := Set.Finite.mem_toFinset _ |>.mpr hx
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hx' (sub_self x)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree ?_
  change aeval (Matrix.toLinAlgEquiv' A) p = 0
  rw [aeval_algHom_apply, he, map_zero]

private theorem conj_fixed {u : ComplexGL n} {X : Mat n} :
    conjLin u X = X ↔ Commute u.val X := by
  rw [conjLin_apply]
  constructor
  · intro h
    have e := congrArg (· * u.val) h
    rwa [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at e
  · intro h
    rw [h.eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Exponentiating a weight relation gives a prescribed multiplier. -/
private theorem weight_exp {X Y : Mat n} {μ : ℂ} (h : X * Y - Y * X = μ • Y) (c : ℂ) :
    conjLin (expUnit _ (c • X)) Y = Complex.exp (c * μ) • Y := by
  let a := algebraMap ℂ (Mat n) (c * μ)
  have he : SemiconjBy Y (c • X + a) (c • X) := by
    rw [SemiconjBy, mul_add, mul_smul_comm, smul_mul_assoc,
      show a = _ from (Algebra.algebraMap_eq_smul_one (c * μ) : a = _),
      mul_smul_comm, mul_one, ← smul_smul, ← smul_add, ← h]
    simp
  have e := he.exp_right.eq
  have hc : Commute (c • X) a := (Algebra.commutes _ _).symm
  rw [exp_add_of_commute hc] at e
  unfold a at e
  rw [← algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    mul_smul_comm] at e
  change exp (c • X) * Y * _ = _
  erw [← e]
  rw [smul_mul_assoc, mul_assoc]
  change _ • (Y * ((expUnit (Mat n) (c • X)).val * _)) = _
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

private theorem exists_weight (hp : IsPolynomiallyDefined G) (hG : IsClosed (G : Set (ComplexGL n)))
    {X : Mat n} (hX : X ∈ lieSubmodule G hG) (hN : IsStarNormal X)
    (hn : ¬ ∀ Y ∈ lieSubmodule G hG, Commute X Y) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∃ Y ∈ lieSubmodule G hG, Y ≠ 0 ∧ X * Y - Y * X = μ • Y := by
  let A := LieAlgebra.ad ℂ (Module.End ℂ (Fin n → ℂ)) (Matrix.toLin' X)
  let V := (lieEnd G hp hG).toSubmodule
  have ha : V ∈ A.invtSubmodule := fun _ h =>
    (lieEnd G hp hG).lie_mem (toLin'_mem_lieEnd hX) h
  have hs : A.IsSemisimple := LieAlgebra.ad_isSemisimple_of_isSemisimple (normal_semisimple X hN)
  have h0 : (A.restrict (show ∀ x ∈ V, A x ∈ V from ha) : Module.End ℂ V) ≠ 0 := by
    intro h
    apply hn
    intro Y hY
    have he := LinearMap.congr_fun h (⟨Matrix.toLin' Y, toLin'_mem_lieEnd hY⟩ : V)
    have e : Matrix.toLin' X * Matrix.toLin' Y - Matrix.toLin' Y * Matrix.toLin' X = 0 :=
      congrArg Subtype.val he
    rw [sub_eq_zero, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.toLin'_mul, ← Matrix.toLin'_mul] at e
    exact Matrix.toLin'.injective e
  have hne := mt (hs.restrict ha).eq_zero_iff_forall_eigenvalue.mpr h0
  push Not at hne
  obtain ⟨μ, hμ, hne⟩ := hne
  obtain ⟨y, hy, hy0⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, hne, LinearMap.toMatrix' y.val, mem_lieEnd.mp y.property, ?_, ?_⟩
  · intro h
    exact hy0 (Subtype.ext (LinearMap.toMatrix'.injective (h.trans (map_zero _).symm)))
  · have e : Matrix.toLin' X * y.val - y.val * Matrix.toLin' X = μ • y.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
    simpa only [map_sub, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_toLin', map_smul] using
      congrArg LinearMap.toMatrix' e

/-- Conjugation by the parameter preserves each weight space of an element
that it fixes. Choose an eigenvector there. -/
private theorem common_weight (hp : IsPolynomiallyDefined G) (hG : IsClosed (G : Set (ComplexGL n)))
    {s : ComplexGL n} (hn : ∀ g ∈ G, s * g * s⁻¹ ∈ G)
    {X : Mat n} (hx : Commute s.val X) {μ : ℂ} {Z : Mat n}
    (hz : Z ∈ lieSubmodule G hG) (hz0 : Z ≠ 0) (he : X * Z - Z * X = μ • Z) :
    ∃ Y ∈ lieSubmodule G hG, Y ≠ 0 ∧ X * Y - Y * X = μ • Y ∧
      ∃ b : ℂ, b ≠ 0 ∧ conjLin s Y = b • Y := by
  let V : Submodule ℂ (Mat n) :=
    { carrier := {Y | Y ∈ lieSubmodule G hG ∧ X * Y - Y * X = μ • Y}
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      add_mem' := fun {Y T} hy ht => ⟨Submodule.add_mem _ hy.1 ht.1, by
        rw [mul_add, add_mul, add_sub_add_comm, hy.2, ht.2, smul_add]⟩
      smul_mem' := fun c Y hy => ⟨complex_smul_mem_lieSubmodule G hp hG Y hy.1 c, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hy.2, smul_comm]⟩ }
  let A : Module.End ℂ V :=
    { toFun := fun Y => ⟨conjLin s Y.val, conjLin_mem_lieSubmodule hG hn Y.property.1, by
        have h := congrArg (conjLin s) Y.property.2
        rwa [map_sub, conjLin_mul, conjLin_mul, conj_fixed.mpr hx, conjLin_complex_smul] at h⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (conjLin_complex_smul _ _ _) }
  have : Nontrivial V := ⟨⟨⟨Z, hz, he⟩, 0, fun e => hz0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨b, hb⟩ := A.exists_eigenvalue
  obtain ⟨y, hy, hy0⟩ := hb.exists_hasEigenvector
  have e : conjLin s y.val = b • y.val := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
  refine ⟨y.val, y.property.1, fun h => hy0 (Subtype.ext h), y.property.2, b, ?_, e⟩
  rintro rfl
  have h := congrArg (conjLin s⁻¹) e
  rw [← conjLin_mul_left, inv_mul_cancel, conjLin_one, zero_smul, map_zero] at h
  exact hy0 (Subtype.ext h)

private def fixedLie (hG : IsClosed (G : Set (ComplexGL n))) (s : ComplexGL n) :
    Submodule ℝ (Mat n) := lieSubmodule G hG ⊓ LinearMap.ker (conjLin s - LinearMap.id)

private theorem mem_fixedLie {hG : IsClosed (G : Set (ComplexGL n))} {s : ComplexGL n} {Y : Mat n} :
    Y ∈ fixedLie hG s ↔ Y ∈ lieSubmodule G hG ∧ Commute s.val Y := by
  rw [fixedLie, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, conj_fixed]

/-- If a central translation cannot enlarge the fixed subspace then each
normal infinitesimal translation commuting with that subspace is central. -/
private theorem central_of_maximal (hp : IsPolynomiallyDefined G)
    (hG : IsClosed (G : Set (ComplexGL n))) (hc : IsConnected (G : Set (ComplexGL n)))
    {s : ComplexGL n} (hn : ∀ g ∈ G, s * g * s⁻¹ ∈ G)
    {X : Mat n} (hx : Commute s.val X) (hX : X ∈ lieSubmodule G hG) (hN : IsStarNormal X)
    (hfix : ∀ c : ℂ, fixedLie hG (expUnit _ (c • X) * s) = fixedLie hG s) :
    expUnit _ X ∈ Subgroup.centralizer (G : Set (ComplexGL n)) := by
  have hcomm : ∀ Y ∈ lieSubmodule G hG, Commute X Y := by
    by_contra h
    obtain ⟨μ, hμ, Z, hZ, hZ0, he⟩ := exists_weight hp hG hX hN h
    obtain ⟨Y, hY, hY0, hw, b, hb, hy⟩ := common_weight hp hG hn hx hZ hZ0 he
    let c := Complex.log b⁻¹ / μ
    have hec : Complex.exp (c * μ) = b⁻¹ := by
      rw [show c = _ from (rfl : c = Complex.log b⁻¹ / μ), div_mul_cancel₀ _ hμ,
        Complex.exp_log (inv_ne_zero hb)]
    have hc' : Y ∈ fixedLie hG (expUnit _ (c • X) * s) := by
      refine mem_fixedLie.mpr ⟨hY, conj_fixed.mp ?_⟩
      rw [conjLin_mul_left, hy, conjLin_complex_smul, weight_exp hw, hec, smul_smul,
        mul_inv_cancel₀ hb, one_smul]
    rw [hfix] at hc'
    have hys := (mem_fixedLie.mp hc').2
    have hxy : Commute Y X := by
      apply commute_of_forall_commute_expUnit_smul
      intro t
      rw [← Complex.coe_smul]
      apply Commute.symm
      apply conj_fixed.mp
      have hyt : Y ∈ fixedLie hG (expUnit _ ((t : ℂ) • X) * s) := (hfix _).symm ▸ hc'
      have he' := conj_fixed.mpr (mem_fixedLie.mp hyt).2
      rwa [conjLin_mul_left, conj_fixed.mpr hys] at he'
    exact hY0 ((smul_eq_zero.mp (hw.symm.trans (sub_eq_zero.mpr hxy.symm.eq))).resolve_left hμ)
  refine Subgroup.mem_centralizer_iff.mpr fun g hg => ?_
  have hm : ∀ g : G, Commute g.val.val X := induction_exp G hG hc
    (P := fun g => Commute g.val.val X) (Commute.one_left _)
    (fun _ _ ha hb => ha.mul_left hb) (fun Y hY g he => by
      rw [he]
      exact (hcomm Y hY).symm.exp_left)
  exact units_commute_iff.mpr (hm ⟨g, hg⟩).exp_right

private theorem component_subset {H J : Subgroup (ComplexGL n)}
    (hH : IsClosed (H : Set (ComplexGL n)))
    (h : ∀ X ∈ lieSubmodule H hH, expUnit _ X ∈ J) :
    connectedComponentIn (H : Set (ComplexGL n)) 1 ⊆ (J : Set (ComplexGL n)) := by
  have ho : IsOpen (J.subgroupOf H : Set H) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    obtain ⟨V, ho, h1, hV⟩ := exists_nhds_one_subset_expUnit_image hH
    have hn := (ho.preimage (continuous_subtype_val (p := (· ∈ H)))).mem_nhds
      (show (1 : H).val ∈ V from h1)
    refine Filter.mem_of_superset hn ?_
    intro u hu
    obtain ⟨X, hX, hx⟩ := hV u.val hu u.property
    change u.val ∈ J
    rw [← hx]
    exact h X hX
  have hcl : IsClopen (J.subgroupOf H : Set H) := ⟨(J.subgroupOf H).isClosed_of_isOpen ho, ho⟩
  rw [connectedComponentIn_eq_image H.one_mem]
  rintro _ ⟨g, hg, rfl⟩
  exact hcl.connectedComponent_subset (J.subgroupOf H).one_mem hg

private theorem poly_inf {H J : Subgroup (ComplexGL n)}
    (hH : IsPolynomiallyDefined H) (hJ : IsPolynomiallyDefined J) :
    IsPolynomiallyDefined (H ⊓ J) := by
  obtain ⟨P, hp⟩ := hH
  obtain ⟨Q, hq⟩ := hJ
  refine ⟨P ∪ Q, fun g => ?_⟩
  rw [Subgroup.mem_inf, hp, hq, Set.forall_mem_union]

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W} {M : DualSubgroup L}

private theorem joint_commute {x : ComplexGL L.n} (hx : x ∈ M.jointCenter)
    {s : ComplexGL L.n} (hs : s * L.twist⁻¹ ∈ M.model.dual) : Commute s x := by
  have h : Commute (s * L.twist⁻¹) x := Subgroup.mem_centralizer_iff.mp hx.1.1.2 _ hs
  have ht : Commute L.twist x := Subgroup.mem_centralizer_iff.mp hx.2 _ (Set.mem_singleton _)
  simpa only [inv_mul_cancel_right] using h.mul_left ht

variable [TopologicalSpace W] {a : W → ComplexGL L.n}

private def H (M : DualSubgroup L) (E : EndoscopicDatum L a) : Subgroup (ComplexGL L.n) :=
  M.jointCenter ⊓ Subgroup.centralizer (E.dual : Set (ComplexGL L.n))

/-- Every direction fixed by the parameter is fixed by any further
translation centralizing the connected endoscopic dual group. -/
private theorem fixed_mono (hG : IsClosed (L.dual : Set (ComplexGL L.n)))
    (E : EndoscopicDatum L a) {x : ComplexGL L.n} (hx : x ∈ H M E) :
    fixedLie hG E.s ≤ fixedLie hG (x * E.s) := by
  intro Y hY
  obtain ⟨hy, hs⟩ := mem_fixedLie.mp hY
  refine mem_fixedLie.mpr ⟨hy, Commute.mul_left ?_ hs⟩
  apply commute_of_forall_commute_expUnit_smul
  intro t
  let f : ℝ → ComplexGL L.n := fun r => expUnit _ (r • Y)
  have hc : Continuous f := (continuous_expUnit _).comp (continuous_id.smul continuous_const)
  have h1 : 1 ∈ Set.range f := ⟨0, Units.ext (by change exp ((0 : ℝ) • Y) = 1; simp)⟩
  have hft : f t ∈ E.dual := by
    change f t ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ E.group}
    rw [E.dual_eq]
    refine (isPreconnected_range hc).subset_connectedComponentIn h1 ?_ (Set.mem_range_self t)
    rintro _ ⟨r, rfl⟩
    exact ⟨hy r, Units.ext (hs.smul_right r).exp_right.eq⟩
  exact units_commute_iff.mp (show Commute (f t) x from
    Subgroup.mem_centralizer_iff.mp hx.2 _ hft).symm

omit [TopologicalSpace W] in
/-- The Lie algebra of any subgroup of the Levi center consists of normal matrices. -/
private theorem lie_normal (hM : M.model.toMatrixLGroup.IsReductiveModel)
    {J : Subgroup (ComplexGL L.n)} (hJ : IsClosed (J : Set (ComplexGL L.n)))
    (hle : J ≤ center M.model.toMatrixLGroup) {X : Mat L.n} (hX : X ∈ lieSubmodule J hJ) :
    IsStarNormal X := by
  have hmc := StandardOutKernel.isClosed_dual hM.1
  have hXm : X ∈ lieSubmodule M.model.dual hmc := fun t => (hle (hX t)).1
  have hstar : ∀ g ∈ M.model.dual, star g ∈ M.model.dual := by
    intro g hg
    obtain ⟨w, hw, he⟩ := hM.2 g hg
    exact (show w = star g from Units.ext he) ▸ hw
  have hst := conjTranspose_mem_lieSubmodule hmc hstar hXm
  constructor
  rw [Matrix.star_eq_conjTranspose]
  apply commute_of_mem_lieSubmodule hJ _ hX
  intro g hg
  apply commute_of_mem_lieSubmodule hmc _ hst
  exact fun u hu => units_commute_iff.mp (Subgroup.mem_centralizer_iff.mp (hle hg).2 u hu)

private theorem central_component (hL : L.toMatrixLGroup.Algebraic)
    (hM : M.model.toMatrixLGroup.IsReductiveModel)
    (E : EndoscopicDatum L a) (hs : E.s * L.twist⁻¹ ∈ M.model.dual)
    (hmax : ∀ x ∈ M.jointCenter,
      Module.finrank ℝ (fixedLie (StandardOutKernel.isClosed_dual hL) (x * E.s)) ≤
      Module.finrank ℝ (fixedLie (StandardOutKernel.isClosed_dual hL) E.s)) :
    connectedComponentIn (H M E : Set (ComplexGL L.n)) 1 ⊆
      (center L.toMatrixLGroup : Set (ComplexGL L.n)) := by
  have hp : IsPolynomiallyDefined (H M E) :=
    poly_inf (poly_inf (poly_inf (poly_inf (isPolynomiallyDefined_dual hM.1)
      (isPolynomiallyDefined_centralizer _)) (isPolynomiallyDefined_centralizer _))
      (isPolynomiallyDefined_centralizer _)) (isPolynomiallyDefined_centralizer _)
  have hH := isClosed_of_isPolynomiallyDefined _ hp
  have hG := StandardOutKernel.isClosed_dual hL
  apply component_subset hH
  intro X hX
  have hmem (c : ℂ) := Langlands.Group.Mostow.expUnit_complex_smul_mem _ hp hH X hX c
  have hm : X ∈ lieSubmodule L.dual hG := fun t => M.le (hX t).1.1.1.1
  have hc : Commute E.s.val X := commute_of_mem_lieSubmodule hH
    (fun g hg => units_commute_iff.mp (joint_commute hg.1 hs).symm) hX
  have hn := lie_normal hM hH (fun _ h => h.1.1.1) hX
  refine ⟨by simpa using hm 1, central_of_maximal (isPolynomiallyDefined_dual hL) hG
    L.connected (fun _ h => E.s_conj_mem_dual h) hc hm hn ?_⟩
  intro c
  exact (Submodule.eq_of_le_of_finrank_le (fixed_mono hG E (hmem c))
    (hmax _ (hmem c).1)).symm

private theorem fixed_of_section (D : EndoscopicDatum M.model a) {x : ComplexGL L.n}
    (hx : x ∈ center M.model.toMatrixLGroup)
    (hc : ∀ p ∈ D.group, Commute p.1 x) : x ∈ M.fixedCenter := by
  refine ⟨hx, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, _, h⟩ := D.split
  have hm : g.1 * (c g.2).1⁻¹ ∈ M.model.dual := by
    have hk := M.group.mul_mem hg (M.group.inv_mem (D.le (h g.2).1))
    have he : g * (c g.2)⁻¹ = (g.1 * (c g.2).1⁻¹, (1 : W)) :=
      Prod.ext rfl (by simp [(h g.2).2])
    rw [he] at hk
    exact hk
  have h₁ : Commute (g.1 * (c g.2).1⁻¹) x := Subgroup.mem_centralizer_iff.mp hx.2 _ hm
  simpa only [inv_mul_cancel_right] using (h₁.mul_left (hc _ (h g.2).1)).eq

/-- The joint center has connected component in the endoscopic dual group.
Its centralizer condition puts the fixed endoscopic center in the Levi. -/
private theorem elliptic_of_central_component (hlev : M.IsJointLevi)
    (D : EndoscopicDatum M.model a) (hd : D.IsElliptic) (E : EndoscopicDatum L a)
    (hs : E.s * L.twist⁻¹ ∈ M.model.dual) (hle : D.group ≤ E.group)
    (hi : (D.dual : Set _) = connectedComponentIn
      {g | g ∈ M.model.dual ∧ g ∈ E.dual} 1)
    (hH : connectedComponentIn (H M E : Set (ComplexGL L.n)) 1 ⊆
      (center L.toMatrixLGroup : Set (ComplexGL L.n))) : E.IsElliptic := by
  have hk : connectedComponentIn (M.jointCenter : Set (ComplexGL L.n)) 1 ⊆
      (E.dual : Set (ComplexGL L.n)) := by
    change _ ⊆ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ E.group}
    rw [E.dual_eq]
    exact connectedComponentIn_mono 1 fun _ h => ⟨M.le h.1.1.1, (joint_commute h hs).eq⟩
  let S := {x | x ∈ E.dual ∧ ∀ p ∈ E.group, MonoidHom.inl (ComplexGL L.n) W x * p =
      p * MonoidHom.inl (ComplexGL L.n) W x}
  have h1 : 1 ∈ S := ⟨E.dual.one_mem, by simp⟩
  have hc {x : ComplexGL L.n} (hx : x ∈ S) : x ∈ Subgroup.centralizer (E.dual : Set _) := by
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    exact congrArg Prod.fst (hx.2 (MonoidHom.inl (ComplexGL L.n) W y) hy).symm
  have hm : connectedComponentIn S 1 ⊆ (D.dual : Set (ComplexGL L.n)) := by
    rw [hi]
    refine connectedComponentIn_mono 1 fun x hx => ⟨?_, hx.1⟩
    unfold DualSubgroup.IsJointLevi at hlev
    rw [hlev]
    exact ⟨E.dual_le hx.1, Subgroup.centralizer_le hk (hc hx)⟩
  have hz : connectedComponentIn S 1 ⊆ (center M.model.toMatrixLGroup : Set (ComplexGL L.n)) := by
    apply Set.Subset.trans _ hd
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn h1) ?_
    intro x hx
    exact ⟨hm hx, fun p hp => (connectedComponentIn_subset S 1 hx).2 p (hle hp)⟩
  apply Set.Subset.trans _ hH
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn h1) ?_
  intro x hx
  have hx' := connectedComponentIn_subset S 1 hx
  have hxz := hz hx
  refine ⟨⟨fixed_of_section D hxz (fun p hp => congrArg Prod.fst (hx'.2 p (hle hp)).symm),
    Subgroup.mem_centralizer_iff.mpr ?_⟩, hc hx'⟩
  rintro _ rfl
  have hxs : Commute E.s x := E.commute_s_of_mem_dual hx'.1
  have hxg : Commute (E.s * L.twist⁻¹) x := Subgroup.mem_centralizer_iff.mp hxz.2 _ hs
  simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right] using (hxg.inv_left.mul_left hxs).eq

private theorem exists_max_rank {I : Type*} [Nonempty I] (f : I → Submodule ℝ (Mat n)) :
    ∃ i, ∀ j, Module.finrank ℝ (f j) ≤ Module.finrank ℝ (f i) := by
  let r i := Module.finrank ℝ (f i)
  have hf : (Set.range r).Finite := (Set.finite_Iic (Module.finrank ℝ (Mat n))).subset <| by
    rintro _ ⟨i, rfl⟩
    exact (f i).finrank_le
  obtain ⟨_, ⟨i, rfl⟩, hmax⟩ := hf.exists_maximal (Set.range_nonempty r)
  exact ⟨i, fun j => le_of_not_gt fun hj => hj.not_ge (hmax (Set.mem_range_self j) hj.le)⟩

end EllipticExtension

open EllipticExtension

theorem ellipticExtensionStatement : EllipticExtensionStatement.{u} := by
  intro W _ _ L M hL hM hlev ho a ha D hd
  obtain ⟨z, hz, hall⟩ := dualProductStatement L M hM ho a ha D
  refine ⟨z, hz, ?_⟩
  intro w hw
  let s (v : M.jointCenter) := v.val * w * z * D.s
  have hG := StandardOutKernel.isClosed_dual hL
  obtain ⟨v, hmax⟩ := exists_max_rank (fun v => fixedLie hG (s v))
  have hvw := M.fixedCenter.mul_mem v.property.1 hw
  obtain ⟨E, he, hec, hep, hle, _, hi, _⟩ := hall _ hvw
  refine ⟨v.val, v.property, E, he, hec, hep, ?_⟩
  have hs : E.s * L.twist⁻¹ ∈ M.model.dual := by
    rw [he, mul_assoc]
    exact M.model.dual.mul_mem (M.model.dual.mul_mem hvw.1.1 hz.1) D.s_mem
  apply elliptic_of_central_component hlev D hd E hs hle hi
  apply central_component hL hM E hs
  intro x hx
  have e : x * E.s = s (⟨x, hx⟩ * v) := by simp only [s, Subgroup.coe_mul, he, mul_assoc]
  rw [e, he]
  exact hmax _

end Langlands.Endoscopy.MW
