import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.GroupScheme.Lie.AffineBracketMatrix
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.GroupScheme.Lie.WeightSpaceBracket

/-! # One integral structure constant for brackets of Weyl conjugates of simple root operators

For integral `SL₂`-data `S` and `S'` of two based root data with matched Cartan integers, and
words `w_a, w_b, w_d` and simple roots `i_a, i_b, i_d` with
`s_{w_a} α_{i_a} + s_{w_b} α_{i_b} = s_{w_d} α_{i_d}`, the commutator of the integral matrices
`X_a = n_{w_a} E_{i_a} n_{w_a}⁻¹` and `X_b` is an integral multiple `N • X_d`, with the same
integer `N` for the matched data `S'`.
-/

noncomputable section

open Matrix

namespace Langlands.Endoscopy.Weighted.PinnedWordSign

open Langlands.GroupScheme.SplitExistence

universe u v

/-- The component of `lieSpan` of weight `-α i` is the line `ℚ • f i`. -/
theorem exists_eq_smul_f_of_isWtHom {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [DecidableEq W] {wt : ι → W} {κ : Type*} [Fintype κ] [DecidableEq κ] (G : LieGens wt κ)
    {x : Matrix ι ι ℚ} (hx : x ∈ G.lieSpan) (i : κ) (hxw : IsWtHom wt (-G.α i) x) :
    ∃ q : ℚ, x = q • G.f i := by
  have : x ∈ ℚ ∙ G.f i := by
    refine G.lieSpan_le_of_wt (fun A hA => ?_) (fun A hA => ?_) (fun h => ?_) hx hxw
    · rcases hA.eq_of_eq_smul G.coeff_inj i (-1) (by rw [neg_one_smul]) with ⟨-, h⟩ | rfl
      · exact absurd h (by decide)
      · exact zero_mem _
    · rcases hA.eq_of_eq_smul G.coeff_inj_neg i 1 (one_smul _ _).symm with ⟨rfl, -⟩ | rfl
      · exact Submodule.mem_span_singleton_self _
      · exact zero_mem _
    · exact absurd (neg_eq_zero.mp h) (G.α_ne_zero i)
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨q, hq.symm⟩

section Joint

open Classical

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (S : SimpleRootData P b)
  {J' X' Y' : Type v} [AddCommGroup X'] [AddCommGroup Y'] {P' : RootDatum J' X' Y'}
  {b' : P'.Base} (S' : SimpleRootData P' b') (β : b.support ≃ b'.support)

/-- The sum of two Weyl images of simple roots has the same expansion in the simple roots of
two matched data. -/
theorem weylWord_add_map (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c))
    (wa wb wd : List b.support) (ia ib id : b.support)
    (h : weylWord P b wa (P.root ia) + weylWord P b wb (P.root ib) =
      weylWord P b wd (P.root id)) :
    weylWord P' b' (wa.map β) (P'.root (β ia)) + weylWord P' b' (wb.map β) (P'.root (β ib)) =
      weylWord P' b' (wd.map β) (P'.root (β id)) := by
  obtain ⟨ca, hca, hca'⟩ := exists_coeff_word β hC wa ia
  obtain ⟨cb, hcb, hcb'⟩ := exists_coeff_word β hC wb ib
  obtain ⟨cd, hcd, hcd'⟩ := exists_coeff_word β hC wd id
  have hsum : ∑ a, (ca + cb) a • P.root a = ∑ a, cd a • P.root a := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hca, ← hcb, ← hcd, h]
  rw [hca', hcb', hcd', ← coeff_eq_of_sum_eq hsum]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- **One structure constant for two data.** If
`s_{w_a} α_{i_a} + s_{w_b} α_{i_b} = s_{w_d} α_{i_d}`, then the commutator of
`n_{w_a} E_{i_a} n_{w_a}⁻¹` and `n_{w_b} E_{i_b} n_{w_b}⁻¹` is `N • n_{w_d} E_{i_d} n_{w_d}⁻¹`
for an integer `N`, and the same integer works for the matched data `S'`. -/
theorem exists_bracket (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c))
    (wa wb wd : List b.support) (ia ib id : b.support)
    (h : weylWord P b wa (P.root ia) + weylWord P b wb (P.root ib) =
      weylWord P b wd (P.root id)) :
    ∃ N : ℤ,
      (S.wordMat wa * S.E ia 1 * S.wordMatInv wa) * (S.wordMat wb * S.E ib 1 * S.wordMatInv wb) -
          (S.wordMat wb * S.E ib 1 * S.wordMatInv wb) *
            (S.wordMat wa * S.E ia 1 * S.wordMatInv wa) =
        N • (S.wordMat wd * S.E id 1 * S.wordMatInv wd) ∧
      (S'.wordMat (wa.map β) * S'.E (β ia) 1 * S'.wordMatInv (wa.map β)) *
            (S'.wordMat (wb.map β) * S'.E (β ib) 1 * S'.wordMatInv (wb.map β)) -
          (S'.wordMat (wb.map β) * S'.E (β ib) 1 * S'.wordMatInv (wb.map β)) *
            (S'.wordMat (wa.map β) * S'.E (β ia) 1 * S'.wordMatInv (wa.map β)) =
        N • (S'.wordMat (wd.map β) * S'.E (β id) 1 * S'.wordMatInv (wd.map β)) := by
  have h' := weylWord_add_map β hC wa wb wd ia ib id h
  set Xa := S.wordMat wa * S.E ia 1 * S.wordMatInv wa with hXa
  set Xb := S.wordMat wb * S.E ib 1 * S.wordMatInv wb with hXb
  set Xa' := S'.wordMat (wa.map β) * S'.E (β ia) 1 * S'.wordMatInv (wa.map β) with hXa'
  set Xb' := S'.wordMat (wb.map β) * S'.E (β ib) 1 * S'.wordMatInv (wb.map β) with hXb'
  set Z := S.wordMatInv wd * (Xa * Xb - Xb * Xa) * S.wordMat wd with hZ
  set Z' := S'.wordMatInv (wd.map β) * (Xa' * Xb' - Xb' * Xa') * S'.wordMat (wd.map β)
    with hZ'
  have hmem : (bd Z Z').map (Int.castRingHom ℚ) ∈ (jointGens S S' β hC).lieSpan := by
    have := joint_wordMatInv_conj_mem S S' β hC wd
      ((jointGens S S' β hC).matAd_mem
        (joint_wordMat_conj_mem S S' β hC wa ((jointGens S S' β hC).e_mem ia))
        (joint_wordMat_conj_mem S S' β hC wb ((jointGens S S' β hC).e_mem ib)))
    convert this using 1
    rw [matAd_apply]
    simp only [hZ, hZ', hXa, hXb, hXa', hXb', jointGens_e, ← Matrix.map_mul,
      ← Matrix.map_sub _ (map_sub (Int.castRingHom ℚ)), bd_mul, bd_sub]
  have hwt : IsWtHom (jointWt S S' β) ((jointGens S S' β hC).α id)
      ((bd Z Z').map (Int.castRingHom ℚ)) := by
    rw [bd_map _ _ _ (map_zero _), jointGens_α]
    refine isWtHom_bd S S' β (μ := P.root id) (μ' := P'.root (β id)) ?_ ?_ rfl
      (mkL_root β id).symm
    · have := S.isWtHom_wordMatInv_conj wd
        ((S.isWtHom_wordMat_conj wa ((S.isWtHom_E ia 1).map (Int.castRingHom ℚ))).commutator
          (S.isWtHom_wordMat_conj wb ((S.isWtHom_E ib 1).map (Int.castRingHom ℚ))))
      rw [one_smul, one_smul, h, LinearEquiv.symm_apply_apply] at this
      simpa only [hZ, hXa, hXb, Matrix.map_mul, Matrix.map_sub _ (map_sub (Int.castRingHom ℚ))]
        using this
    · have := S'.isWtHom_wordMatInv_conj (wd.map β)
        ((S'.isWtHom_wordMat_conj (wa.map β)
          ((S'.isWtHom_E (β ia) 1).map (Int.castRingHom ℚ))).commutator
          (S'.isWtHom_wordMat_conj (wb.map β) ((S'.isWtHom_E (β ib) 1).map (Int.castRingHom ℚ))))
      rw [one_smul, one_smul, h', LinearEquiv.symm_apply_apply] at this
      simpa only [hZ', hXa', hXb', Matrix.map_mul,
        Matrix.map_sub _ (map_sub (Int.castRingHom ℚ))] using this
  obtain ⟨q, hq⟩ := (jointGens S S' β hC).exists_eq_smul_e_of_isWtHom hmem id hwt
  rw [jointGens_e, bd_map _ _ _ (map_zero _), bd_map _ _ _ (map_zero _), bd_smul,
    bd_eq_iff] at hq
  obtain ⟨N, hqN, hZN⟩ := exists_int_of_map_eq_smul (S.E_one_map_ne_zero id) hq.1
  obtain ⟨N', hqN', hZN'⟩ := exists_int_of_map_eq_smul (S'.E_one_map_ne_zero (β id)) hq.2
  have hNN : N' = N := by exact_mod_cast hqN'.symm.trans hqN
  rw [hNN] at hZN'
  refine ⟨N, ?_, ?_⟩
  · rw [eq_conj_of_conj_eq (S.wordMat_mul_wordMatInv wd) (Z := Xa * Xb - Xb * Xa)
      (A := N • S.E id 1) hZN, Matrix.mul_smul, Matrix.smul_mul]
  · rw [eq_conj_of_conj_eq (S'.wordMat_mul_wordMatInv (wd.map β)) (Z := Xa' * Xb' - Xb' * Xa')
      (A := N • S'.E (β id) 1) hZN', Matrix.mul_smul, Matrix.smul_mul]

/-- **One integer for the Weyl conjugate of a simple root operator.** The conjugate
`n_i E_i n_i⁻¹` is an integral multiple `z • F_i`, with the same integer `z` for the matched
data `S'`. -/
theorem exists_weylConj_E (hC : ∀ a c : b.support, P.pairing a c = P'.pairing (β a) (β c))
    (i : b.support) :
    ∃ z : ℤ, S.weylMat i * S.E i 1 * S.weylMatInv i = z • S.F i 1 ∧
      S'.weylMat (β i) * S'.E (β i) 1 * S'.weylMatInv (β i) = z • S'.F (β i) 1 := by
  set Z := S.weylMat i * S.E i 1 * S.weylMatInv i with hZ
  set Z' := S'.weylMat (β i) * S'.E (β i) 1 * S'.weylMatInv (β i) with hZ'
  have hmem : (bd Z Z').map (Int.castRingHom ℚ) ∈ (jointGens S S' β hC).lieSpan := by
    have := joint_weylMat_conj_mem S S' β hC i ((jointGens S S' β hC).e_mem i)
    convert this using 1
    simp only [hZ, hZ', jointGens_e, ← Matrix.map_mul, bd_mul]
  have hwt : IsWtHom (jointWt S S' β) (-(jointGens S S' β hC).α i)
      ((bd Z Z').map (Int.castRingHom ℚ)) := by
    rw [bd_map _ _ _ (map_zero _), jointGens_α]
    refine isWtHom_bd S S' β (μ := -P.root i) (μ' := -P'.root (β i)) ?_ ?_ (map_neg _ _)
      (by rw [map_neg, mkL_root])
    · have := S.isWtHom_weylMat_conj i ((S.isWtHom_E i 1).map (Int.castRingHom ℚ))
      rw [one_smul, RootPairing.reflection_apply_self] at this
      simpa only [hZ, Matrix.map_mul] using this
    · have := S'.isWtHom_weylMat_conj (β i) ((S'.isWtHom_E (β i) 1).map (Int.castRingHom ℚ))
      rw [one_smul, RootPairing.reflection_apply_self] at this
      simpa only [hZ', Matrix.map_mul] using this
  obtain ⟨q, hq⟩ := exists_eq_smul_f_of_isWtHom (jointGens S S' β hC) hmem i hwt
  have hf : (jointGens S S' β hC).f i = (bd (S.F i 1) (S'.F (β i) 1)).map (Int.castRingHom ℚ) :=
    rfl
  rw [hf, bd_map _ _ _ (map_zero _), bd_map _ _ _ (map_zero _), bd_smul, bd_eq_iff] at hq
  obtain ⟨z, hqz, hZz⟩ := exists_int_of_map_eq_smul (S.F_one_map_ne_zero i) hq.1
  obtain ⟨z', hqz', hZz'⟩ := exists_int_of_map_eq_smul (S'.F_one_map_ne_zero (β i)) hq.2
  have hzz : z' = z := by exact_mod_cast hqz'.symm.trans hqz
  rw [hzz] at hZz'
  exact ⟨z, hZz, hZz'⟩

end Joint

/-! ### Brackets of word images of pinned root vectors -/

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GroupScheme Nonstandard
open Langlands.Endoscopy.Weighted.Facet Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj GeometricLie Classical Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Model

variable {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
  {p : SplitPinning H} [p.rootDatum.IsReduced] (S : SimpleRootData p.rootDatum p.base)
  (Mc : (S.toChevalleyLieData.toChevalleyData).ChevGroup E)

local instance : IsAffineHom Mc.H.X.hom := Mc.affine
local instance : IsAffine Mc.H.X.left := isAffine_of_isAffineHom Mc.H.X.hom
local instance : Smooth Mc.H.X.hom := Mc.smooth

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the matrix coordinates of a Chevalley model the Lie bracket is the matrix commutator. -/
theorem lieMat_lie (x y : Additive (lieKernel Mc.H E)) :
    Mc.lieMat E ⁅x, y⁆ = Mc.lieMat E x * Mc.lieMat E y - Mc.lieMat E y * Mc.lieMat E x := by
  let m := (GeneralLinear.DualNumber.pointKernelLieEquiv
    (n := Fin (S.toChevalleyLieData.toChevalleyData).n) (R := CommRingCat.of E)
    (A := E)).symm.toLieHom.comp (Lie.targetMapLieHom Mc.i E)
  change m ⁅x, y⁆ = m x * m y - m y * m x
  rw [LieHom.map_lie, Ring.lie_def]

/-- The bracket of two word images of pinned simple root vectors has the commutator of the
integral matrices `n_w E_i n_w⁻¹` in the Chevalley model. -/
theorem lieMat_word_bracket (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (wa wb : List p.base.support) (ia ib : p.base.support) :
    Mc.lieMat E (Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.inv E
      ⁅adjoint H E (wa.map m.simpleLift).prod (p.pinning.rootVector ia),
        adjoint H E (wb.map m.simpleLift).prod (p.pinning.rootVector ib)⁆) =
      ((S.wordMat wa * S.E ia 1 * S.wordMatInv wa) * (S.wordMat wb * S.E ib 1 * S.wordMatInv wb) -
        (S.wordMat wb * S.E ib 1 * S.wordMatInv wb) *
          (S.wordMat wa * S.E ia 1 * S.wordMatInv wa)).map (Int.castRingHom E) := by
  rw [Lie.targetMapLinear_lie, lieMat_lie S Mc, lieMat_word_rootVector S Mc m hE,
    lieMat_word_rootVector S Mc m hE, Matrix.map_sub _ (map_sub _)]
  simp only [Matrix.map_mul]

local instance gaAffine : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of E) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of E) 1

/-- The negative map of Kostant root maps with unit coefficients has the integral matrix `F_a`
in the Chevalley model. -/
theorem lieMat_neg (m : KostantRootMaps p (fun _ => 1)) (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0)
    (a : p.base.support) :
    Mc.lieMat E (Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.inv E
      (Lie.targetMapLinear (m.neg a) E (LocalSplitCell.gaEpsilon E))) =
      (S.F a 1).map (Int.castRingHom E) := by
  have hg : (LocalSplitCell.gaEpsilon E : Additive (lieKernel
      (VectorGroup.groupScheme (CommRingCat.of E) 1) E)) = VectorGroup.standardEpsilon E :=
    gaEpsilon_eq_standardEpsilon
  rw [neg_eq_chevalley_one m Mc a hE, hg]
  change Mc.lieMat E (Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.inv E
    (Lie.targetMapLinear (Mc.u (p.rootDatum.reflectionPerm a a) ≫ (p.chevalleyIso Mc).groupIso.hom)
      E (VectorGroup.standardEpsilon E))) = _
  rw [show Lie.targetMapLinear (p.chevalleyIso Mc).groupIso.inv E
      (Lie.targetMapLinear (Mc.u (p.rootDatum.reflectionPerm a a) ≫
        (p.chevalleyIso Mc).groupIso.hom) E (VectorGroup.standardEpsilon E)) =
      Lie.targetMapLinear ((Mc.u (p.rootDatum.reflectionPerm a a) ≫
        (p.chevalleyIso Mc).groupIso.hom) ≫ (p.chevalleyIso Mc).groupIso.inv) E
          (VectorGroup.standardEpsilon E) by
      rw [Lie.targetMapLinear_comp (Mc.u (p.rootDatum.reflectionPerm a a) ≫
        (p.chevalleyIso Mc).groupIso.hom), LinearMap.comp_apply],
    Category.assoc, Iso.hom_inv_id, Category.comp_id, targetMapLinear_u_standardEpsilon,
    Mc.lieMat_rootLie]
  change ((S.rootOp _) 1).map (Int.castRingHom E) = _
  rw [SimpleRootData.rootOp_reflectionPerm_self]

include Mc in
/-- If `n_a E_a n_a⁻¹ = z • F_a`, the pinned simple lift carries the pinned root vector to
`z` times the tangent vector of the negative map. -/
theorem adjoint_simpleLift_rootVector (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (a : p.base.support) {z : ℤ}
    (hz : S.weylMat a * S.E a 1 * S.weylMatInv a = z • S.F a 1) :
    adjoint H E (m.simpleLift a) (p.pinning.rootVector a) =
      z • Lie.targetMapLinear (m.neg a) E (LocalSplitCell.gaEpsilon E) := by
  apply lieMat_targetMapLinear_injective S Mc
  have h := lieMat_word_rootVector S Mc m hE [a] a
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  simp only
  rw [h, map_zsmul, map_zsmul, lieMat_neg S Mc m hE a]
  simp only [SimpleRootData.wordMat, SimpleRootData.wordMatInv, Matrix.mul_one, Matrix.one_mul,
    hz, map_int_zsmul]

end Model

/-- The adjoint action of a point has trivial kernel. -/
theorem eq_zero_of_adjoint_eq_zero {E : Type u} [Field E]
    {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
    (g : Lie.AffinePoints H E) {x : Additive (lieKernel H E)} (h : adjoint H E g x = 0) :
    x = 0 := by
  have e : adjoint H E g⁻¹ (adjoint H E g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← e, h, map_zero]

/-- **One integer for the coroot bracket in two pinned groups.** The bracket of a pinned simple
root vector with its image under the pinned simple lift is an integral multiple of the simple
coroot tangent, with the same integer in a second pinned group with matched simple roots. -/
theorem exists_bracket_simpleLift {K : Type u} [Field K]
    {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] {p : SplitPinning M} (m : KostantRootMaps p (fun _ => 1))
    {K' : Type v} [Field K'] {M' : GroupScheme (Spec (CommRingCat.of K'))}
    [IsAffineHom M'.X.hom] {p' : SplitPinning M'} (m' : KostantRootMaps p' (fun _ => 1))
    (b : p.base.support ≃ p'.base.support) (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0)
    (hK' : ∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0)
    (hC : ∀ a c : p.base.support,
      p.rootDatum.pairing a.val c.val = p'.rootDatum.pairing (b a).val (b c).val)
    (i : p.base.support) :
    ∃ z : ℤ,
      ⁅p.pinning.rootVector i, adjoint M K (m.simpleLift i) (p.pinning.rootVector i)⁆ =
        z • PinnedOrbit.corootH p i ∧
      ⁅p'.pinning.rootVector (b i), adjoint M' K' (m'.simpleLift (b i))
          (p'.pinning.rootVector (b i))⁆ = z • PinnedOrbit.corootH p' (b i) ∧
      (z : K) ≠ 0 ∧ (z : K') ≠ 0 := by
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Finite ℤ (characterLattice p'.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p'.isSplitTorus).2
  have : p.rootDatum.IsReduced := p.isReduced
  have : p'.rootDatum.IsReduced := p'.isReduced
  obtain ⟨S⟩ := nonempty_simpleRootData p.rootDatum p.base
  obtain ⟨S'⟩ := nonempty_simpleRootData p'.rootDatum p'.base
  obtain ⟨Mc⟩ := (S.toChevalleyLieData.toChevalleyData).nonempty_chevGroup K
  obtain ⟨Mc'⟩ := (S'.toChevalleyLieData.toChevalleyData).nonempty_chevGroup K'
  obtain ⟨z, hz, hz'⟩ := exists_weylConj_E S S' b hC i
  have h1 := adjoint_simpleLift_rootVector S Mc m hK i hz
  have h2 := adjoint_simpleLift_rootVector S' Mc' m' hK' (b i) hz'
  refine ⟨z, ?_, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rw [h1, lie_zsmul, RationalPinned.negative_bracket m i, Int.cast_one, one_smul]
  · rw [h2, lie_zsmul, RationalPinned.negative_bracket m' (b i), Int.cast_one, one_smul]
  · apply p.pinning.rootVector_ne_zero i
    apply eq_zero_of_adjoint_eq_zero (m.simpleLift i)
    rw [h1, ← Int.cast_smul_eq_zsmul K, h0, zero_smul]
  · apply p'.pinning.rootVector_ne_zero (b i)
    apply eq_zero_of_adjoint_eq_zero (m'.simpleLift (b i))
    rw [h2, ← Int.cast_smul_eq_zsmul K', h0, zero_smul]

/-- **One structure constant for word images in two pinned groups.** If
`s_{w_a} α_{i_a} + s_{w_b} α_{i_b} = s_{w_d} α_{i_d}`, the bracket of the word images of the
pinned simple root vectors `X_{i_a}` and `X_{i_b}` is `N` times the word image of `X_{i_d}` for an
integer `N`, and the same integer relates the corresponding word images in a second pinned
group with matched simple roots. -/
theorem exists_bracket_adjoint {K : Type u} [Field K] {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] {p : SplitPinning M} (m : KostantRootMaps p (fun _ => 1))
    {K' : Type v} [Field K'] {M' : GroupScheme (Spec (CommRingCat.of K'))}
    [IsAffineHom M'.X.hom] {p' : SplitPinning M'} (m' : KostantRootMaps p' (fun _ => 1))
    (b : p.base.support ≃ p'.base.support) (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0)
    (hK' : ∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0)
    (hC : ∀ a c : p.base.support,
      p.rootDatum.pairing a.val c.val = p'.rootDatum.pairing (b a).val (b c).val)
    (wa wb wd : List p.base.support) (ia ib id : p.base.support)
    (h : simpleWord p wa • p.rootDatum.root ia.val + simpleWord p wb • p.rootDatum.root ib.val =
      simpleWord p wd • p.rootDatum.root id.val) :
    ∃ N : ℤ,
      ⁅adjoint M K (wa.map m.simpleLift).prod (p.pinning.rootVector ia),
          adjoint M K (wb.map m.simpleLift).prod (p.pinning.rootVector ib)⁆ =
        N • adjoint M K (wd.map m.simpleLift).prod (p.pinning.rootVector id) ∧
      ⁅adjoint M' K' ((wa.map b).map m'.simpleLift).prod (p'.pinning.rootVector (b ia)),
          adjoint M' K' ((wb.map b).map m'.simpleLift).prod (p'.pinning.rootVector (b ib))⁆ =
        N • adjoint M' K' ((wd.map b).map m'.simpleLift).prod (p'.pinning.rootVector (b id)) := by
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Finite ℤ (characterLattice p'.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p'.isSplitTorus).2
  have : p.rootDatum.IsReduced := p.isReduced
  have : p'.rootDatum.IsReduced := p'.isReduced
  obtain ⟨S⟩ := nonempty_simpleRootData p.rootDatum p.base
  obtain ⟨S'⟩ := nonempty_simpleRootData p'.rootDatum p'.base
  obtain ⟨Mc⟩ := (S.toChevalleyLieData.toChevalleyData).nonempty_chevGroup K
  obtain ⟨Mc'⟩ := (S'.toChevalleyLieData.toChevalleyData).nonempty_chevGroup K'
  rw [simpleWord_smul, simpleWord_smul, simpleWord_smul] at h
  obtain ⟨N, hN, hN'⟩ := exists_bracket S S' b hC wa wb wd ia ib id h
  refine ⟨N, ?_, ?_⟩
  · apply lieMat_targetMapLinear_injective S Mc
    simp only
    rw [lieMat_word_bracket S Mc m hK, hN, map_zsmul, map_zsmul, lieMat_word_rootVector S Mc m hK,
      map_int_zsmul]
  · apply lieMat_targetMapLinear_injective S' Mc'
    simp only
    rw [lieMat_word_bracket S' Mc' m' hK', hN', map_zsmul, map_zsmul,
      lieMat_word_rootVector S' Mc' m' hK', map_int_zsmul]

/-- Appending a simple reflection `s_i` to a word sends `α_i` to the negative of its image under
the word. -/
theorem simpleWord_append_smul_root {E : Type u} [Field E]
    {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom] (p : SplitPinning H)
    (L : List p.base.support) (i : p.base.support) :
    simpleWord p (L ++ [i]) • p.rootDatum.root i.val =
      -(simpleWord p L • p.rootDatum.root i.val) := by
  rw [show simpleWord p (L ++ [i]) = simpleWord p L * RootPairing.weylGroup.ofIdx p.rootDatum i.val
    by simp [simpleWord, List.prod_append], mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply_self, smul_neg]

/-- **One integer for opposite word images in two pinned groups.** If
`s_{w_a} α_{i_a} + s_{w_b} α_{i_b} = 0`, the bracket of the word images of the pinned simple root
vectors `X_{i_a}` and `X_{i_b}` is an integral multiple of the image of the simple coroot tangent
`H_{i_a}` under the word `w_a`, with the same integer in a second pinned group with matched
simple roots. -/
theorem exists_bracket_opposite_adjoint {K : Type u} [Field K]
    {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {p : SplitPinning M} (m : KostantRootMaps p (fun _ => 1))
    {K' : Type v} [Field K'] {M' : GroupScheme (Spec (CommRingCat.of K'))}
    [IsAffineHom M'.X.hom] [LocallyOfFiniteType M'.X.hom] {p' : SplitPinning M'}
    (m' : KostantRootMaps p' (fun _ => 1))
    (b : p.base.support ≃ p'.base.support) (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0)
    (hK' : ∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0)
    (hC : ∀ a c : p.base.support,
      p.rootDatum.pairing a.val c.val = p'.rootDatum.pairing (b a).val (b c).val)
    (wa wb : List p.base.support) (ia ib : p.base.support)
    (h : simpleWord p wa • p.rootDatum.root ia.val + simpleWord p wb • p.rootDatum.root ib.val =
      0) :
    ∃ N : ℤ,
      ⁅adjoint M K (wa.map m.simpleLift).prod (p.pinning.rootVector ia),
          adjoint M K (wb.map m.simpleLift).prod (p.pinning.rootVector ib)⁆ =
        N • adjoint M K (wa.map m.simpleLift).prod (PinnedOrbit.corootH p ia) ∧
      ⁅adjoint M' K' ((wa.map b).map m'.simpleLift).prod (p'.pinning.rootVector (b ia)),
          adjoint M' K' ((wb.map b).map m'.simpleLift).prod (p'.pinning.rootVector (b ib))⁆ =
        N • adjoint M' K' ((wa.map b).map m'.simpleLift).prod
          (PinnedOrbit.corootH p' (b ia)) ∧
      (N : K) ≠ 0 ∧ (N : K') ≠ 0 := by
  have hw : simpleWord p wb • p.rootDatum.root ib.val =
      simpleWord p (wa ++ [ia]) • p.rootDatum.root ia.val := by
    rw [simpleWord_append_smul_root]
    exact eq_neg_of_add_eq_zero_right h
  obtain ⟨ε, hε, hε'⟩ := pinnedWordSign m m' b hK hK' hC wb (wa ++ [ia]) ib ia hw
  obtain ⟨z, hz, hz', hz0, hz0'⟩ := exists_bracket_simpleLift m m' b hK hK' hC ia
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one] at hε hε'
  have hεu : ((ε : ℤ) * (ε : ℤ)) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine ⟨(ε : ℤ) * z, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · rw [Int.cast_mul]
    refine mul_ne_zero (fun h0 => ?_) hz0
    have := congrArg (Int.cast : ℤ → K) hεu
    rw [Int.cast_mul, h0, zero_mul, Int.cast_one] at this
    exact zero_ne_one this
  · rw [Int.cast_mul]
    refine mul_ne_zero (fun h0 => ?_) hz0'
    have := congrArg (Int.cast : ℤ → K') hεu
    rw [Int.cast_mul, h0, zero_mul, Int.cast_one] at this
    exact zero_ne_one this
  · rw [hε, map_mul, Module.End.mul_apply, lie_zsmul, ← Lie.adjoint_lie, hz, map_zsmul,
      mul_smul]
  · rw [hε', map_mul, Module.End.mul_apply, lie_zsmul, ← Lie.adjoint_lie, hz', map_zsmul,
      mul_smul]

end Langlands.Endoscopy.Weighted.PinnedWordSign
