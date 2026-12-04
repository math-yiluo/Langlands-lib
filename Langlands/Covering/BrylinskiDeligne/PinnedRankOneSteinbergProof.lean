import Langlands.Covering.BrylinskiDeligne.PinnedRankOneSteinbergStatement
import Langlands.Covering.BrylinskiDeligne.TypeARankOneUniversalCentralExtensionProof
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneRelabel
import Langlands.Covering.BrylinskiDeligne.TypeARankOneSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.TypeARankOneMatsumotoKernelProof
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneUniversalProof
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.QuasiSplitSimplyConnectedRootGenerationProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.SplitExistence.OrderedProduct
import Langlands.GroupScheme.SplitExistence.TitsFinal
import Langlands.GroupScheme.Torus.FundamentalWeightPermutation
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-!
# Steinberg's presentation for a pinned split simply connected group of rank one

For a split simply connected group with one simple root `a`, the root indices are `a` and
`-a`. The rank-one homomorphism `SL₂(k) → M(k)` of a Chevalley model `M` at `a` sends the
upper and lower transvections to the signed root points of `a` and `-a`, and the diagonal
matrices to the coroot points. It is injective: a kernel element with nonzero lower left entry
would put a nonzero point of the negative root group in the Borel subgroup, and a diagonal
kernel element is trivial because the coroot of `a` pairs to `1` with the fundamental weight
of `a` (the coroots span the cocharacter lattice). Relabelling the two root indices by the two
type A roots of `SL₂` factors the Chevalley projections through the type A projections onto
`SL₂(k)`, which transports the type A presentation and Matsumoto kernel. Surjectivity comes
from generation of the rational points by the root groups, and universality is Steinberg's
rank-one theorem for the projection onto the torus-defect quotient.

Steinberg, *Lectures on Chevalley Groups* (AMS, 2016), Chapter 6, Theorem 8(b), and Chapter 7,
Theorem 10; Matsumoto 1969, Corollary 5.11.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KazhdanPatterson

namespace PinnedRankOne

section Roots

variable {J X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}

/-- The negative of a root index is a different root index. -/
theorem negIndex_ne_self (a : J) : negIndex P a ≠ a := by
  intro h
  have h1 : P.root (negIndex P a) = -P.root a := by
    rw [negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  rw [h] at h1
  have h2 := congrArg (fun x ↦ P.toLinearMap x (P.coroot a)) h1
  simp only [map_neg, LinearMap.neg_apply, P.root_coroot_two] at h2
  omega

/-- If the base has the single simple root `a`, every root index is `a` or its negative. -/
theorem eq_or_eq_negIndex [P.IsReduced] {a : J} (ha : b.support = {a}) (j : J) :
    j = a ∨ j = negIndex P a := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int j
  rw [ha, Finset.sum_singleton] at hf
  have hdep : ¬ LinearIndependent ℤ ![P.root j, P.root a] := by
    rw [LinearIndependent.pair_iff]
    intro h
    have := h 1 (-f a) (by rw [hf, one_smul, neg_smul, add_neg_cancel])
    exact one_ne_zero this.1
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) j a hdep with h | h
  · exact Or.inl (P.root.injective h)
  · right
    apply P.root.injective
    rw [h, negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

end Roots

section SL2

variable {k : Type*} [Field k] {H : Type*} [Group H]

/-- A matrix of `SL₂` with nonzero lower left entry `r` is
`[[1, (p - 1) / r], [0, 1]] [[1, 0], [r, 1]] [[1, (s - 1) / r], [0, 1]]`, where `p` and `s` are
its diagonal entries. -/
theorem eq_upper_mul_lower_mul_upper (g : SpecialLinearGroup (Fin 2) k)
    (hr : (g : Matrix (Fin 2) (Fin 2) k) 1 0 ≠ 0) :
    g = sl2Upper (((g : Matrix (Fin 2) (Fin 2) k) 0 0 - 1) / (g : Matrix (Fin 2) (Fin 2) k) 1 0) *
      sl2Lower ((g : Matrix (Fin 2) (Fin 2) k) 1 0) *
      sl2Upper (((g : Matrix (Fin 2) (Fin 2) k) 1 1 - 1) / (g : Matrix (Fin 2) (Fin 2) k) 1 0) := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl2Upper, sl2Lower, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
    first | ring1 | linear_combination hdet | linear_combination -hdet

/-- Conjugation by the Weyl matrix moves the negative of the upper right entry to the lower
left entry. -/
theorem weyl_conj_lowerLeft (g : SpecialLinearGroup (Fin 2) k) :
    ((sl2Weyl * g * sl2Weyl⁻¹ : SpecialLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) 1 0 =
      -(g : Matrix (Fin 2) (Fin 2) k) 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

variable (φ : SpecialLinearGroup (Fin 2) k →* H) (B : Subgroup H)

/-- If `φ` sends the upper transvections into `B` and no nontrivial lower transvection into
`B`, then every element of the kernel of `φ` has lower left entry zero. -/
theorem lowerLeft_eq_zero_of_map_eq_one (hU : ∀ t, φ (sl2Upper t) ∈ B)
    (hL : ∀ t, t ≠ 0 → φ (sl2Lower t) ∉ B) {g : SpecialLinearGroup (Fin 2) k} (hg : φ g = 1) :
    (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  by_contra hr
  apply hL _ hr
  have h := congrArg φ (eq_upper_mul_lower_mul_upper g hr)
  rw [hg, map_mul, map_mul] at h
  set u := φ (sl2Upper (((g : Matrix (Fin 2) (Fin 2) k) 0 0 - 1) /
    (g : Matrix (Fin 2) (Fin 2) k) 1 0))
  set v := φ (sl2Upper (((g : Matrix (Fin 2) (Fin 2) k) 1 1 - 1) /
    (g : Matrix (Fin 2) (Fin 2) k) 1 0))
  set l := φ (sl2Lower ((g : Matrix (Fin 2) (Fin 2) k) 1 0))
  have hl : l = u⁻¹ * v⁻¹ := by
    calc
      l = u⁻¹ * (u * l * v) * v⁻¹ := by group
      _ = u⁻¹ * v⁻¹ := by rw [← h]; group
  rw [hl]
  exact B.mul_mem (B.inv_mem (hU _)) (B.inv_mem (hU _))

/-- A homomorphism from `SL₂` that sends the upper transvections into a subgroup `B`, no
nontrivial lower transvection into `B`, and no nontrivial diagonal matrix to `1` is
injective. -/
theorem injective_of_borel (hU : ∀ t, φ (sl2Upper t) ∈ B)
    (hL : ∀ t, t ≠ 0 → φ (sl2Lower t) ∉ B) (hD : ∀ u : kˣ, φ (sl2Diag u) = 1 → u = 1) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h10 := lowerLeft_eq_zero_of_map_eq_one φ B hU hL hg
  have h01 : (g : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
    have hw : φ (sl2Weyl * g * sl2Weyl⁻¹) = 1 := by
      rw [map_mul, map_mul, hg, mul_one, map_inv, mul_inv_cancel]
    have := lowerLeft_eq_zero_of_map_eq_one φ B hU hL hw
    rwa [weyl_conj_lowerLeft, neg_eq_zero] at this
  have hdet : (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two, h01, zero_mul, sub_zero] at this
  let c : kˣ := Units.mkOfMulEqOne _ _ hdet
  have hc : g = sl2Diag c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2Diag, c, h01, h10, eq_inv_of_mul_eq_one_right hdet]
  rw [hc] at hg ⊢
  rw [hD c hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Diag]

end SL2

section Chevalley

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} (C : ChevalleyData P b) {k : Type u} [Field k] (M : C.ChevGroup k)

/-- Matrix evaluation of a rational point of a Chevalley model. -/
def pointMatrix : rationalPoints M.H →* GL (Fin C.n) k :=
  (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom).comp
    ((GeneralLinear.pointsEquiv (Fin C.n) (CommRingCat.of k) _).toMonoidHom.comp
      (rationalPoints.map M.i))

theorem pointMatrix_rootPt (i : J) (t : k) :
    pointMatrix C M (M.rootPt i t) = C.x i t := by
  change Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    (GeneralLinear.pointsEquiv (Fin C.n) (CommRingCat.of k) _ (M.rootPt i t ≫ M.i.hom.hom)) = _
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  calc
    _ = Matrix.GeneralLinearGroup.map e.hom.hom (C.x i (e.inv t)) :=
      congrArg (Matrix.GeneralLinearGroup.map e.hom.hom) (M.pointsEquiv_rootPt i t)
    _ = C.x i (e.hom (e.inv t)) := C.x_map e.hom.hom i _
    _ = _ := congrArg (C.x i) (e.commRingCatIsoToRingEquiv.apply_symm_apply t)

theorem pointMatrix_corootPt (i : J) (a : kˣ) :
    pointMatrix C M (M.corootPt i a) = C.torusHom (ChevalleyData.corootChar (P := P) i a) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let χ := ChevalleyData.corootCharRing (P := P) i (Units.map e.inv.hom.toMonoidHom a)
  change Matrix.GeneralLinearGroup.map e.hom.hom
    (GeneralLinear.pointsEquiv (Fin C.n) (CommRingCat.of k) _ (M.torusPt χ ≫ M.i.hom.hom)) = _
  calc
    _ = Matrix.GeneralLinearGroup.map e.hom.hom (C.torusHom χ) :=
      congrArg (Matrix.GeneralLinearGroup.map e.hom.hom) (M.pointsEquiv_torusPt χ)
    _ = C.torusHom ((Units.map e.hom.hom.toMonoidHom).comp χ) := C.torusHom_map _ _
    _ = _ := by
      apply congrArg C.torusHom
      apply MonoidHom.ext
      intro z
      change Units.map e.hom.hom.toMonoidHom
        ((Units.map e.inv.hom.toMonoidHom a) ^ P.toLinearMap z.toAdd (P.coroot i)) = _
      rw [map_zpow, show Units.map e.hom.hom.toMonoidHom (Units.map e.inv.hom.toMonoidHom a) = a
        from Units.ext (e.commRingCatIsoToRingEquiv.apply_symm_apply (a : k))]
      rfl

variable [Finite J] [P.IsReduced]

/-- The rank-one homomorphism of a positive root `a` is injective if some character pairs to
`1` with the coroot of `a`. -/
theorem rootRankOne_injective {a : J} (ha : b.IsPos a) {ξ : X}
    (hξ : P.toLinearMap ξ (P.coroot a) = 1) : Function.Injective (M.rootRankOne a) := by
  let φ := (pointMatrix C M).comp (M.rootRankOne a)
  have hsign (j : J) (t : k) : M.steinbergX j t = M.rootPt j (((C.steinbergSign j : ℤ) : k) * t) :=
    rfl
  have hneg : C.ℓ (P.root (negIndex P a)) < 0 := by
    rw [negIndex_apply, C.ℓ_reflectionPerm_self, neg_lt_zero]
    exact C.ℓ_root_pos ha
  have hφ : Function.Injective φ := by
    apply injective_of_borel φ (C.borelSub k)
    · intro t
      simp only [φ, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_upper, hsign,
        pointMatrix_rootPt]
      exact C.x_mem_borelSub ha _
    · intro t ht hmem
      simp only [φ, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_lower, hsign,
        pointMatrix_rootPt] at hmem
      refine C.x_not_mem_btSub_of_neg hneg ?_ (C.borelSub_le_btSub hmem)
      have hunit (ε : ℤˣ) : ((ε : ℤ) : k) ≠ 0 := by
        rcases Int.units_eq_one_or ε with h | h <;> simp [h]
      exact mul_ne_zero (hunit _) ht
    · intro u hu
      simp only [φ, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_diag,
        pointMatrix_corootPt] at hu
      rw [← map_one C.torusHom] at hu
      have h := DFunLike.congr_fun (C.torusHom_injective hu) (Multiplicative.ofAdd ξ)
      change u ^ P.toLinearMap ξ (P.coroot a) = 1 at h
      rwa [hξ, zpow_one] at h
  intro x y hxy
  exact hφ (by simp only [φ, MonoidHom.comp_apply, hxy])

end Chevalley

section Relabel

variable {J : Type*} [DecidableEq J] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum J X Y) (a : J) (hroots : ∀ j, j = a ∨ j = negIndex P a)

private theorem typeA_opposite_ne : (TypeARoot.simple (m := 1) 0).opposite ≠ TypeARoot.simple 0 := by
  decide

/-- When the root indices are `a` and `-a`, the relabelling by the simple type A root of `SL₂`
and its opposite. -/
def toTypeA : J ≃ TypeARoot 2 where
  toFun j := if j = a then TypeARoot.simple (m := 1) 0 else (TypeARoot.simple (m := 1) 0).opposite
  invFun α := if α = TypeARoot.simple (m := 1) 0 then a else negIndex P a
  left_inv j := by
    by_cases hj : j = a
    · subst hj
      simp
    · simp only [ite_eq_right hj, ite_eq_right typeA_opposite_ne]
      exact ((hroots j).resolve_left hj).symm
  right_inv α := by
    by_cases hα : α = TypeARoot.simple (m := 1) 0
    · subst hα
      simp
    · simp only [ite_eq_right hα, ite_eq_right (negIndex_ne_self a)]
      exact ((TypeARankOne.root_eq_positive_or_opposite α).resolve_left hα).symm

theorem toTypeA_self : toTypeA P a hroots a = TypeARoot.simple (m := 1) 0 :=
  ite_eq_left rfl

theorem toTypeA_negIndex_self :
    toTypeA P a hroots (negIndex P a) = (TypeARoot.simple (m := 1) 0).opposite :=
  ite_eq_right (negIndex_ne_self a)

theorem toTypeA_negIndex (j : J) :
    toTypeA P a hroots (negIndex P j) = (toTypeA P a hroots j).opposite := by
  rcases hroots j with h | h
  · rw [h, toTypeA_self, toTypeA_negIndex_self]
  · rw [h, negIndex_negIndex, toTypeA_self, toTypeA_negIndex_self]
    exact Subtype.ext (Prod.swap_swap _).symm

end Relabel

section TypeA

variable {k : Type*} [Field k]

/-- The root point of the simple type A root of `SL₂` is the upper transvection. -/
theorem typeARootPoint_simple (t : k) :
    typeARootPoint (TypeARoot.simple (m := 1) 0) t = sl2Upper t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [typeARootPoint, Matrix.SpecialLinearGroup.transvection_coe, TypeARoot.simple, sl2Upper]

/-- The root point of the opposite of the simple type A root of `SL₂` is the lower
transvection. -/
theorem typeARootPoint_opposite_simple (t : k) :
    typeARootPoint (TypeARoot.simple (m := 1) 0).opposite t = sl2Lower t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [typeARootPoint, Matrix.SpecialLinearGroup.transvection_coe, TypeARoot.simple,
      TypeARoot.opposite, sl2Lower]

end TypeA

section Factorization

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} (D : ChevalleyLieData P b) [Finite J] [P.IsReduced] [DecidableEq J]
  {k : Type u} [Field k] (M : D.toChevalleyData.ChevGroup k)
  (a : J) (hroots : ∀ j, j = a ∨ j = negIndex P a)

/-- The relabelling of the rank-one Chevalley Steinberg group by the two type A roots of
`SL₂`. -/
def steinbergRelabel :
    SteinbergGroup k (chevalleySteinbergData D .one) ≃* SteinbergGroup k (typeASteinbergData 1) :=
  SteinbergGroup.relabelEquiv (D₁ := chevalleySteinbergData D .one) (D₂ := typeASteinbergData 1)
    rfl rfl (toTypeA P a hroots) (toTypeA_negIndex P a hroots)

/-- The relabelling of the rank-one Chevalley torus-defect quotient by the two type A roots of
`SL₂`. -/
def torusDefectRelabel :
    TorusDefectQuotient k (chevalleySteinbergData D .one) ≃*
      TorusDefectQuotient k (typeASteinbergData 1) :=
  TorusDefectQuotient.relabelEquiv (D₁ := chevalleySteinbergData D .one)
    (D₂ := typeASteinbergData 1) rfl rfl (toTypeA P a hroots) (toTypeA_negIndex P a hroots)

theorem steinbergRelabel_rootGenerator (j : J) (t : k) :
    steinbergRelabel D a hroots (SteinbergGroup.rootGenerator _ j t) =
      SteinbergGroup.rootGenerator _ (toTypeA P a hroots j) t :=
  SteinbergGroup.relabel_rootGenerator (D₁ := chevalleySteinbergData D .one)
    (D₂ := typeASteinbergData 1) rfl rfl (toTypeA P a hroots) (toTypeA_negIndex P a hroots) j t

theorem steinbergRelabel_torusDefect (j : J) (c d : kˣ) :
    steinbergRelabel D a hroots (SteinbergGroup.torusDefect _ j c d) =
      SteinbergGroup.torusDefect _ (toTypeA P a hroots j) c d :=
  SteinbergGroup.relabel_torusDefect (D₁ := chevalleySteinbergData D .one)
    (D₂ := typeASteinbergData 1) rfl rfl (toTypeA P a hroots) (toTypeA_negIndex P a hroots) j c d

theorem torusDefectRelabel_rootGenerator (j : J) (t : k) :
    torusDefectRelabel D a hroots (TorusDefectQuotient.rootGenerator _ j t) =
      TorusDefectQuotient.rootGenerator _ (toTypeA P a hroots j) t :=
  TorusDefectQuotient.relabel_rootGenerator (D₁ := chevalleySteinbergData D .one)
    (D₂ := typeASteinbergData 1) rfl rfl (toTypeA P a hroots) (toTypeA_negIndex P a hroots) j t

/-- The rank-one homomorphism at `a` sends the type A root point of a relabelled root index to
the signed root point of that index. -/
theorem rootRankOne_typeARootPoint (j : J) (t : k) :
    M.rootRankOne a (typeARootPoint (toTypeA P a hroots j) t) = M.steinbergX j t := by
  rcases hroots j with h | h <;> rw [h]
  · rw [toTypeA_self, typeARootPoint_simple, ChevalleyData.ChevGroup.rootRankOne_upper]
  · rw [toTypeA_negIndex_self, typeARootPoint_opposite_simple,
      ChevalleyData.ChevGroup.rootRankOne_lower]

/-- The rank-one Chevalley Steinberg projection factors through the type A projection onto
`SL₂` and the rank-one homomorphism at `a`. -/
theorem chevalleySteinbergProjection_eq :
    chevalleySteinbergProjection D M .one =
      (M.rootRankOne a).comp ((typeASteinbergProjection 1 k).comp
        (steinbergRelabel D a hroots).toMonoidHom) := by
  apply SteinbergGroup.hom_ext
  intro j t
  rw [chevalleySteinbergProjection_rootGenerator, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, steinbergRelabel_rootGenerator,
    typeASteinbergProjection_rootGenerator, rootRankOne_typeARootPoint]

/-- The rank-one Chevalley projection from the torus-defect quotient factors through the type A
projection onto `SL₂` and the rank-one homomorphism at `a`. -/
theorem chevalleyTorusDefectProjection_eq :
    chevalleyTorusDefectProjection D M .one =
      (M.rootRankOne a).comp ((typeATorusQuotientProjection 1 k).comp
        (torusDefectRelabel D a hroots).toMonoidHom) := by
  apply TorusDefectQuotient.hom_ext
  intro j t
  rw [chevalleyTorusDefectProjection_rootGenerator, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, torusDefectRelabel_rootGenerator, typeATorusQuotientProjection,
    TorusDefectQuotient.evaluate_rootGenerator, rootRankOne_typeARootPoint]

end Factorization

end PinnedRankOne

open PinnedRankOne in
set_option backward.isDefEq.respectTransparency false in
/-- Steinberg's presentation, Matsumoto's kernel and universality for the rank-one Steinberg
projection of a pinned split simply connected group with one simple root. -/
theorem pinnedRankOneSteinberg : PinnedRankOneSteinbergStatement.{w, u} := by
  classical
  intro k _ G _ p hsc hcard D M
  let _ : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  let _ : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let _ : p.rootDatum.IsReduced := p.isReduced
  let _ : IsAffineHom M.H.X.hom := M.affine
  let _ : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  let _ : Smooth M.H.X.hom := M.smooth
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hmem : a ∈ p.base.support := by
    rw [ha]
    exact Finset.mem_singleton_self a
  have hroots := eq_or_eq_negIndex ha
  have hspan : p.rootDatum.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  have hξ : p.rootDatum.toLinearMap
      (Langlands.RootDatum.fundamentalWeightBasis p.rootDatum p.base hspan ⟨a, hmem⟩)
      (p.rootDatum.coroot a) = 1 := by
    have h := Langlands.RootDatum.fundamentalWeightBasis_pairing p.rootDatum p.base hspan
      ⟨a, hmem⟩ ⟨a, hmem⟩
    rwa [ite_eq_left rfl] at h
  have hinj : Function.Injective (M.rootRankOne a) :=
    rootRankOne_injective D.toChevalleyData M (p.base.isPos_of_mem_support hmem) hξ
  have hiso : Function.Injective (rationalPoints.map (p.chevalleyIso M).groupIso.hom) :=
    fun x y hxy => (rationalPoints.mapEquiv (p.chevalleyIso M).groupIso).injective hxy
  have hTD : Function.Bijective (pinnedTorusDefectProjection p M .one) := by
    refine ⟨?_, ?_⟩
    · rw [pinnedTorusDefectProjection, chevalleyTorusDefectProjection_eq D M a hroots]
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
      exact hiso.comp (hinj.comp ((typeARankOneSteinbergPresentation k).1.comp
        (torusDefectRelabel D a hroots).injective))
    · let q := pinnedTorusDefectProjection p M .one
      have hgen : relativeRootGeneratedSubgroup p.inclusion = ⊤ :=
        quasiSplitSimplyConnectedRootGenerationStatement_proof k G hsc p.isQuasiSplit p.torus
          p.inclusion (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
      have hle : relativeRootGeneratedSubgroup p.inclusion ≤ q.range := by
        apply (relativeRootGeneratedSubgroup_le_iff p.inclusion q.range).mpr
        intro α hα y hy
        rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hα
        obtain ⟨j, rfl⟩ := hα
        obtain ⟨s, hs⟩ := (p.chevalleyRootCoordEquiv M j).surjective ⟨y, hy⟩
        let c := ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j)
        refine ⟨TorusDefectQuotient.rootGenerator _ j (((c⁻¹ : kˣ) : k) * s.toAdd), ?_⟩
        have hc : ((D.toChevalleyData.steinbergSign j : ℤ) : k) = (c : k) :=
          (ChevalleyData.coe_signUnit _).symm
        change pinnedTorusDefectProjection p M .one (TorusDefectQuotient.rootGenerator _ j
          (((c⁻¹ : kˣ) : k) * s.toAdd)) = y
        rw [pinnedTorusDefectProjection_rootGenerator, pinnedSteinbergRoot_eq_rationalPoint, hc,
          ← mul_assoc, show (c : k) * ((c⁻¹ : kˣ) : k) = 1 from c.mul_inv, one_mul,
          p.chevalleyRootParametrization_rationalPoint]
        exact congrArg Subtype.val hs
      rw [hgen] at hle
      exact fun y => hle (Subgroup.mem_top y)
  refine ⟨hTD, ?_, ?_⟩
  · have hK : SteinbergGroup.HasMatsumotoKernel
        ((typeASteinbergProjection 1 k).comp (steinbergRelabel D a hroots).toMonoidHom)
        {j | j ∈ p.base.support} (SymplecticSteinbergK2.symbol (F := k)) := by
      refine (typeARankOneMatsumotoKernel k).comp_mulEquiv (steinbergRelabel D a hroots)
        (toTypeA p.rootDatum a hroots) ?_ ?_
      · intro i hi
        have hi' : i ∈ p.base.support := hi
        rw [ha, Finset.mem_singleton] at hi'
        rw [hi', toTypeA_self]
        exact ⟨0, rfl⟩
      · intro i _ c d
        exact steinbergRelabel_torusDefect D a hroots i c d
    rw [pinnedSteinbergProjection, chevalleySteinbergProjection_eq D M a hroots]
    exact (SteinbergGroup.hasMatsumotoKernel_comp_iff _ _ hiso _ _).mpr
      ((SteinbergGroup.hasMatsumotoKernel_comp_iff _ _ hinj _ _).mpr hK)
  · intro hSize
    have hD : ∃ α : p.rootIndex, (chevalleySteinbergData D .one).opposite α ≠ α ∧
        ∀ β, β = α ∨ β = (chevalleySteinbergData D .one).opposite α :=
      ⟨a, negIndex_ne_self a, hroots⟩
    have hU := steinbergRankOneUniversal.{w, u, u} k (chevalleySteinbergData D .one) rfl hD hSize
    rw [← pinnedTorusDefectProjection_comp]
    exact universal_mulEquiv_comp hU (MulEquiv.ofBijective _ hTD)

end Langlands.Covering.BrylinskiDeligne
