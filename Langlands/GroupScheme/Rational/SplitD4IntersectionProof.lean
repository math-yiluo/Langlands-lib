import Langlands.GroupScheme.Rational.SplitD4IntersectionStatement
import Langlands.GroupScheme.OrthogonalMatrix.Reductive
import Langlands.GroupScheme.OrthogonalMatrix.TypeD
import Langlands.GroupScheme.Rational.CocharacterCentralizerRootGeneration
import Langlands.GroupScheme.Rational.RootSubsetGroupExistenceProof
import Langlands.GroupScheme.Rational.ConvexRootSubsetHullProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # Two block decompositions with a common exchange point in split SO₈ -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Matrix TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SplitD4

open OrthogonalMatrix
open SymplecticMatrix (torusWeights levi_diagonalTorusUnits upper lower levi)

variable {k : Type} [Field k]

local notation "𝓣" => identityTorus (Fin 4) k
local notation "𝓞" => groupScheme (Fin 4) (CommRingCat.of k)
local notation "𝓑" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "Idx" => Fin 4 ⊕ Fin 4

section Roots

theorem maximal : IsMaximalSplitTorus (identityTorus (Fin 4) k) :=
  (isMaximalTorus_identityTorus _ _).isMaximalSplitTorus
    (isSplitSubtorus_identityTorus _ _).1

/-- Pairing parity is preserved by root addition. -/
theorem closed (w : Fin 4 → ℤ) : IsClosedRootSubset (relativeRoots 𝓣) (blockRoots k w) := by
  refine ⟨fun _ h => h.1, fun α hα β hβ hab => ⟨hab, ?_⟩⟩
  rw [map_add, LinearMap.add_apply]
  exact dvd_add hα.2 hβ.2

/-- The actual relative roots in signed coordinates. -/
theorem mem_roots (α : characterLattice (torus k)) :
    α ∈ relativeRoots 𝓣 ↔ ∃ x y : Idx, index x ≠ index y ∧
      α = weightChar (Fin 4) k x + weightChar (Fin 4) k y := by
  rw [relativeRoots_eq_roots, roots_identityTorus]
  constructor
  · intro ha
    obtain ⟨x, y, h, h', rfl⟩ := exists_eq_weightChar_add_of_mem_roots ha
    exact ⟨x, y, fun e => (eq_or_eq_swap_of_index_eq e).elim h h', rfl⟩
  · rintro ⟨x, y, h, rfl⟩
    exact weightChar_add_mem_roots (fun e => h (by rw [e])) (fun e => h (by rw [e, index_swap]))

theorem pair_signed (w : Fin 4 → ℤ) (x y : Idx) :
    latticePairing (torus k) (weightChar (Fin 4) k x + weightChar (Fin 4) k y) (cochar k w) =
      sgn x * w (index x) + sgn y * w (index y) := by
  rw [map_add, LinearMap.add_apply, latticePairing_weightChar, latticePairing_weightChar,
    cochar, LinearEquiv.apply_symm_apply]

/-- For labels zero and one, the two indices of the root must have the same label. -/
theorem mem_blockRoots_iff {w : Fin 4 → ℤ} (hw : ∀ i, w i = 0 ∨ w i = 1)
    {x y : Idx} (hxy : index x ≠ index y) :
    weightChar (Fin 4) k x + weightChar (Fin 4) k y ∈ blockRoots k w ↔ w (index x) = w (index y) := by
  have h := (mem_roots (k := k) _).mpr ⟨x, y, hxy, rfl⟩
  simp only [blockRoots, Set.mem_ofPred_eq, h, true_and, pair_signed]
  have hx := hw (index x)
  have hy := hw (index y)
  rcases sgn_eq x with e | e <;> rcases sgn_eq y with f | f <;>
    rw [e, f] <;> omega

theorem inter_eq_empty : blockRoots k rows ∩ blockRoots k cols = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro α h
  obtain ⟨x, y, hxy, rfl⟩ := (mem_roots α).mp h.1.1
  have hr := (mem_blockRoots_iff (k := k) (w := rows) (by decide) hxy).mp h.1
  have hc := (mem_blockRoots_iff (k := k) (w := cols) (by decide) hxy).mp h.2
  exact hxy ((by decide : ∀ a b, rows a = rows b → cols a = cols b → a = b) _ _ hr hc)

theorem convex_inter :
    IsConvexRootSubset (relativeRoots 𝓣) (blockRoots k rows ∩ blockRoots k cols) := by
  apply (convexRootSubsetHull k (so k) (isConnectedReductive_identityComponent _ _)
    _ 𝓣 maximal _ (Or.inl rfl) _).mpr
  refine ⟨fun _ h => h.1.1, fun α hα h => ?_⟩
  rw [inter_eq_empty, Set.image_empty, PointedCone.hull, Submodule.span_empty,
    Submodule.mem_bot] at h
  have hzero (w : Fin 4 → ℤ) : α ∈ blockRoots k w := by
    refine ⟨hα, ?_⟩
    have hp := RealTorusSpace.pair_tmul_tmul (T := torus k) (1 : ℝ) 1 α (cochar k w)
    rw [h, map_zero, LinearMap.zero_apply] at hp
    have he : latticePairing (torus k) α (cochar k w) = 0 := by simpa using hp.symm
    exact he.symm ▸ dvd_zero 2
  exact ⟨hzero rows, hzero cols⟩

end Roots

section Matrix

variable {U V : Over (Spec (CommRingCat.of k))}

theorem matrix_injective : Function.Injective (matrix k (U := U)) := by
  intro g h he
  apply (cancel_mono (identityComponentι 𝓞).hom.hom).mp
  exact (pointsEquiv (Fin 4) _ U).injective (Subtype.ext he)

theorem matrix_mul (g h : U ⟶ (so k).X) : matrix k (g * h) = matrix k g * matrix k h := by
  unfold matrix
  rw [MonObj.mul_comp, map_mul]
  rfl

theorem matrix_comp (a : V ⟶ U) (g : U ⟶ (so k).X) :
    matrix k (a ≫ g) = (matrix k g).map a.left.appTop.hom := by
  unfold matrix
  rw [Category.assoc, pointsEquiv_naturality, coe_map]

theorem matrix_torus (x : U ⟶ (torus k).toGrp.X) :
    matrix k (x ≫ (𝓣).hom.hom) = diagonal (fun a =>
      (torusWeights (splitTorus.pointsEquiv (ULift (Fin 4)) U x) a : Γ(U.left, ⊤))) := by
  unfold matrix
  rw [Category.assoc, ← Grp.comp_hom_hom, identityTorus_comp, pointsEquiv_diagonalTorus,
    coe_leviHom, levi_diagonalTorusUnits]

/-- The exponents on the eight coordinate lines. -/
def exponents (w : Fin 4 → ℤ) : Idx → ℤ := Sum.elim w (-w)

theorem matrix_cochar (w : Fin 4 → ℤ) (x : U ⟶ (Gm (Spec (CommRingCat.of k))).X) :
    matrix k (x ≫ (CommGroupScheme.groupHom (cochar k w) ≫ 𝓣).hom.hom) =
      diagonal (fun a => ((Gm.pointsEquiv _ U x ^ exponents w a : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤))) := by
  rw [Grp.comp_hom_hom, ← Category.assoc, matrix_torus]
  have he : cochar k w = (splitTorus.cocharacterLatticeEquiv k (ULift (Fin 4))).symm
      (fun c => w c.down) := rfl
  rw [he, splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
  congr 1
  funext a
  cases a <;> simp [exponents, torusWeights]

/-- Entry support on equal exponents implies centralization over every test. -/
theorem mem_centralizer_of_support (w : Fin 4 → ℤ) {g : U ⟶ (so k).X}
    (hs : ∀ a b, exponents w a ≠ exponents w b → matrix k g a b = 0) :
    g ∈ (Dynamic.centralizer (CommGroupScheme.groupHom (cochar k w) ≫ 𝓣)).carrier U := by
  rw [Dynamic.mem_centralizer, Dynamic.orbit, mul_inv_eq_iff_eq_mul]
  apply matrix_injective
  rw [matrix_mul, matrix_mul, matrix_cochar, matrix_comp _ g]
  ext a b
  rw [diagonal_mul, mul_diagonal, Matrix.map_apply]
  by_cases h : exponents w a = exponents w b
  · rw [h, mul_comm]
  · rw [hs a b h, map_zero, mul_zero, zero_mul]

theorem exchange_not_mem {g : 𝓑 ⟶ (so k).X}
    (hg : matrix k g = polarMatrix (Fin 4) Γ((𝓑).left, ⊤)) :
    g ∉ (SubgroupFunctor.range 𝓣).carrier 𝓑 := by
  intro h
  obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp h
  rw [matrix_torus] at hg
  have : Nontrivial Γ((𝓑).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have he := congrFun (congrFun hg (Sum.inl 0)) (Sum.inr 0)
  simp [polarMatrix] at he

end Matrix

section Generation

variable {H : GroupScheme (Spec (CommRingCat.of k))} {h : H ⟶ so k}

/-- A base-field matrix occurs in the range on the base test scheme. -/
def Realizes (h : H ⟶ so k) (M : Matrix Idx Idx k) : Prop :=
  ∃ g : 𝓑 ⟶ (so k).X, g ∈ (SubgroupFunctor.range h).carrier 𝓑 ∧
    matrix k g = M.map (scalarMap 𝓑)

theorem Realizes.mul {M N : Matrix Idx Idx k} (hm : Realizes h M) (hn : Realizes h N) :
    Realizes h (M * N) := by
  obtain ⟨g, hg, eg⟩ := hm
  obtain ⟨f, hf, ef⟩ := hn
  refine ⟨g * f, Subgroup.mul_mem _ hg hf, ?_⟩
  rw [matrix_mul, eg, ef, Matrix.map_mul]

/-- If `w = v + 2d`, every root annihilating `v` belongs to the parity subset
for `w`. Thus the entire rational centralizer of `v` is available. -/
theorem realizes_of_support {w : Fin 4 → ℤ} (hh : IsRootSubsetGroup 𝓣 (blockRoots k w) h)
    (v d : Fin 4 → ℤ) (hpar : w = v + (2 : ℤ) • d)
    {M : Matrix Idx Idx k} (ho : M ∈ OrthogonalMatrix.orthogonalGroup (Fin 4) k)
    (hc : OrthogonalMatrix.constantPoint 𝓑 ⟨M, ho⟩ ∈
      (SubgroupFunctor.range (identityComponentι 𝓞)).carrier 𝓑)
    (hs : ∀ a b, exponents v a ≠ exponents v b → M a b = 0) : Realizes h M := by
  obtain ⟨g, hg⟩ := SubgroupFunctor.mem_range.mp hc
  have he : matrix k g = M.map (scalarMap 𝓑) := by
    rw [matrix, hg, pointsEquiv_constantPoint, coe_map]
  refine ⟨g, ?_, he⟩
  apply dynamicCentralizer_rationalPoints_le_of_zeroRootGroups 𝓣
    (isConnectedReductive_identityComponent _ _) maximal (cochar k v) _
    ((centralizerPoints_le_torusCentralizer 𝓣).trans (hh.2.1 _))
  · intro α hα hz
    apply hh.2.2.1 α ⟨hα, ?_⟩
    rw [hpar, cochar, map_add, map_zsmul, map_add, map_zsmul]
    unfold cochar at hz
    rw [hz, zero_add, zsmul_eq_mul]
    exact dvd_mul_right _ _
  · apply mem_centralizer_of_support
    intro a b hab
    rw [he, Matrix.map_apply, hs a b hab, map_zero]

/-- An alternating matrix of square `−I` supported within the blocks of `w` and
between opposite `v`-weights gives the exchange matrix in the generated group. -/
theorem realizes_exchange {w : Fin 4 → ℤ} (hh : IsRootSubsetGroup 𝓣 (blockRoots k w) h)
    (v d : Fin 4 → ℤ) (hpar : w = v + (2 : ℤ) • d)
    {Y : Matrix (Fin 4) (Fin 4) k} (ha : IsAlt Y) (hsq : Y * Y = -1)
    (hs : ∀ a b, Y a b ≠ 0 → w a = w b ∧ v a = -v b) :
    Realizes h (polarMatrix (Fin 4) k) := by
  have ht : Yᵀ = -Y := neg_eq_of_add_eq_zero_right ((isAlt_iff Y).mp ha).1 |>.symm
  let A : GL (Fin 4) k := ⟨-Y, Y, by rw [neg_mul, hsq, neg_neg], by rw [mul_neg, hsq, neg_neg]⟩
  have hl : levi A = fromBlocks (-Y) 0 0 (-Y) := by
    change fromBlocks (-Y) 0 0 Yᵀ = _
    rw [ht]
  have hL : Realizes h (levi A) := by
    refine realizes_of_support hh w 0 (by simp) (levi_mem A) (constantPoint_levi_mem _ A) ?_
    rw [hl]
    rintro (a|a) (b|b) hab <;> simp [exponents] at hab ⊢
    all_goals exact by_contra fun hne => hab (hs a b hne).1
  have hU : Realizes h (upper Y) := by
    refine realizes_of_support hh v d hpar (upper_mem ha) (constantPoint_upper_mem _ ha) ?_
    rintro (a|a) (b|b) hab <;> simp [exponents, upper] at hab ⊢
    · exact Matrix.one_apply_ne fun he => hab (congrArg v he)
    · exact by_contra fun hne => hab (hs a b hne).2
    · exact Matrix.one_apply_ne fun he => hab (congrArg v he)
  have hD : Realizes h (lower Y) := by
    refine realizes_of_support hh v d hpar (lower_mem ha) (constantPoint_lower_mem _ ha) ?_
    rintro (a|a) (b|b) hab <;> simp [exponents, lower] at hab ⊢
    · exact Matrix.one_apply_ne fun he => hab (congrArg v he)
    · by_contra hne
      exact hab (by rw [(hs a b hne).2, neg_neg])
    · exact Matrix.one_apply_ne fun he => hab (congrArg v he)
  have hword : levi A * (upper Y * lower Y * upper Y) = polarMatrix (Fin 4) k := by
    simp [hl, upper, lower, fromBlocks_multiply, hsq, polarMatrix]
  rw [← hword]
  exact hL.mul ((hU.mul hD).mul hU)

private theorem support_alt_pair {w v : Fin 4 → ℤ} {a b c d : Fin 4}
    (hab : w a = w b ∧ v a = -v b) (hcd : w c = w d ∧ v c = -v d)
    (i j : Fin 4) (hne : (alt k a b + alt k c d) i j ≠ 0) : w i = w j ∧ v i = -v j := by
  by_contra he
  have h₁ : ¬(a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact he hab
  have h₂ : ¬(b = i ∧ a = j) := by
    rintro ⟨rfl, rfl⟩
    exact he ⟨hab.1.symm, by rw [hab.2, neg_neg]⟩
  have h₃ : ¬(c = i ∧ d = j) := by rintro ⟨rfl, rfl⟩; exact he hcd
  have h₄ : ¬(d = i ∧ c = j) := by
    rintro ⟨rfl, rfl⟩
    exact he ⟨hcd.1.symm, by rw [hcd.2, neg_neg]⟩
  exact hne (by simp only [alt, Matrix.add_apply, Matrix.sub_apply, single_apply,
    h₁, h₂, h₃, h₄, ↓reduceIte, sub_zero, add_zero])

set_option maxHeartbeats 800000 in
theorem realizes_rows (hh : IsRootSubsetGroup 𝓣 (blockRoots k rows) h) :
    Realizes h (polarMatrix (Fin 4) k) := by
  refine realizes_exchange hh ![0, 0, 1, -1] ![0, 0, 0, 1] (by decide)
    ((isAlt_alt (0 : Fin 4) 1).add (isAlt_alt 2 3)) ?_
    (support_alt_pair (by decide) (by decide))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [alt, Matrix.mul_apply, Fin.sum_univ_four, single_apply, Matrix.one_apply]

set_option maxHeartbeats 800000 in
theorem realizes_cols (hh : IsRootSubsetGroup 𝓣 (blockRoots k cols) h) :
    Realizes h (polarMatrix (Fin 4) k) := by
  refine realizes_exchange hh ![0, 1, 0, -1] ![0, 0, 0, 1] (by decide)
    ((isAlt_alt (0 : Fin 4) 2).add (isAlt_alt 1 3)) ?_
    (support_alt_pair (by decide) (by decide))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [alt, Matrix.mul_apply, Fin.sum_univ_four, single_apply, Matrix.one_apply]

end Generation

/-- With no common roots, the torus itself satisfies the all-test universal property. -/
theorem torus_inter : IsRootSubsetGroup 𝓣 (blockRoots k rows ∩ blockRoots k cols) 𝓣 := by
  have hz := maximalTorusCentralizer k (so k) (isConnectedReductive_identityComponent _ _)
    _ 𝓣 (isMaximalTorus_identityTorus _ _)
  rw [inter_eq_empty]
  refine ⟨isClosedSubgroup_identityTorus _ _, hz.le, fun _ ha => False.elim ha, ?_⟩
  exact fun _ _ _ h _ => hz.ge.trans h

/-- The exchange point in both closed root-subset groups, over any small field. -/
theorem counterexample : CounterexampleStatement := by
  intro k _
  have hG : IsConnectedReductive (so k) := isConnectedReductive_identityComponent _ _
  have hi : IsMaximalSplitTorus (identityTorus (Fin 4) k) := maximal
  have hex := (rootSubsetGroupExistence k (so k) hG _ (identityTorus (Fin 4) k) hi).1
  obtain ⟨H, h, hh, -⟩ := (hex _ (closed (k := k) rows).1).1
  obtain ⟨K, q, hq, -⟩ := (hex _ (closed (k := k) cols).1).1
  obtain ⟨g, hg, eg⟩ := realizes_rows hh
  obtain ⟨f, hf, ef⟩ := realizes_cols hq
  have e : g = f := matrix_injective (eg.trans ef.symm)
  subst f
  rw [polarMatrix_map] at eg
  exact ⟨hG, hi, closed _, closed _, inter_eq_empty, convex_inter, torus_inter,
    inferInstanceAs (IsReduced (Spec (CommRingCat.of k))), H, K, h, q, hh, hq,
    g, eg, hg, hf, exchange_not_mem eg⟩

end Langlands.GroupScheme.SplitD4

namespace Langlands.GroupScheme

/-- The assertion requiring only convexity of the overlap fails already over ℂ. -/
theorem not_closedRootSubsetGroupIntersection : ClosedRootSubsetGroupIntersectionRefutationStatement := by
  intro h
  obtain ⟨hG, hi, hS, hX, -, hSX, ht, hred, H, K, a, b, ha, hb, g, -, ga, gb, gt⟩ :=
    SplitD4.counterexample ℂ
  exact gt ((h ℂ _ hG _ _ hi _ _ hS hX hSX H K _ a b _ ha hb ht _ hred g).mp ⟨ga, gb⟩)

end Langlands.GroupScheme
