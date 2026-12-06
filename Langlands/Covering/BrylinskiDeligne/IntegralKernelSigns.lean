import Langlands.Covering.BrylinskiDeligne.IntegralKernelMatrix
import Langlands.GroupScheme.SplitExistence.RootValuationBounds

/-!
# Common signs of the simple Weyl conjugations on opposite roots

Conjugation by the simple Weyl word `w_i(1)` carries the root generators `x_j(t)` and
`x_{-j}(t)` of the full Steinberg group, in the matrix representation of the Chevalley model, to
`x_{s_i j}(c t)` and `x_{-s_i j}(c' t)` with signs `c, c' = ±1`. This module proves `c = c'`
(`sign_eq_of_conj`): applying the conjugation to the rank-one relation (B′) for `j` gives a
relation in the rank-one subgroup of `s_i j`, which in characteristic different from two forces
the root element `x_{s_i j}(4c)` to be diagonal; a nonzero root element is never diagonal
(`eq_zero_of_x_diagonal`, from the valuation bounds of `RootValuationBounds` for the trivial
valuation).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Matrix
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

namespace IntegralKernel

section Triv

variable {k : Type u} [Field k]

open Classical in
/-- The trivial additive valuation of a field. -/
def trivVal : AddValuation k (WithTop ℝ) :=
  AddValuation.ofValuation (1 : Valuation k (Multiplicative (WithTop ℝ)ᵒᵈ))

open Classical in
theorem trivVal_of_ne_zero {t : k} (ht : t ≠ 0) : trivVal t = 0 := by
  rw [trivVal, AddValuation.ofValuation_apply, Valuation.one_apply_of_ne_zero ht]
  rfl

theorem trivVal_nonneg (t : k) : 0 ≤ trivVal t := by
  by_cases ht : t = 0
  · rw [ht, AddValuation.map_zero]; exact le_top
  · rw [trivVal_of_ne_zero ht]

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (C : ChevalleyData P b)

/-- A diagonal matrix is bounded for the trivial valuation and every `θ`. -/
theorem normBound_trivVal_of_diagonal (θ : X →+ ℝ) {M : Matrix (Fin C.n) (Fin C.n) k}
    (hM : ∀ c d, c ≠ d → M c d = 0) : C.NormBound trivVal θ M := by
  intro c d
  by_cases hcd : c = d
  · subst hcd
    rw [sub_self, map_zero, WithTop.coe_zero]
    exact trivVal_nonneg _
  · rw [hM c d hcd, AddValuation.map_zero]
    exact le_top

/-- **A nonzero root element is not diagonal.** -/
theorem eq_zero_of_x_diagonal {j : J} {s : k}
    (h : ∀ c d, c ≠ d → (C.x j s : Matrix (Fin C.n) (Fin C.n) k) c d = 0) : s = 0 := by
  classical
  by_contra hs
  have hne : C.ℓ (P.root j) ≠ 0 := by
    rcases C.ℓ_root_pos_or_neg j with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  let hgt : X →+ ℤ := if 0 < C.ℓ (P.root j) then C.ℓ else -C.ℓ
  have hpos : 0 < hgt (P.root j) := by
    simp only [hgt]
    split_ifs with h0
    · exact h0
    · simp only [AddMonoidHom.neg_apply]; omega
  let θ : X →+ ℝ := (Int.castAddHom ℝ).comp hgt
  have hb : C.NormBound trivVal θ
      ((C.listProd [j] (fun _ => s) : GL (Fin C.n) k) : Matrix (Fin C.n) (Fin C.n) k) := by
    apply normBound_trivVal_of_diagonal C θ
    intro c d hcd
    simp only [ChevalleyData.listProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact h c d hcd
  have hle := C.le_of_normBound_listProd trivVal θ hgt [j] (List.nodup_singleton j)
    (List.pairwise_singleton _ j) (fun i hi => by
      rw [List.mem_singleton] at hi; subst hi; exact hpos) (fun _ => s) hb j
    (List.mem_singleton_self j)
  rw [trivVal_of_ne_zero hs] at hle
  have hθ : (0 : ℝ) < θ (P.root j) := by
    simp only [θ, AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom]
    exact_mod_cast hpos
  exact (WithTop.coe_lt_coe.mpr hθ).not_ge hle

end Triv

section Signs

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h) {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

/-- The rank-one homomorphism `SL₂(k) → GL_r(k)` of a root `j`, through the Chevalley model. -/
def rankOneMat (j : q.pinning.rootIndex) :
    SpecialLinearGroup (Fin 2) k →* GL (Fin CD.toChevalleyData.n) k :=
  (chevMatrix q M).comp (M.rootRankOne j)

theorem rankOneMat_upper (j : q.pinning.rootIndex) (t : k) :
    rankOneMat q M j (sl2Upper t) = mat q M (FullSteinbergGroup.rootGenerator _ j t) := by
  rw [rankOneMat, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_upper,
    mat, MonoidHom.comp_apply, modelProj_rootGenerator]

theorem rankOneMat_lower (j : q.pinning.rootIndex) (t : k) :
    rankOneMat q M j (sl2Lower t) =
      mat q M (FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum j) t) := by
  rw [rankOneMat, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_lower,
    mat, MonoidHom.comp_apply, modelProj_rootGenerator]

theorem rankOneMat_diag (j : q.pinning.rootIndex) (a : kˣ) :
    rankOneMat q M j (sl2Diag a) =
      CD.toChevalleyData.torusHom (ChevalleyData.corootChar (P := q.pinning.rootDatum) j a) := by
  rw [rankOneMat, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_diag,
    chevMatrix_corootPt]

theorem rankOneMat_diag_offDiag (j : q.pinning.rootIndex) (a : kˣ) (c e : Fin CD.toChevalleyData.n)
    (hce : c ≠ e) : ((rankOneMat q M j (sl2Diag a) : GL _ k) : Matrix _ _ k) c e = 0 := by
  rw [rankOneMat, MonoidHom.comp_apply, ChevalleyData.ChevGroup.rootRankOne_diag,
    chevMatrix_corootPt, ChevalleyData.coe_torusHom, Matrix.diagonal_apply_ne _ hce]

/-- The rank-one relation (B′) at `a = 1` in the full Steinberg group:
`w_j(1) x_j(u) w_j(1)⁻¹ = x_{-j}(-u)`. -/
theorem weylWord_conj_rootGenerator (j : q.pinning.rootIndex) (u : k) :
    FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ) *
        FullSteinbergGroup.rootGenerator _ j u *
        (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ))⁻¹ =
      FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum j) (-u) := by
  have hrel := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations
    (F := k) (chevalleySteinbergData CD .atLeastTwo)).1.2 j (1 : kˣ) u
  have hinv : (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ))⁻¹ =
      FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (-1 : kˣ) := by
    have hadd := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations
      (F := k) (chevalleySteinbergData CD .atLeastTwo)).1.1
    change (SteinbergPresentationData.weylWord _ _ j 1)⁻¹ =
      SteinbergPresentationData.weylWord _ _ j (-1)
    simp only [SteinbergPresentationData.weylWord, _root_.mul_inv_rev]
    have e : ∀ (a : q.pinning.rootIndex) (s : k), (FullSteinbergGroup.rootGenerator
        (chevalleySteinbergData CD .atLeastTwo) a s)⁻¹ =
        FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) a (-s) := by
      intro a s
      rw [eq_comm, eq_inv_iff_mul_eq_one, hadd, neg_add_cancel]
      have h0 := hadd a 0 0
      rw [add_zero] at h0
      exact mul_eq_left.mp h0
    simp only [e]
    simp [mul_assoc]
  rw [hinv]
  have e2 : -((1 : kˣ) : k) ^ (-2 : ℤ) * u = -u := by simp
  rw [e2] at hrel
  exact hrel

/-- **Common sign.** The simple Weyl word conjugates `x_j` and `x_{-j}` with the same sign. -/
theorem sign_eq_of_conj (i : q.pinning.base.support) (j : q.pinning.rootIndex) {c c' : k}
    (hc : c = 1 ∨ c = -1) (hc' : c' = 1 ∨ c' = -1)
    (h1 : ∀ t, mat q M (simpleWeyl q i * FullSteinbergGroup.rootGenerator _ j t *
        (simpleWeyl q i)⁻¹) =
      mat q M (FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo)
        (q.pinning.rootDatum.reflectionPerm i j) (c * t)))
    (h2 : ∀ t, mat q M (simpleWeyl q i *
        FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum j) t *
        (simpleWeyl q i)⁻¹) =
      mat q M (FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo)
        (negIndex q.pinning.rootDatum (q.pinning.rootDatum.reflectionPerm i j)) (c' * t))) :
    c = c' := by
  by_contra hne
  have hc'c : c' = -c := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · simp
    · exact absurd rfl hne
  subst hc'c
  set j' := q.pinning.rootDatum.reflectionPerm i j
  set n := simpleWeyl q (CD := CD) i
  obtain ⟨Z, hZ⟩ : ∃ Z : SpecialLinearGroup (Fin 2) k, Z = sl2Upper c * sl2Lower c * sl2Upper c :=
    ⟨_, rfl⟩
  -- the conjugate of `w_j(1)`
  have hW : mat q M (n * FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j
      (1 : kˣ) * n⁻¹) = rankOneMat q M j' Z := by
    have hw : FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ) =
        FullSteinbergGroup.rootGenerator _ j 1 *
          FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum j) (-1) *
          FullSteinbergGroup.rootGenerator _ j 1 := by
      change FullSteinbergGroup.rootGenerator _ j ((1 : kˣ) : k) *
          FullSteinbergGroup.rootGenerator _ ((chevalleySteinbergData CD .atLeastTwo).opposite j)
            (-((1 : kˣ) : k)⁻¹) *
          FullSteinbergGroup.rootGenerator _ j ((1 : kˣ) : k) = _
      rw [chevalleySteinbergData_opposite, Units.val_one, inv_one]
    have e : n * FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ) *
        n⁻¹ = (n * FullSteinbergGroup.rootGenerator _ j 1 * n⁻¹) *
          (n * FullSteinbergGroup.rootGenerator _ (negIndex q.pinning.rootDatum j) (-1) * n⁻¹) *
          (n * FullSteinbergGroup.rootGenerator _ j 1 * n⁻¹) := by
      rw [hw]; group
    rw [e, map_mul, map_mul, h1, h2, mul_one, show (-c * -1 : k) = c by ring, hZ, map_mul,
      map_mul, rankOneMat_upper, rankOneMat_lower]
  -- conjugating (B′) for `j` at the parameter `-1`
  have hB : rankOneMat q M j' Z * rankOneMat q M j' (sl2Upper (-c)) =
      rankOneMat q M j' (sl2Lower (-c)) * rankOneMat q M j' Z := by
    have h0 := congrArg (fun g => mat q M (n * g * n⁻¹)) (weylWord_conj_rootGenerator q j (-1))
    have e1 : n * (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ) *
        FullSteinbergGroup.rootGenerator _ j (-1) *
        (FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ))⁻¹) * n⁻¹ =
        (n * FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ) * n⁻¹) *
          (n * FullSteinbergGroup.rootGenerator _ j (-1) * n⁻¹) *
          (n * FullSteinbergGroup.weylWord (chevalleySteinbergData CD .atLeastTwo) j (1 : kˣ) *
            n⁻¹)⁻¹ := by group
    rw [e1, map_mul, map_mul, map_inv, hW, h1, h2, ← rankOneMat_upper, ← rankOneMat_lower]
      at h0
    have e2 : c * -1 = -c := by ring
    have e3 : -c * -(-1 : k) = -c := by ring
    rw [e2, e3] at h0
    rw [← h0]
    group
  -- the explicit `SL₂` identity
  have hkey : Z * sl2Upper (-c) = sl2Diag (-1) * sl2Upper (4 * c) * sl2Lower (-c) * Z := by
    rw [hZ]
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    change !![1, c; 0, 1] * !![1, 0; c, 1] * !![1, c; 0, 1] * !![1, -c; 0, 1] =
      !![((-1 : kˣ) : k), 0; 0, (((-1 : kˣ)⁻¹ : kˣ) : k)] * !![1, 4 * c; 0, 1] *
        !![1, 0; -c, 1] * (!![1, c; 0, 1] * !![1, 0; c, 1] * !![1, c; 0, 1])
    rcases hc with rfl | rfl <;> simp <;> norm_num
  have hone : rankOneMat q M j' (sl2Diag (-1) * sl2Upper (4 * c)) = 1 := by
    have h3 := congrArg (rankOneMat q M j') hkey
    rw [map_mul (rankOneMat q M j') Z (sl2Upper (-c)), hB,
      map_mul (rankOneMat q M j') (sl2Diag (-1) * sl2Upper (4 * c) * sl2Lower (-c)) Z,
      map_mul (rankOneMat q M j') (sl2Diag (-1) * sl2Upper (4 * c)) (sl2Lower (-c))] at h3
    have h4 := mul_right_cancel h3
    exact mul_eq_right.mp h4.symm
  have hU : rankOneMat q M j' (sl2Upper (4 * c)) = (rankOneMat q M j' (sl2Diag (-1)))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul]; exact hone)
  -- `x_{j'}(4 c)` is diagonal, so `4 c = 0`
  have hdiag : ∀ a e, a ≠ e →
      ((mat q M (FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) j'
        (4 * c)) : GL (Fin CD.toChevalleyData.n) k) :
          Matrix (Fin CD.toChevalleyData.n) (Fin CD.toChevalleyData.n) k) a e = 0 := by
    intro a e hae
    rw [← rankOneMat_upper, hU, rankOneMat_diag, ← map_inv, ChevalleyData.coe_torusHom,
      Matrix.diagonal_apply_ne _ hae]
  rw [mat_rootGenerator] at hdiag
  have h0 := eq_zero_of_x_diagonal CD.toChevalleyData hdiag
  have hcne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hs : ((CD.toChevalleyData.steinbergSign j' : ℤ) : k) ≠ 0 := by
    rcases Int.isUnit_iff.mp (Units.isUnit (CD.toChevalleyData.steinbergSign j')) with h | h <;>
      rw [h] <;> norm_num
  have h4 : (4 : k) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hs
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact absurd h' hcne
  have h2' : (2 : k) = 0 := by
    have : (4 : k) = 2 * 2 := by norm_num
    rw [this] at h4
    exact mul_self_eq_zero.mp h4
  apply hne
  linear_combination c * h2'

end Signs

end IntegralKernel

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
