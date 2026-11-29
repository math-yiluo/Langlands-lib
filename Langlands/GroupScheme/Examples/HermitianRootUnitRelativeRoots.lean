import Langlands.GroupScheme.Examples.HermitianMatrixNondegenerate
import Langlands.GroupScheme.Examples.HermitianMatrixRootComparison
import Langlands.GroupScheme.Examples.HermitianMatrixPresentation
import Langlands.GroupScheme.Rational.HermitianMatrixSplitRankUpper
import Langlands.GroupScheme.Examples.HermitianRootReductive
import Langlands.GroupScheme.Examples.HermitianRootCocharacterNontrivial
import Langlands.GroupScheme.Torus.RelativeMonomorphismClosedImmersion
import Langlands.GroupScheme.Rational.SplitRankMaximality
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.GroupScheme.Torus.RootSupportBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.RelativeRoots
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof

/-!
# Split rank, relative roots and non-splitness of the quasi-split `SU_3`

Let `L/k` be a separable quadratic extension and let
`G = HermitianRoot.SchemeModel.groupScheme k L H w hw` be the special unitary group of the
Hermitian form on `L³` with a hyperbolic plane and middle coefficient `-(w () : L)` (middle
index `Unit`), the quasi-split `SU_3` of Kaletha–Prasad §2.7. This module proves:

* `HermitianMatrix.Form.two_mul_wittIndex_le_card`: the Witt index of a nondegenerate Hermitian
  form on `L^n` is at most `n / 2`;
* `HermitianRoot.SchemeModel.splitRank_le_one`: `G` has split rank at most one;
* `HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter`: the diagonal cocharacter
  `t ↦ diag(t, 1, t⁻¹)` is a maximal split torus;
* `HermitianRoot.SchemeModel.relativeRoots_cocharacter`: its relative roots are
  `{a, -a, 2a, -2a}` with `a` the identity character of `𝔾ₘ`; they are computed after
  extension of scalars to `L`, where `G` becomes `SL₃` (`splittingIso`) and the cocharacter
  becomes `t ↦ diag(t, 1, t⁻¹)` in the diagonal torus (`baseChangeCocharacter_splittingIso`,
  `mem_roots_unitCochar_iff`);
* `HermitianRoot.SchemeModel.not_isSplitTorus_of_isMaximalTorus`: no maximal torus of `G` is
  split.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.HermitianMatrix.Form

open SU3Root

variable {L : Type u} [Field L] {c : RingInvolution L}
  {Idx : Type v} [Fintype Idx] [DecidableEq Idx]

/-- A totally isotropic subspace of a nondegenerate Hermitian space has at most half its
dimension. -/
theorem two_mul_finrank_le_card (H : Form c Idx) (W : Submodule L (Idx → L))
    (hW : H.IsTotallyIsotropic W) : 2 * Module.finrank L W ≤ Fintype.card Idx := by
  classical
  set m := Module.finrank L W
  let b := Module.finBasis L W
  let Φ : (Idx → L) →ₗ[L] (Fin m → L) :=
    { toFun := fun y i => H.pairing (b i : Idx → L) y
      map_add' := fun y z => by
        funext i
        simp [H.pairing_add_right]
      map_smul' := fun a y => by
        funext i
        simp [H.pairing_smul_right] }
  have hWker : W ≤ LinearMap.ker Φ := by
    intro y hy
    rw [LinearMap.mem_ker]
    funext i
    exact hW _ (b i).property y hy
  have hsurj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let a : Fin m → L := fun i => f (Pi.single i 1)
    have hfa : ∀ v, f v = ∑ i, a i * v i := by
      intro v
      have hv : v = ∑ i, v i • (Pi.single i 1 : Fin m → L) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
    let x0 : W := ∑ i, c.bar (a i) • b i
    have hx0 : ∀ y, H.pairing (x0 : Idx → L) y = 0 := by
      intro y
      have h1 : f (Φ y) = 0 := hf ⟨y, rfl⟩
      rw [hfa] at h1
      have h2 : H.pairing (x0 : Idx → L) y = ∑ i, a i * H.pairing (b i : Idx → L) y := by
        simp only [x0, Submodule.coe_sum, Submodule.coe_smul]
        rw [← H.sesquilinear_apply, map_sum, LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, H.sesquilinear_apply]
        simp
      rw [h2]
      exact h1
    have hx00 : x0 = 0 := Subtype.ext (H.eq_zero_of_pairing_left _ hx0)
    have ha : ∀ i, a i = 0 := by
      intro i
      have h := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hx00 i
      simpa using h
    apply hf0
    apply LinearMap.ext
    intro v
    rw [hfa, LinearMap.zero_apply]
    simp [ha]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at hrn
  have := Submodule.finrank_mono hWker
  omega

/-- The Witt index of a nondegenerate Hermitian form is at most half its dimension. -/
theorem two_mul_wittIndex_le_card (H : Form c Idx) : 2 * H.wittIndex ≤ Fintype.card Idx := by
  obtain ⟨W, hW, hdim⟩ := H.exists_totallyIsotropic_finrank_eq_wittIndex
  rw [← hdim]
  exact H.two_mul_finrank_le_card W hW

end Langlands.GroupScheme.HermitianMatrix.Form

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

/-! ### The cocharacter `t ↦ diag(t, 1, t⁻¹)` of `SL₃` and its roots -/

section SpecialLinear

open SpecialLinear

/-- The weight `1, 0, -1` of the cocharacter `t ↦ diag(t, 1, t⁻¹)` on the three coordinates. -/
def unitWeight : Index Unit → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) (fun _ => -1))

/-- The coordinates, away from the pivot `Sum.inl ()`, of the cocharacter `t ↦ diag(t, 1, t⁻¹)`
of the diagonal torus of `SL₃`: `0` at the middle index and `-1` at the last one. -/
def unitCocharCoord : OffPivot (Sum.inl () : Index Unit) → ℤ :=
  fun c => unitWeight c.1

theorem sum_weightCoord_mul_unitCocharCoord (x : Index Unit) :
    ∑ d, weightCoord (Sum.inl () : Index Unit) x d * unitCocharCoord d = unitWeight x := by
  by_cases hx : x = Sum.inl ()
  · subst hx
    rw [sum_weightCoord_pivot_mul]
    have h : ∑ d : OffPivot (Sum.inl () : Index Unit), unitCocharCoord d = -1 := by
      rfl
    rw [h]
    rfl
  · exact sum_weightCoord_val_mul ⟨x, hx⟩ unitCocharCoord

variable (K : Type u) [Field K]

/-- The cocharacter `t ↦ diag(t, 1, t⁻¹)` of the diagonal torus of `SL₃` with pivot
`Sum.inl ()`. -/
def unitCochar : cocharacterLattice
    (splitTorus.commGroupScheme (Spec (CommRingCat.of K))
      (ULift.{u} (OffPivot (Sum.inl () : Index Unit)))) :=
  (splitTorus.cocharacterLatticeEquiv K (ULift.{u} (OffPivot (Sum.inl () : Index Unit)))).symm
    fun c => unitCocharCoord c.down

theorem cocharacterCoordEquiv_unitCochar :
    GeneralLinear.cocharacterCoordEquiv (OffPivot (Sum.inl () : Index Unit)) K (unitCochar K) =
      unitCocharCoord := by
  funext c
  rw [GeneralLinear.cocharacterCoordEquiv_apply, unitCochar, AddEquiv.apply_symm_apply]

/-- **Roots of `diag(t, 1, t⁻¹)` in `SL₃`**: the characters `t ↦ t^m` with `m = ±1, ±2`. -/
theorem mem_roots_unitCochar_iff
    (ψ : characterLattice (Gm (Spec (CommRingCat.of K)))) :
    ψ ∈ roots (CommGroupScheme.groupHom (unitCochar K) ≫
        diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of K)) ↔
      gmEndEquiv K ψ = 1 ∨ gmEndEquiv K ψ = -1 ∨ gmEndEquiv K ψ = 2 ∨ gmEndEquiv K ψ = -2 := by
  have hpair : ∀ x y : Index Unit,
      gmEndEquiv K (unitCochar K ≫ rootChar (Sum.inl () : Index Unit) K x y) =
        unitWeight x - unitWeight y := by
    intro x y
    rw [← latticePairing_apply, latticePairing_rootChar, cocharacterCoordEquiv_unitCochar,
      sum_weightCoord_mul_unitCocharCoord, sum_weightCoord_mul_unitCocharCoord]
  rw [mem_roots_comp_iff (isSplitTorus_splitTorus _) isSplitTorus_gm]
  constructor
  · rintro ⟨hψ0, χ, hχ, rfl⟩
    obtain ⟨x, y, hxy⟩ := exists_coord_of_mem_roots hχ
    have hχ' : χ = rootChar (Sum.inl () : Index Unit) K x y :=
      (GeneralLinear.characterCoordEquiv _ K).injective
        (hxy.trans (characterCoordEquiv_rootChar x y).symm)
    subst hχ'
    rw [hpair]
    have hne : unitWeight x - unitWeight y ≠ 0 := by
      intro h0
      apply hψ0
      apply (gmEndEquiv K).injective
      rw [hpair, h0, map_zero]
    rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      simp_all [unitWeight]
  · intro hψ
    have key : ∃ x y : Index Unit, x ≠ y ∧ unitWeight x - unitWeight y = gmEndEquiv K ψ := by
      rcases hψ with h | h | h | h
      · exact ⟨Sum.inl (), Sum.inr (Sum.inl ()), by simp, by rw [h]; rfl⟩
      · exact ⟨Sum.inr (Sum.inl ()), Sum.inl (), by simp, by rw [h]; rfl⟩
      · exact ⟨Sum.inl (), Sum.inr (Sum.inr ()), by simp, by rw [h]; rfl⟩
      · exact ⟨Sum.inr (Sum.inr ()), Sum.inl (), by simp, by rw [h]; rfl⟩
    obtain ⟨x, y, hxy, hv⟩ := key
    have hψ0 : ψ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hψ
      omega
    refine ⟨hψ0, rootChar (Sum.inl () : Index Unit) K x y, rootChar_mem_roots hxy, ?_⟩
    apply (gmEndEquiv K).injective
    rw [hpair, hv]

private theorem prod_zpow_eq_zpow_sum' {G : Type*} [CommGroup G] {ι' : Type*} (s : Finset ι')
    (f : ι' → ℤ) (a : G) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- The diagonal entries of `diag(t, 1, t⁻¹)` in the coordinates of the diagonal torus. -/
theorem torusWeights_unitCocharCoord {A : Type*} [CommRing A] (t : Aˣ) (x : Index Unit) :
    torusWeights (Sum.inl () : Index Unit)
        (fun c : ULift.{u} (OffPivot (Sum.inl () : Index Unit)) => t ^ unitCocharCoord c.down) x =
      t ^ unitWeight x := by
  rw [torusWeights, ← sum_weightCoord_mul_unitCocharCoord x, ← prod_zpow_eq_zpow_sum']
  exact Fintype.prod_equiv Equiv.ulift _ _ (fun c => by rw [← zpow_mul, mul_comm]; rfl)

end SpecialLinear

open SU3Root

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  (H : DiagonalForm (fieldInvolution k L) Unit)
  (w : Unit → Lˣ) (hw : ∀ i, (w i : L) = H.weight i)

/-- **Split rank at most one.** The weighted Hermitian model with middle coefficient
`-(w () : L)` has split rank at most one: every closed split torus is bounded by the Witt index
of the three-dimensional nondegenerate Hermitian form, which is at most one. -/
theorem splitRank_le_one : splitRank (groupScheme k L H w hw) ≤ 1 := by
  classical
  have : IsAffineHom (groupScheme k L H w hw).X.hom := isAffineHom_groupScheme k L H w hw
  have : Smooth (groupScheme k L H w hw).X.hom := smooth_groupScheme k L H w hw
  have hcard : Fintype.card (Index Unit) = 3 := by simp [Index]
  let r : Index Unit ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let J := (HermitianMatrix.ofRoot H w hw).reindex r
  let p := (HermitianMatrix.SchemeModel.rootPresentation k L H w hw).reindex r
  let ρ (T : Over (Spec (CommRingCat.of k))) :
      (T ⟶ (groupScheme k L H w hw).X) →* Matrix.GeneralLinearGroup (Fin 3)
        (SpecialLinear.WeilRoot.tensorAlgebra k L T) :=
    (HermitianMatrix.SchemeModel.tensorPoints k L J T).subtype.comp
      (p.pointsEquiv T).toMonoidHom
  have hinj (T) : Function.Injective (ρ T) := by
    intro x y h
    exact (p.pointsEquiv T).injective (Subtype.ext h)
  have hnat {T T' : Over (Spec (CommRingCat.of k))}
      (a : T' ⟶ T) (x : T ⟶ (groupScheme k L H w hw).X) :
      (ρ T' (a ≫ x) : Matrix (Fin 3) (Fin 3)
        (SpecialLinear.WeilRoot.tensorAlgebra k L T')) =
      (ρ T x : Matrix (Fin 3) (Fin 3)
        (SpecialLinear.WeilRoot.tensorAlgebra k L T)).map
          (SpecialLinear.WeilRoot.tensorMap k L a) :=
    p.matrix_naturality a x
  have hupper : splitRank (groupScheme k L H w hw) ≤ (J.wittIndex : ℕ∞) :=
    splitRank_le_wittIndex_of_matrixRepresentation J ρ hinj hnat
      (fun T x => (p.pointsEquiv T x).property.1)
  have h2 := J.two_mul_wittIndex_le_card
  rw [Fintype.card_fin] at h2
  have h1 : J.wittIndex ≤ 1 := by omega
  exact hupper.trans (by exact_mod_cast h1)

/-! ### Base change to `L` -/

section Splitting

open Langlands.Shimura.AlgebraInvolution.SchemeModel

attribute [local instance] sectionsSAlgebra sectionsScalarTower
  Algebra.TensorProduct.rightAlgebra

/-- The base change to `Spec L` of the diagonal cocharacter, as a cocharacter of `G_L`. -/
def baseChangeCocharacter :
    (Gm (Spec (CommRingCat.of L))).toGrp ⟶ baseChangeGroupScheme k L H w hw :=
  (Gm.baseChangeIso (scalarBaseMap k L)).inv ≫
    (GroupScheme.baseChange (scalarBaseMap k L)).map (cocharacter k L H w hw)

/-- On points, the base-changed cocharacter evaluates the cocharacter on the same unit. -/
theorem baseChangePointsEquiv_baseChangeCocharacter (T : Over (Spec (CommRingCat.of L)))
    (x : T ⟶ (Gm (Spec (CommRingCat.of L))).X) :
    GroupScheme.baseChangePointsEquiv (scalarBaseMap k L) (groupScheme k L H w hw) T
        (x ≫ (baseChangeCocharacter k L H w hw).hom.hom) =
      (Gm.pointsEquiv _ ((Over.map (scalarBaseMap k L)).obj T)).symm
          (Gm.pointsEquiv _ T x) ≫ (cocharacter k L H w hw).hom.hom := by
  change GroupScheme.baseChangePointsEquiv (scalarBaseMap k L) (groupScheme k L H w hw) T
      ((x ≫ (Gm.baseChangeIso (scalarBaseMap k L)).inv.hom.hom) ≫
        ((GroupScheme.baseChange (scalarBaseMap k L)).map (cocharacter k L H w hw)).hom.hom) = _
  rw [GroupScheme.baseChangePointsEquiv_comp]
  congr 1
  apply (Gm.pointsEquiv _ ((Over.map (scalarBaseMap k L)).obj T)).injective
  rw [MulEquiv.apply_symm_apply]
  exact Gm.baseChangeUnitsEquiv_baseChangeIso_inv _ T x

/-- The splitting of the tensor coefficients takes a scalar `1 ⊗ s` to `s` in the first
factor. -/
theorem coefficientSplit_includeSections_fst (T : Over (Spec (CommRingCat.of L)))
    (s : restrictedSections k L T) :
    (coefficientSplit k L T (SpecialLinear.WeilRoot.includeSections k L
      ((Over.map (scalarBaseMap k L)).obj T) s)).1 = s := by
  have h := QuasiSplitUnitary.tensorSplit_tmul (restrictedSections k L T)
    (conjugation k L) (conjugation_ne_one k L) (1 : L) s
  simp only [map_one] at h
  exact (congrArg Prod.fst h).trans (mul_one _)

/-- The splitting `G_L ≅ SL₃` carries the base change of `t ↦ diag(t, 1, t⁻¹)` to the
cocharacter `t ↦ diag(t, 1, t⁻¹)` of the diagonal torus of `SL₃`. -/
theorem baseChangeCocharacter_splittingIso :
    baseChangeCocharacter k L H w hw ≫ (splittingIso k L H w hw).hom =
      CommGroupScheme.groupHom (unitCochar L) ≫
        SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L) := by
  apply hom_ext_points
  intro T x
  apply (SpecialLinear.pointsEquiv (Index Unit) (CommRingCat.of L) T).injective
  change SpecialLinear.pointsEquiv _ _ T ((x ≫ (baseChangeCocharacter k L H w hw).hom.hom) ≫
      (splittingIso k L H w hw).hom.hom.hom) =
    SpecialLinear.pointsEquiv _ _ T ((x ≫ (CommGroupScheme.groupHom (unitCochar L)).hom.hom) ≫
      (SpecialLinear.diagonalTorus _ (CommRingCat.of L)).hom.hom)
  rw [splittingIso_hom_points, SpecialLinear.pointsEquiv_diagonalTorus, unitCochar,
    splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm]
  ext i j
  rw [basePointsEquiv_apply, baseChangePointsEquiv_baseChangeCocharacter,
    pointsEquiv_cocharacter_val, SpecialLinear.coe_torusUnits]
  by_cases hij : i = j
  · subst hij
    rw [diagonalMatrix, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      torusWeights_unitCocharCoord]
    rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩
    · simp only [diagonalWeight, Sum.elim_inl, SU3Root.SchemeModel.scalarUnit,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
        Units.coe_map, unitWeight, zpow_one]
      exact coefficientSplit_includeSections_fst k L T _
    · simp [diagonalWeight, unitWeight]
      exact rfl
    · simp only [diagonalWeight, Sum.elim_inr, SU3Root.SchemeModel.scalarUnit,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
        Units.coe_map_inv, unitWeight, zpow_neg, zpow_one]
      exact coefficientSplit_includeSections_fst k L T _
  · rw [diagonalMatrix, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
    rfl

end Splitting

/-- The diagonal cocharacter `t ↦ diag(t, 1, t⁻¹)` is a monomorphism: the top-left entry
recovers `t`. -/
theorem mono_cocharacter : Mono (cocharacter k L H w hw).hom.hom := by
  constructor
  intro Z g h hgh
  have hm := congrArg (fun y => ((pointsEquiv k L H w hw Z y).1 :
    Matrix (Index Unit) (Index Unit) (SpecialLinear.WeilRoot.tensorAlgebra k L Z))
      (Sum.inl ()) (Sum.inl ())) hgh
  simp only [pointsEquiv_cocharacter_val] at hm
  simp only [diagonalMatrix, diagonalWeight, Matrix.diagonal_apply_eq, Sum.elim_inl] at hm
  have hs := includeSections_injective k L Z hm
  apply (Gm.pointsEquiv _ Z).injective
  exact Units.ext hs

/-- The diagonal cocharacter is a closed subgroup. -/
theorem isClosedSubgroup_cocharacter : IsClosedSubgroup (cocharacter k L H w hw) := by
  have : IsAffineHom (groupScheme k L H w hw).X.hom := isAffineHom_groupScheme k L H w hw
  have : Smooth (groupScheme k L H w hw).X.hom := smooth_groupScheme k L H w hw
  have := mono_cocharacter k L H w hw
  exact IsSplitTorus.isClosedSubgroup_of_mono isSplitTorus_gm _

/-- **The diagonal cocharacter is a maximal split torus.** -/
theorem isMaximalSplitTorus_cocharacter : IsMaximalSplitTorus (cocharacter k L H w hw) := by
  refine IsSplitSubtorus.isMaximalSplitTorus_of_splitRank_le
    ⟨isSplitTorus_gm, isClosedSubgroup_cocharacter k L H w hw⟩ PUnit (splitTorus.gmIso _) ?_
  simpa using splitRank_le_one k L H w hw

/-! ### Relative roots -/

section Roots

local notation "β" => algebraBaseMap k L

local instance baseChangeAffine (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange β).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom β)
  infer_instance

omit [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L] in
/-- Base change to `L` followed by the identification of the base change of `𝔾ₘ` keeps the
exponent of a character of `𝔾ₘ`. -/
theorem gmEndEquiv_congr_baseChange (χ : characterLattice (Gm (Spec (CommRingCat.of k)))) :
    gmEndEquiv L (characterLattice.congr (Gm.commBaseChangeIso β)
        (characterLattice.baseChange β _ χ)) = gmEndEquiv k χ :=
  gmEndEquiv_baseChange β χ

set_option backward.isDefEq.respectTransparency false in
/-- The relative roots of `t ↦ diag(t, 1, t⁻¹)`, in terms of exponents. -/
theorem mem_relativeRoots_cocharacter_iff
    (χ : characterLattice (Gm (Spec (CommRingCat.of k)))) :
    χ ∈ relativeRoots (cocharacter k L H w hw) ↔
      gmEndEquiv k χ = 1 ∨ gmEndEquiv k χ = -1 ∨ gmEndEquiv k χ = 2 ∨ gmEndEquiv k χ = -2 := by
  have : Smooth (groupScheme k L H w hw).X.hom := smooth_groupScheme k L H w hw
  have : IsAffineHom (groupScheme k L H w hw).X.hom := isAffineHom_groupScheme k L H w hw
  have htr : (GroupScheme.baseChange β).map (cocharacter k L H w hw) ≫
        (splittingIso k L H w hw).hom =
      CommGroupScheme.groupHom (Gm.commBaseChangeIso β).hom ≫
        (CommGroupScheme.groupHom (unitCochar L) ≫
          SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L)) := by
    rw [← baseChangeCocharacter_splittingIso k L H w hw, baseChangeCocharacter,
      Gm.groupHom_commBaseChangeIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [relativeRoots_eq_roots,
    ← mem_roots_baseChange_iff (K := L) (groupScheme k L H w hw) (Gm (Spec (CommRingCat.of k)))
      isSplitTorus_gm (cocharacter k L H w hw) χ,
    ← roots_mem_of_transport_iff (Gm.commBaseChangeIso β) (splittingIso k L H w hw) htr,
    mem_roots_unitCochar_iff, gmEndEquiv_congr_baseChange]

/-- **The relative roots of `SU_3`**: for the diagonal maximal split torus
`t ↦ diag(t, 1, t⁻¹)`, `Φ = {a, -a, 2a, -2a}` with `a` the identity character of `𝔾ₘ`. -/
theorem relativeRoots_cocharacter :
    relativeRoots (cocharacter k L H w hw) =
      {𝟙 (Gm (Spec (CommRingCat.of k))), -𝟙 (Gm (Spec (CommRingCat.of k))),
        2 • 𝟙 (Gm (Spec (CommRingCat.of k))), -(2 • 𝟙 (Gm (Spec (CommRingCat.of k))))} := by
  ext χ
  have e : ∀ a : characterLattice (Gm (Spec (CommRingCat.of k))),
      χ = a ↔ gmEndEquiv k χ = gmEndEquiv k a :=
    fun a => (gmEndEquiv k).injective.eq_iff.symm
  rw [mem_relativeRoots_cocharacter_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e, map_neg, map_nsmul, gmEndEquiv_id,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one]

end Roots

/-! ### `G` is not split -/

private def toGrpIso' {S : Scheme.{u}} {T T' : CommGroupScheme S} (t : T ≅ T') :
    T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom t.hom
  inv := CommGroupScheme.groupHom t.inv
  hom_inv_id := congrArg Additive.toMul t.hom_inv_id
  inv_hom_id := congrArg Additive.toMul t.inv_hom_id

/-- **`SU_3` is not split.** No maximal torus of the special unitary group of the Hermitian
form with a hyperbolic plane and middle coefficient `-(w () : L)` is a split torus: a split
maximal torus would have rank at most the split rank `1`, while after extension to an algebraic
closure the group becomes `SL₃`, whose maximal tori have rank `2`. -/
theorem not_isSplitTorus_of_isMaximalTorus (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (j : T.toGrp ⟶ groupScheme k L H w hw) (hj : IsMaximalTorus j) :
    ¬ IsSplitTorus T.toGrp := by
  classical
  rintro ⟨I, hI, ⟨e⟩⟩
  have hcard : (Nat.card I : ℕ∞) ≤ 1 :=
    (card_le_splitRank I (e.inv ≫ j) (hj.2.1.iso_comp e.symm)).trans
      (splitRank_le_one k L H w hw)
  have : Smooth (groupScheme k L H w hw).X.hom := smooth_groupScheme k L H w hw
  have : IsAffineHom (groupScheme k L H w hw).X.hom := isAffineHom_groupScheme k L H w hw
  let K := AlgebraicClosure k
  have hmaxK := (maximalTorusBaseChange k K (groupScheme k L H w hw) T j hj.1 hj.2.1).mp hj
  have hmaxK' := hmaxK.comp_iso (geometricSplittingIso k L H w hw)
  obtain ⟨g, φ, -⟩ := maximalTorusConjugacy K
    (SpecialLinear.groupScheme (Index Unit) (CommRingCat.of K)) _ _ _ _ hmaxK'
    (SpecialLinear.isMaximalTorus_diagonalTorus (Sum.inl () : Index Unit) K)
  let bK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let eK : splitTorus (Spec (CommRingCat.of K)) I ≅
      splitTorus (Spec (CommRingCat.of K))
        (ULift.{u} (SpecialLinear.OffPivot (Sum.inl () : Index Unit))) :=
    (splitTorus.baseChangeIso bK I).symm ≪≫ (GroupScheme.baseChange bK).mapIso e.symm ≪≫
      toGrpIso' φ
  have h2 := splitTorus.card_eq_card_of_iso I _ eK
  have h3 : Nat.card (ULift.{u} (SpecialLinear.OffPivot (Sum.inl () : Index Unit))) = 2 := by
    rw [Nat.card_ulift, Nat.card_eq_fintype_card]
    rfl
  have h1 : Nat.card I ≤ 1 := by exact_mod_cast hcard
  omega

end Langlands.GroupScheme.HermitianRoot.SchemeModel
