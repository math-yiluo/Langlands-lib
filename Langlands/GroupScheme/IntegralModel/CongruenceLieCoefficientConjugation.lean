import Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationProof
import Langlands.GroupScheme.IntegralModel.CongruenceLiePrincipalEvaluation
import Langlands.GroupScheme.IntegralModel.CongruenceLieUnramified
import Langlands.GroupScheme.IntegralModel.LieCoefficientConjugation
import Langlands.GroupScheme.IntegralModel.ResidueCoefficientComparison

/-! # Coefficient conjugation of evaluated congruence tangents -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.GroupScheme.IntegralModel

open Langlands.AlgebraicGeometry.PointTopology
open GaloisPointComparison

section Local

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]
    (α : A ≃ₐ[R] A)

local instance : IsLocalHom α.toRingHom :=
  ⟨(show IsLocalHom α.toRingEquiv from inferInstance).map_nonunit⟩

private abbrev dualAutMap :=
  GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) α.toAlgHom

private abbrev truncationAutMap (m : ℕ+) := congruenceRingMap α.toRingHom m

private theorem truncation_aut_square (m : ℕ+) :
    congruenceBaseMap A m ≫ Spec.map (CommRingCat.ofHom α.toRingHom) =
      Spec.map (CommRingCat.ofHom (congruenceRingMap α.toRingHom m)) ≫ congruenceBaseMap A m := by
  unfold congruenceBaseMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  exact (congruenceRingMap_quotient α.toRingHom m a).symm

private theorem evaluation_aut_square {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (a : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A)) (ha : α a.val = a.val) :
    Spec.map (CommRingCat.ofHom (congruenceRingMap α.toRingHom m)) ≫
        Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom) =
      Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (dualAutMap α).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change congruenceRingMap α.toRingHom m (congruenceTangentEvaluation h hm a z) =
    congruenceTangentEvaluation h hm a (dualAutMap α z)
  rw [congruenceTangentEvaluation_apply, congruenceRingMap_quotient,
    congruenceTangentEvaluation_apply]
  change congruenceQuotient A m (α (z.fst + z.snd * a.val)) =
    congruenceQuotient A m (α z.fst + α z.snd * a.val)
  rw [map_add, map_mul, ha]

end Local

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
    (A L : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
    (α : A ≃ₐ[R] A)

local notation "M_A" => M.baseChange A L
local notation "p" => pullback.fst M.group.X.hom (Spec.algebraMap R A)

omit [IsLocalRing A] in
private theorem coefficientConjugateSection_fst (x : (M_A).integralSections) :
    (M.coefficientConjugateSection A L α x).left ≫ p =
      Spec.map (CommRingCat.ofHom α.toRingHom) ≫ x.left ≫ p := by
  have h := (M.baseChangeSectionsEquiv A L).apply_symm_apply
    ((M.baseChangeSectionsEquiv A L x).changeRing α.toAlgHom)
  have hleft := congrArg (fun y : RingPoint R M.group.X A => y.left) h
  change (M.baseChangeSectionsEquiv A L (M.coefficientConjugateSection A L α x)).left =
    Spec.map (CommRingCat.ofHom α.toRingHom) ≫ (M.baseChangeSectionsEquiv A L x).left at hleft
  rwa [baseChangeSectionsEquiv_left, baseChangeSectionsEquiv_left] at hleft

omit [IsLocalRing A] in
/-- In the original model's coordinates, conjugating an integral tangent
applies the coefficient automorphism to both dual-number coefficients. -/
theorem coefficientConjugateLie_fst (X : (M_A).LieModule) :
    (M.coefficientConjugateLie A L α X).toMul.val.left ≫ p =
      Spec.map (CommRingCat.ofHom
        (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) α.toAlgHom).toRingHom) ≫
        X.toMul.val.left ≫ p := by
  let e := Lie.kernelBaseChangeLinearEquiv R A M.group A
  have h := e.apply_symm_apply (lieKernelMapLinear M.group α.toAlgHom (e X))
  have hleft := congrArg (fun V : Additive (lieKernel M.group A) => V.toMul.val.left) h
  change (Lie.affineBaseChangeEquiv R A M.group (DualNumber A)
      (M.coefficientConjugateLie A L α X).toMul.val).left =
    (Lie.affineMap M.group (dualAutMap α)
      (Lie.affineBaseChangeEquiv R A M.group (DualNumber A) X.toMul.val)).left at hleft
  rw [Lie.affineMap_apply, Over.comp_left, Lie.affineBaseChangeEquiv_left,
    Lie.affineBaseChangeEquiv_left] at hleft
  exact hleft

/-- A congruence evaluation equation is preserved under coefficient
conjugation when the evaluation scalar is fixed. -/
theorem congruenceTangentEquation_coefficientConjugate {n m : ℕ+}
    (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (a : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A)) (ha : α a.val = a.val)
    (x : (M_A).integralSections) (X : (M_A).LieModule)
    (hx : congruenceBaseMap A m ≫ x.left =
      Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom) ≫
        X.toMul.val.left) :
    congruenceBaseMap A m ≫ (M.coefficientConjugateSection A L α x).left =
      Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom) ≫
        (M.coefficientConjugateLie A L α X).toMul.val.left := by
  let z := Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom)
  let q := congruenceBaseMap A m
  let S := Spec.map (CommRingCat.ofHom α.toRingHom)
  let U := Spec.map (CommRingCat.ofHom (dualAutMap α).toRingHom)
  let V := Spec.map (CommRingCat.ofHom (truncationAutMap α m))
  let x' := M.coefficientConjugateSection A L α x
  let X' := M.coefficientConjugateLie A L α X
  apply pullback.hom_ext
  · change (q ≫ x'.left) ≫ p = (z ≫ X'.toMul.val.left) ≫ p
    have hl : x'.left ≫ p = S ≫ x.left ≫ p := coefficientConjugateSection_fst M A L α x
    have hr : X'.toMul.val.left ≫ p = U ≫ X.toMul.val.left ≫ p :=
      coefficientConjugateLie_fst M A L α X
    have hS : q ≫ S = V ≫ q := truncation_aut_square α m
    have hU : V ≫ z = z ≫ U := evaluation_aut_square α h hm a ha
    have hxz : q ≫ x.left = z ≫ X.toMul.val.left := hx
    calc
      _ = (q ≫ S) ≫ x.left ≫ p := by rw [Category.assoc, hl, Category.assoc]
      _ = V ≫ (q ≫ x.left) ≫ p := by rw [hS]; simp only [Category.assoc]
      _ = (V ≫ z) ≫ X.toMul.val.left ≫ p := by rw [hxz]; simp only [Category.assoc]
      _ = _ := by rw [hU]; simp only [Category.assoc, hr]
  · change (q ≫ x'.left) ≫ (M_A).group.X.hom =
      (z ≫ X'.toMul.val.left) ≫ (M_A).group.X.hom
    have hX' : X'.toMul.val.left ≫ (M_A).group.X.hom = Spec.algebraMap A (DualNumber A) :=
      Over.w X'.toMul.val
    have hx' : x'.left ≫ (M_A).group.X.hom = 𝟙 (Spec (CommRingCat.of A)) := Over.w x'
    have hz : q = z ≫ Spec.algebraMap A (DualNumber A) := by
      dsimp only [q, z, congruenceBaseMap, Spec.algebraMap]
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact ((congruenceTangentEvaluation h hm a).commutes c).symm
    calc
      _ = q := (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hx').trans (Category.comp_id _))
      _ = z ≫ Spec.algebraMap A (DualNumber A) := hz
      _ = _ := (congrArg (z ≫ ·) hX'.symm).trans (Category.assoc _ _ _).symm

/-- Coefficient conjugation preserves each positive-level congruence kernel of
the extended model: a section congruent to the unit modulo `𝔪_A ^ n` has a
conjugate with the same property. -/
theorem coefficientConjugateSection_mem_congruenceKernelAt (n : ℕ+)
    {x : (M_A).integralSections} (hx : x ∈ (M_A).congruenceKernelAt n) :
    M.coefficientConjugateSection A L α x ∈ (M_A).congruenceKernelAt n := by
  let q := congruenceBaseMap A n
  let S := Spec.map (CommRingCat.ofHom α.toRingHom)
  let V := Spec.map (CommRingCat.ofHom (truncationAutMap α n))
  let x' := M.coefficientConjugateSection A L α x
  let e : (M_A).integralSections := 1
  let e₀ : M.integralSections := 1
  have hx₀ : q ≫ x.left = q ≫ e.left := by
    apply (baseChangeSectionHom_eq_iff q (M_A).group x e).mp
    exact hx.trans (map_one ((M_A).reductionAt n)).symm
  have he : e.left ≫ p = Spec.algebraMap R A ≫ e₀.left := by
    have h1 : baseChangeSectionHom (Spec.algebraMap R A) M.group e₀ = e :=
      map_one (baseChangeSectionHom (Spec.algebraMap R A) M.group)
    rw [← h1]
    exact baseChangeSectionHom_fst _ _ _
  have hSR : S ≫ Spec.algebraMap R A = Spec.algebraMap R A := by
    dsimp only [S, Spec.algebraMap]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact α.commutes r
  have hS : q ≫ S = V ≫ q := truncation_aut_square α n
  have hl : x'.left ≫ p = S ≫ x.left ≫ p := coefficientConjugateSection_fst M A L α x
  change baseChangeSectionHom q (M_A).group x' = 1
  rw [← map_one (baseChangeSectionHom q (M_A).group), baseChangeSectionHom_eq_iff]
  apply pullback.hom_ext
  · change (q ≫ x'.left) ≫ p = (q ≫ e.left) ≫ p
    calc
      _ = (q ≫ S) ≫ x.left ≫ p := by rw [Category.assoc, hl, Category.assoc]
      _ = V ≫ (q ≫ x.left) ≫ p := by rw [hS]; simp only [Category.assoc]
      _ = V ≫ q ≫ Spec.algebraMap R A ≫ e₀.left := by
        rw [hx₀, Category.assoc, he]
      _ = (q ≫ S) ≫ Spec.algebraMap R A ≫ e₀.left := by
        rw [hS, Category.assoc]
      _ = q ≫ Spec.algebraMap R A ≫ e₀.left := by
        rw [Category.assoc, ← Category.assoc S, hSR]
      _ = _ := by rw [Category.assoc, he]
  · change (q ≫ x'.left) ≫ (M_A).group.X.hom = (q ≫ e.left) ≫ (M_A).group.X.hom
    have hx' : x'.left ≫ (M_A).group.X.hom = 𝟙 (Spec (CommRingCat.of A)) := Over.w x'
    have he' : e.left ≫ (M_A).group.X.hom = 𝟙 (Spec (CommRingCat.of A)) := Over.w e
    rw [Category.assoc, Category.assoc, hx', he']

/-- Coefficient conjugation of the level-`n` congruence kernel of the extended
model: the kernel point `x` goes to the section `coefficientConjugateSection α x`. -/
def coefficientConjugateKernel (n : ℕ+) :
    (M_A).congruenceKernelAt n → (M_A).congruenceKernelAt n :=
  fun x => ⟨M.coefficientConjugateSection A L α x.val,
    M.coefficientConjugateSection_mem_congruenceKernelAt A L α n x.property⟩

@[simp] theorem coefficientConjugateKernel_val (n : ℕ+) (x : (M_A).congruenceKernelAt n) :
    (M.coefficientConjugateKernel A L α n x).val =
      M.coefficientConjugateSection A L α x.val := rfl

variable [IsAffineHom G.X.hom]

local instance : IsAffineHom (baseChanged K L G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap K L))
  infer_instance

/-- For a fixed generator of the shallower ideal, a congruence–Lie class and
its conjugate have representatives related by the generic tangent action. -/
theorem congruenceLieHom_coefficientConjugate_representatives
    (hM : (M_A).IsSmooth) (σ : L ≃ₐ[K] L)
    (hσ : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (a : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A))
    (hSpan : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A) = Ideal.span {a.val})
    (ha : α a.val = a.val) (x x' : (M_A).congruenceKernelAt n)
    (hx' : x'.val = M.coefficientConjugateSection A L α x.val) :
    ∃ Y Y' : (M_A).lieLatticeAt n,
      Y'.val = (GenericLie.equiv A (baseChanged K L G)).symm
        (Lie.baseChangeGaloisEquiv K L G σ (GenericLie.equiv A (baseChanged K L G) Y.val)) ∧
      (M_A).congruenceLieHom hM h hm ((M_A).congruenceSubgroupEquiv n x) =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y) ∧
      (M_A).congruenceLieHom hM h hm ((M_A).congruenceSubgroupEquiv n x') =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y') := by
  let P := M.baseChange A L
  obtain ⟨X, hX⟩ := P.exists_congruenceReduction_eq_tangentPoint_of_span hM h hm
    (P.congruenceSubgroupEquiv n x) a hSpan
  let X' := M.coefficientConjugateLie A L α X
  have heval := (P.congruenceReduction_eq_tangentPoint_iff h hm x a X).mp hX
  have heval' := congruenceTangentEquation_coefficientConjugate M A L α h hm a ha x.val X heval
  have hX' := (P.congruenceReduction_eq_tangentPoint_iff h hm x' a X').mpr (by
    rw [hx']
    exact heval')
  let Y : P.lieLatticeAt n := ⟨(a : A) • P.lieMap X, Submodule.smul_mem_smul a.property ⟨X, rfl⟩⟩
  let Y' : P.lieLatticeAt n := ⟨(a : A) • P.lieMap X', Submodule.smul_mem_smul a.property ⟨X', rfl⟩⟩
  refine ⟨Y, Y', ?_, ?_, ?_⟩
  · let e := GenericLie.equiv A (baseChanged K L G)
    let s := Lie.baseChangeGaloisEquiv K L G σ
    have hscalar : σ (algebraMap A L a.val) = algebraMap A L a.val := by
      have he := DFunLike.congr_fun hσ a.val
      change algebraMap A L (α a.val) = σ (algebraMap A L a.val) at he
      rwa [ha, eq_comm] at he
    have ht : P.lieMap X' = e.symm (s (e (P.lieMap X))) :=
      M.lieMap_coefficientConjugateLie A L α σ hσ X
    have hE (W : GenericLie A (baseChanged K L G)) :
        e ((a : A) • W) = algebraMap A L a.val • e W := by
      change e ((algebraMap A L a.val) • W) = _
      exact e.map_smul _ _
    apply e.injective
    change e ((a : A) • P.lieMap X') = e (e.symm (s (e ((a : A) • P.lieMap X))))
    rw [LinearEquiv.apply_symm_apply, hE, hE, s.map_smulₛₗ]
    change algebraMap A L a.val • e (P.lieMap X') =
      σ (algebraMap A L a.val) • s (e (P.lieMap X))
    rw [hscalar, ht, LinearEquiv.apply_symm_apply]
  · exact congruenceLieHom_of_tangentPoint _ hM h hm a X _ hX
  · exact congruenceLieHom_of_tangentPoint _ hM h hm a X' _ hX'

/-- The representatives of `congruenceLieHom_coefficientConjugate_representatives`
for a kernel point and its image under `coefficientConjugateKernel`. -/
theorem congruenceLieHom_coefficientConjugateKernel_representatives
    (hM : (M_A).IsSmooth) (σ : L ≃ₐ[K] L)
    (hσ : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (a : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A))
    (hSpan : (IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A) = Ideal.span {a.val})
    (ha : α a.val = a.val) (x : (M_A).congruenceKernelAt n) :
    ∃ Y Y' : (M_A).lieLatticeAt n,
      Y'.val = (GenericLie.equiv A (baseChanged K L G)).symm
        (Lie.baseChangeGaloisEquiv K L G σ (GenericLie.equiv A (baseChanged K L G) Y.val)) ∧
      (M_A).congruenceLieHom hM h hm ((M_A).congruenceSubgroupEquiv n x) =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y) ∧
      (M_A).congruenceLieHom hM h hm
          ((M_A).congruenceSubgroupEquiv n (M.coefficientConjugateKernel A L α n x)) =
        Multiplicative.ofAdd (Submodule.Quotient.mk Y') :=
  M.congruenceLieHom_coefficientConjugate_representatives A L α hM σ hσ h hm a hSpan ha x
    (M.coefficientConjugateKernel A L α n x) rfl

end Langlands.GroupScheme.IntegralModel
