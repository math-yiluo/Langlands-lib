import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers
import Langlands.Shimura.Unitary.KottwitzRegularLocalCentralizerSigns

/-! # Unit signs for regular centralizers -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory NumberField
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BaseChange Langlands.CentralSimple Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Shimura.HarrisClozel
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

local notation "testSpec" R:max => (algSpec (CommRingCat.of ℚ)).obj (Opposite.op R)

set_option maxHeartbeats 90000 in
private theorem restrict_rational_section
    (H : GroupScheme (Spec (CommRingCat.of ℚ))) (R : CommAlgCat ℚ) (x : rationalPoints H) :
    toUnit (testSpec R) ≫ x =
      H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId ℚ R)) (rationalCoeffEquiv ℚ H x) := by
  rw [GroupScheme.affinePointMap_apply]
  let a : CommAlgCat.of ℚ ℚ ⟶ R := CommAlgCat.ofHom (Algebra.ofId ℚ R)
  let f := (algSpec (CommRingCat.of ℚ)).map a.op
  let i : testSpec (CommAlgCat.of ℚ ℚ) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) :=
    (ringTestSelfIso ℚ).hom
  change toUnit (testSpec R) ≫ x = f ≫ (i ≫ x)
  exact (congrArg (fun h => h ≫ x) (toUnit_unique (toUnit (testSpec R)) (f ≫ i))).trans
    (Category.assoc f i x)

section Rational

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "unitOf" t:max => (σ).underlyingUnit t

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
private theorem commute_of_regular_rational {gamma : (σ).similitudes}
    (hgamma : IsRegularRational D gamma) (x y : A)
    (hx : Commute x (unitOf gamma : A)) (hy : Commute y (unitOf gamma : A)) : Commute x y := by
  let := D.finite
  let := D.central
  let := D.simple
  let L := finiteGaloisSplittingField K A
  let e := finiteGaloisSplittingChart K A
  let j := (e.restrictScalars K).toAlgHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[K] L ⊗[K] A)
  have hj : Function.Injective j :=
    e.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective)
  have hs : (j (unitOf gamma : A)).charpoly.Separable := by
    change (e ((1 : L) ⊗ₜ[K] (unitOf gamma : A))).charpoly.Separable
    rw [← reducedCharpoly_map_chart K A e]
    exact (show (reducedCharpoly K A (unitOf gamma : A)).Separable from hgamma).map
  have hxy := commute_of_separable_charpoly hs (hx.symm.map j) (hy.symm.map j)
  exact hj (by simpa only [map_mul] using hxy.eq)

private theorem mulEquiv_apply_symm_apply_twice {P Q S : Type}
    [Mul P] [Mul Q] [Mul S] (f : P ≃* Q) (g : Q ≃* S) (x : S) :
    g (f (f.symm (g.symm x))) = x := by simp

set_option maxHeartbeats 90000 in
omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem rationalSection_at_Q (gamma : (σ).similitudes) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)
        (rationalCoeffEquiv ℚ G (rationalSchemePoint D gamma)) =
      (σ).diagonalPoints ℚ gamma :=
  mulEquiv_apply_symm_apply_twice (rationalCoeffEquiv ℚ G)
    (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)) ((σ).diagonalPoints ℚ gamma)

set_option maxHeartbeats 90000 in
omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem rationalSection_apply (R : CommAlgCat ℚ) (gamma : (σ).similitudes) :
    D.rationalAffinePointsEquiv R (toUnit (testSpec R) ≫ rationalSchemePoint D gamma) =
      (σ).diagonalPoints R gamma := by
  let a : CommAlgCat.of ℚ ℚ ⟶ R := CommAlgCat.ofHom (Algebra.ofId ℚ R)
  let e := D.rationalAffinePointsEquiv R
  let x := rationalSchemePoint D gamma
  refine (congrArg e (restrict_rational_section G R x)).trans ?_
  refine (D.rationalAffinePointsEquiv_naturality a (rationalCoeffEquiv ℚ G x)).trans ?_
  exact (congrArg ((σ).baseChangeMap a) (rationalSection_at_Q D gamma)).trans
    ((σ).pointsMap_diagonalPoints a.hom gamma)

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- Separability of the reduced characteristic polynomial makes the rational
centralizer a commutative group scheme. -/
theorem rationalCentralizer_isCommMonObj {gamma : (σ).similitudes}
    (hgamma : IsRegularRational D gamma) : IsCommMonObj (rationalCentralizer D gamma).group.X := by
  let I := rationalCentralizer D gamma
  let : IsAffineHom I.group.X.hom := I.closed.isAffineHom
  let : IsAffine I.group.X.left := isAffine_of_isAffineHom I.group.X.hom
  apply isCommMonObj_of_affinePoints_commute
  intro R x y
  let e := D.rationalAffinePointsEquiv R
  let i := I.group.affinePointsTarget I.hom R
  have hi : Function.Injective i := fun _ _ h => I.represents.1.right_cancellation _ _ h
  change x * y = y * x
  apply hi
  apply e.injective
  rw [map_mul, map_mul, map_mul, map_mul]
  let s := toUnit (testSpec R) ≫ rationalSchemePoint D gamma
  have hx : Commute (i x) s :=
    (mem_pointCentralizer G _ _).mp (I.represents.pointsEquiv (testSpec R) x).property
  have hy : Commute (i y) s :=
    (mem_pointCentralizer G _ _).mp (I.represents.pointsEquiv (testSpec R) y).property
  have hx' := hx.map e.toMonoidHom
  have hy' := hy.map e.toMonoidHom
  change Commute (e (i x)) (e s) at hx'
  change Commute (e (i y)) (e s) at hy'
  have hs : e s = (σ).diagonalPoints R gamma := rationalSection_apply D R gamma
  rw [hs] at hx' hy'
  let u := ((σ).baseChange R).underlyingUnit
  have h := commute_of_commute_extendUnit (k := ℚ) (unitOf gamma)
    (commute_of_regular_rational D hgamma) R (u (e (i x))) (u (e (i y))) (hx'.map u) (hy'.map u)
  apply Subtype.ext
  exact Prod.ext h.eq (mul_comm _ _)

set_option backward.isDefEq.respectTransparency.types false in
omit [Module.Finite ℚ A] in
private theorem baseChangedCentralizer_isCommMonObj {F L : Type} [Field F] [Field L]
    [Algebra ℚ F] [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
    {gamma : (σ).similitudes} (hgamma : IsRegularRational D gamma)
    (w : (σ).Points F)
    (hw : IsConj ((σ).diagonalPoints L gamma)
      ((σ).pointsMap (IsScalarTower.toAlgHom ℚ F L) w)) :
    let z := (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ F)).symm w
    let y := (baseChangeCoeffEquiv ℚ F G).symm z
    IsCommMonObj (SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
      ((baseChanged ℚ F G).pointCentralizer_isClosedRepresentable y)).group.X := by
  let b := baseMap ℚ F
  let c := baseMap F L
  let d := baseMap ℚ L
  let a := CommAlgCat.ofHom (IsScalarTower.toAlgHom ℚ F L)
  let q : testSpec (CommAlgCat.of ℚ L) ⟶ testSpec (CommAlgCat.of ℚ F) :=
    (algSpec (CommRingCat.of ℚ)).map a.op
  have hd : c ≫ b = d := baseMap_tower ℚ F L
  let r : Over.mk (c ≫ b) ⟶ testSpec (CommAlgCat.of ℚ L) := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ d = c ≫ b
    simpa only [Category.id_comp] using hd.symm)
  let z := (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ F)).symm w
  let x := rationalSchemePoint D gamma
  let I := rationalCentralizer D gamma
  let y := (baseChangeCoeffEquiv ℚ F G).symm z
  let J := SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
    ((baseChanged ℚ F G).pointCentralizer_isClosedRepresentable y)
  change IsCommMonObj J.group.X
  obtain ⟨k, hk⟩ := isConj_iff.mp hw
  let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ L)
  let k₀ := e.symm k
  have hk₀ : k₀ * (toUnit (testSpec (CommAlgCat.of ℚ L)) ≫ x) * k₀⁻¹ = q ≫ z := by
    apply e.injective
    rw [map_mul, map_mul, map_inv, rationalSection_apply D, D.rationalAffinePointsEquiv_naturality]
    simp only [e, k₀, z, MulEquiv.apply_symm_apply]
    exact hk
  let qc : Over.mk (c ≫ b) ⟶ testSpec (CommAlgCat.of ℚ F) :=
    Over.homMk c (by rfl)
  have hrq : r ≫ q = qc := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    exact Category.id_comp _
  have hk₁ : (r ≫ k₀) * (toUnit (Over.mk (c ≫ b)) ≫ x) * (r ≫ k₀)⁻¹ =
      qc ≫ z := by
    have h := congrArg (fun point => r ≫ point) hk₀
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc r (toUnit _) x, toUnit_unique (r ≫ toUnit _) (toUnit _),
      ← Category.assoc r q z, hrq] at h
    exact h
  have hJ := isRepresentedBy_pointCentralizer_baseChange_of_conj G b c J.represents (r ≫ k₀) hk₁
  let hI := I.represents.baseChange (c ≫ b)
  let : IsCommMonObj I.group.X := rationalCentralizer_isCommMonObj D hgamma
  let : IsCommMonObj ((GroupScheme.baseChange (c ≫ b)).obj I.group).X :=
    baseChange_isCommMonObj _ I.group
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F L
  let : Surjective c := hs
  let : Flat c := hf
  let : QuasiCompact c := hq
  exact isCommMonObj_of_baseChange c J.group
    (MultiplicativeTypeCharacterization.isCommMonObj_of_iso (hJ.isoOfIsRepresentedBy hI))

variable {p : ℕ} {M : Type uU} [Field M] [Algebra ℚ M]

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (AlgebraicClosure (FiniteCompletion ℚ v)) :=
  AlgebraicClosure.instAlgebra (FiniteCompletion ℚ v)

omit [Module.Finite ℚ A] in
/-- The centralizer scheme of each matching away component is commutative
when the rational entry is regular. -/
theorem awayCentralizerModel_isCommMonObj (t : KottwitzTriple D p M)
    (ht : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents)
    (v : PrimeToFinitePlace p) : IsCommMonObj (awayCentralizerModel D t.away v).X :=
  baseChangedCentralizer_isCommMonObj D (L := AlgebraicClosure (FiniteCompletion ℚ v.1)) ht
    (DefiniteForms.primeToLocalMap σ p v t.away) (hm v)

end Rational

/-- At every matching away component of a regular triple, the Kottwitz
centralizer sign is one. -/
def RegularAwayCentralizerSignsStatement : Prop :=
  ∀ {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
    [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {M : Type uU} [Field M] [Algebra ℚ M]
    (t : KottwitzTriple D p M),
  IsRegularRational D t.rational → t.HasMatchingAwayComponents →
  ∀ (v : PrimeToFinitePlace p) (Q : FiniteCentralizerSignData (awayCentralizerModel D t.away v)),
    Q.sign = 1

theorem regularAwayCentralizerSigns : RegularAwayCentralizerSignsStatement.{uU} := by
  intro E K A hE hEn hEr hK hKn hKc hEK hEKq hA hEA hKA hEKA hQA hQEA hQKA hQfin n D p hp M hM hQM
    t ht hm v Q
  let : IsCommMonObj (awayCentralizerModel D t.away v).X :=
    awayCentralizerModel_isCommMonObj D t ht hm v
  exact Q.sign_eq_one_of_commutative

/-- All the local Kottwitz signs in the commutative centralizer statement
are one. -/
theorem commutativeCentralizerSign : CommutativeCentralizerSignStatement.{u, v, w, uU} :=
  ⟨commutativeLocalCentralizerSign, fun B => regularLocalCentralizerSigns B,
    regularAwayCentralizerSigns⟩

end Langlands.Shimura.KottwitzLocal
