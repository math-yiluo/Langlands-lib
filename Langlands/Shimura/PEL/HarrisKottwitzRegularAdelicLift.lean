import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicConjugator
import Langlands.Shimura.PEL.HarrisKottwitzStableLocalUnits
import Langlands.Shimura.PEL.HarrisKottwitzAdelicTransporterPoints
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointDescent
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.TraceFormula.DivisionAlgebraRationalConjugacy

/-! # Rational lifts of regular stable adelic classes -/

noncomputable section

open NumberField (IsTotallyReal IsTotallyComplex RingOfIntegers)
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.HarrisClozel
open scoped TensorProduct NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzUnramified KottwitzUnramified.PadicCharts

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local instance (priority := 2000) regularLiftCompletionAlgebra (q : FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ q) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ q

local notation "s" => D.rationalInvolution
local notation "sE" => D.involution
local notation "Af" => FiniteAdeles ℚ
local notation "sAf" => (s).baseChange Af
local notation "sQ" q:max => (s).baseChange (FiniteCompletion ℚ q)
local notation "qUnit" q:max x:max => (sQ q).underlyingUnit ((s).finiteLocalMap q x)
local notation "pUnit" v:max x:max => finiteCompletionUnit v ((sAf).underlyingUnit x)
local notation "atFinite" => (s).finiteAdelicDiagonal
local notation "below" v:max => HeightOneSpectrum.under (RingOfIntegers ℚ) v

omit [IsTotallyReal E] [IsScalarTower ℚ E A] [Module.Finite ℚ A] in
private theorem finiteCompletionTensorMap_tmul_eq (v : FinitePlace E)
    (r : FiniteCompletion ℚ (below v)) (a : A) :
    finiteCompletionTensorMap (A := A) v (r ⊗ₜ[ℚ] a) =
      FiniteExtension.completionMap (below v) v r ⊗ₜ[E] a := rfl

omit [IsTotallyReal E] [Module.Finite ℚ A] in
private theorem placeUnitsEquiv_apply_under (v : FinitePlace E)
    (g : (FiniteCompletion ℚ (below v) ⊗[ℚ] A)ˣ) :
    PlaceTensor.placeUnitsEquiv (below v) A g ⟨v, liesOver_under v⟩ =
      Units.map (finiteCompletionTensorMap (A := A) v).toMonoidHom g := by
  apply Units.ext
  rw [PlaceTensor.placeUnitsEquiv_apply]
  change PlaceTensor.placeTensorEquiv (below v) A g.val ⟨v, liesOver_under v⟩ =
    finiteCompletionTensorMap (A := A) v g.val
  generalize g.val = z
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
      rw [PlaceTensor.placeTensorEquiv_tmul, finiteCompletionTensorMap_tmul_eq]
  | add z₁ z₂ h₁ h₂ =>
      simp only [_root_.map_add, Pi.add_apply, h₁, h₂]

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
set_option maxRecDepth 1024 in
private theorem isConj_rationalLocalUnits_of_finiteCompletionUnits
    {x y : (s).FiniteAdelicPoints} (h : ∀ v : FinitePlace E, IsConj (pUnit v x) (pUnit v y))
    (q : FinitePlace ℚ) :
    IsConj (qUnit q x) (qUnit q y) := by
  let e := PlaceTensor.placeUnitsEquiv (K := E) q A
  have hl (w : FinitePlacesAbove E q) : IsConj (e (qUnit q x) w) (e (qUnit q y) w) := by
    obtain ⟨v, hv⟩ := w
    have hq : q = below v := HeightOneSpectrum.ext hv.over
    subst q
    dsimp only [e]
    rw [placeUnitsEquiv_apply_under, placeUnitsEquiv_apply_under,
      ← D.finiteCompletionUnit_finiteLocalMap, ← D.finiteCompletionUnit_finiteLocalMap]
    exact h v
  choose u hu using fun w => isConj_iff.mp (hl w)
  have he : IsConj (e (qUnit q x)) (e (qUnit q y)) :=
    isConj_iff.mpr ⟨u, funext hu⟩
  have hr := e.symm.toMonoidHom.map_isConj he
  change IsConj (e.symm (e (qUnit q x))) (e.symm (e (qUnit q y))) at hr
  simpa only [MulEquiv.symm_apply_apply] using hr

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
private theorem finiteCompletionTensorMap_involution (v : FinitePlace E)
    (z : FiniteCompletion ℚ (below v) ⊗[ℚ] A) :
    finiteCompletionTensorMap v ((sQ (below v)) z) =
      (sE).baseChange (FiniteCompletion E v) (finiteCompletionTensorMap v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
      rw [baseChange_tmul, finiteCompletionTensorMap_tmul_eq,
        finiteCompletionTensorMap_tmul_eq, baseChange_tmul]
      rfl
  | add z₁ z₂ h₁ h₂ => simp only [_root_.map_add, h₁, h₂]

variable [FiniteDimensional F A]

local notation "bQ" => divisionIntegralBasis F A
local notation "bE" => D.totallyRealBasis

omit [IsScalarTower ℚ E A] [Module.Finite ℚ A] in
private theorem eventually_integral_finiteCompletionTensorMap :
    ∀ᶠ v : FinitePlace E in cofinite,
      ∀ z : FiniteCompletion ℚ (below v) ⊗[ℚ] A,
        (∀ j, ((bQ).baseChange (FiniteCompletion ℚ (below v))).repr z j ∈
          (below v).adicCompletionIntegers ℚ) →
        ∀ i, ((bE).baseChange (FiniteCompletion E v)).repr (finiteCompletionTensorMap v z) i ∈
          v.adicCompletionIntegers E := by
  have h : ∀ᶠ v : FinitePlace E in cofinite, ∀ i j,
      algebraMap E (FiniteCompletion E v) ((bE).repr ((bQ) j) i) ∈ v.adicCompletionIntegers E :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (algebraMap E (FiniteAdeles E) ((bE).repr ((bQ) j) i)).2
  filter_upwards [h] with v hv z hz i
  let T := FiniteCompletion E v
  let R := FiniteCompletion ℚ (below v)
  let f := FiniteExtension.completionMap (below v) v
  let c := ((bQ).baseChange R).repr z
  have hsum : finiteCompletionTensorMap v z = ∑ j, f (c j) ⊗ₜ[E] (bQ) j := by
    calc
      _ = finiteCompletionTensorMap v (∑ j, c j ⊗ₜ[ℚ] (bQ) j) :=
        congrArg (finiteCompletionTensorMap v) (ReducedNorm.sum_coordinates_tmul (bQ) R z).symm
      _ = _ := by
        rw [_root_.map_sum]
        exact Finset.sum_congr rfl fun j _ => finiteCompletionTensorMap_tmul_eq v (c j) ((bQ) j)
  rw [hsum]
  simp only [_root_.map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def]
  exact sum_mem fun j _ =>
    mul_mem (hv i j) ((FiniteExtension.completionMap_mem_integers_iff (below v) v (c j)).mpr (hz j))

set_option maxRecDepth 1024 in
private theorem hasCofiniteIntegralUnitaryConjugators_of_chartConjugators
    {x y : (s).FiniteAdelicPoints}
    (h : ∀ᶠ q : FinitePlace ℚ in cofinite, D.HasIntegralUnitaryChartConjugatorAt x y q) :
    D.HasCofiniteIntegralUnitaryConjugators x y := by
  have hchart := (tendsto_under_cofinite (K := ℚ) (L := E)).eventually h
  filter_upwards [hchart, D.eventually_integral_finiteCompletionTensorMap] with v hv hInt
  obtain ⟨c, hc, u, hu, huR, he⟩ := hv
  let f := finiteCompletionTensorMap (A := A) v
  let fU := Units.map f.toMonoidHom
  have huE : fU u ∈ ((sE).baseChange (FiniteCompletion E v)).unitary := by
    rw [AlgebraInvolution.mem_unitary_iff]
    change f u.val * (sE).baseChange (FiniteCompletion E v) (f u.val) = 1
    rw [← D.finiteCompletionTensorMap_involution, ← _root_.map_mul,
      ((sQ (below v)).mem_unitary_iff u).mp hu, _root_.map_one]
  have heE : (fU u)⁻¹ * pUnit v x * fU u = pUnit v y := by
    rw [D.finiteCompletionUnit_finiteLocalMap, D.finiteCompletionUnit_finiteLocalMap]
    simpa only [_root_.map_mul, _root_.map_inv] using congrArg fU he
  rw [mem_chartIntegralUnits, hc, hc] at huR
  refine ⟨fU u, huE, heE, hInt u.val huR.1, ?_⟩
  rw [← _root_.map_inv fU u]
  exact hInt (u⁻¹).val huR.2

/-- Local ambient conjugacies of a regular rational similitude of the same
multiplier give integral unitary conjugators at almost every finite place
of the totally real field. -/
theorem hasCofiniteIntegralUnitaryConjugators_of_regular
    (γ : (s).similitudes) (hreg : PEL.KottwitzPointCount.IsRegularRational D γ)
    (y : (s).FiniteAdelicPoints)
    (hm : Points.multiplier s Af (atFinite γ) = Points.multiplier s Af y)
    (hconj : ∀ v : FinitePlace E, IsConj (pUnit v (atFinite γ)) (pUnit v y)) :
    D.HasCofiniteIntegralUnitaryConjugators (atFinite γ) y :=
  D.hasCofiniteIntegralUnitaryConjugators_of_chartConjugators
    (D.eventually_hasIntegralUnitaryChartConjugatorAt γ hreg y hm
      (D.isConj_rationalLocalUnits_of_finiteCompletionUnits hconj))

section GeometricConjugacy

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

omit [IsScalarTower E F A] [FiniteDimensional F A] [Module.Finite ℚ A] in
private theorem affinePointMap_rational_eq_section_comp (K : Type) [Field K] [Algebra ℚ K]
    (z : RationalGroupPoints ℚ D.rationalGroupScheme) :
    D.rationalGroupScheme.affinePointMap (CommAlgCat.ofHom (Algebra.ofId ℚ K)) z =
      toUnit (ringTest ℚ K) ≫ ((ringTestSelfIso ℚ).inv ≫ z) := by
  rw [GroupScheme.affinePointMap_apply, ← Category.assoc]
  apply congrArg (· ≫ z)
  apply (cancel_mono (ringTestSelfIso ℚ).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact toUnit_unique _ _

omit [IsScalarTower E F A] [FiniteDimensional F A] [Module.Finite ℚ A] in
/-- Conjugacy between rational similitudes over any field extension gives
conjugacy over the algebraic closure, by taking a point of the transporter. -/
theorem isGeometricallyConjugate_of_isConj_diagonalPoints (K : Type) [Field K] [Algebra ℚ K]
    {g₁ g₂ : (s).similitudes} (h : IsConj ((s).diagonalPoints K g₁) ((s).diagonalPoints K g₂)) :
    (s).IsGeometricallyConjugate g₁ g₂ := by
  let G := D.rationalGroupScheme
  let x := D.rationalPointsEquiv.symm g₁
  let y := D.rationalPointsEquiv.symm g₂
  let x₀ : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ G.X := (ringTestSelfIso ℚ).inv ≫ x
  let y₀ : 𝟙_ (Over (Spec (CommRingCat.of ℚ))) ⟶ G.X := (ringTestSelfIso ℚ).inv ≫ y
  let o := G.conjugationOrbitMap x₀
  let T := pullback y₀ o
  have hpoints (L : Type) [Field L] [Algebra ℚ L] :
      IsConj (toUnit (ringTest ℚ L) ≫ x₀) (toUnit (ringTest ℚ L) ≫ y₀) ↔
        IsConj ((s).diagonalPoints L g₁) ((s).diagonalPoints L g₂) := by
    rw [← D.affinePointMap_rational_eq_section_comp L x,
      ← D.affinePointMap_rational_eq_section_comp L y]
    let f := CommAlgCat.ofHom (Algebra.ofId ℚ L)
    let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ L)
    have hx : e (G.affinePointMap f x) = (s).diagonalPoints L g₁ :=
      (D.affinePointsEquiv_affinePointMap_rational f x).trans
        (congrArg ((s).diagonalPoints L) (D.rationalPointsEquiv.apply_symm_apply g₁))
    have hy : e (G.affinePointMap f y) = (s).diagonalPoints L g₂ :=
      (D.affinePointsEquiv_affinePointMap_rational f y).trans
        (congrArg ((s).diagonalPoints L) (D.rationalPointsEquiv.apply_symm_apply g₂))
    change IsConj (G.affinePointMap f x) (G.affinePointMap f y) ↔ _
    rw [← hx, ← hy]
    refine ⟨e.toMonoidHom.map_isConj, fun he ↦ ?_⟩
    have hh := e.symm.toMonoidHom.map_isConj he
    change IsConj (e.symm (e (G.affinePointMap f x))) (e.symm (e (G.affinePointMap f y))) at hh
    simpa only [e.symm_apply_apply] using hh
  obtain ⟨k, hk⟩ := isConj_iff.mp ((hpoints K).mpr h)
  let p : RingPoint ℚ T K :=
    pullback.lift (toUnit _) k (by rw [comp_conjugationOrbitMap G x₀ k, hk])
  have : Nonempty T.left := ⟨p.left (IsLocalRing.closedPoint K)⟩
  have : IsSeparated G.X.hom := by
    change IsSeparated (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ ((s).similitudeCoordinateRing D.rationalBasis))))
    infer_instance
  have : IsClosedImmersion (pullback.snd y₀ o).left := isClosedImmersion_transporter_snd x₀ y₀
  have : LocallyOfFiniteType G.X.hom := D.rationalGroupScheme_locallyOfFiniteType
  have : LocallyOfFiniteType T.hom := by
    rw [← Over.w (pullback.snd y₀ o)]
    infer_instance
  obtain ⟨q⟩ := FiniteFieldTorsorPoint.nonempty_ringPoint_of_locallyOfFiniteType
    (X := T) (AlgebraicClosure ℚ)
  apply (hpoints (AlgebraicClosure ℚ)).mp
  refine isConj_iff.mpr ⟨q ≫ pullback.snd y₀ o, ?_⟩
  calc _ = (q ≫ pullback.snd y₀ o) ≫ o := (comp_conjugationOrbitMap G x₀ _).symm
    _ = (q ≫ pullback.fst y₀ o) ≫ y₀ := by simp only [Category.assoc, pullback.condition, o]
    _ = _ := by rw [toUnit_unique (q ≫ pullback.fst y₀ o) (toUnit _)]

end GeometricConjugacy

open KottwitzGlobal TraceFormula

private theorem exists_rationalLift_of_hasStableLocalComponents_of_tower
    (hD : D.IsDivision) (γ : (s).similitudes) (hreg : PEL.KottwitzPointCount.IsRegularRational D γ)
    (x : (s).Points ℝ) (y : (s).FiniteAdelicPoints) (h : HasStableLocalComponents D γ x y) :
    ∃ η : (s).similitudes, (s).IsGeometricallyConjugate γ η ∧
      IsConj ((s).diagonalPoints ℝ η) x ∧ IsConj (atFinite η) y := by
  have hdiag (v : FinitePlace E) (z : (s).similitudes) :
      pUnit v (atFinite z) = extendUnit (FiniteCompletion E v) ((s).underlyingUnit z) :=
    finiteCompletionUnit_extendUnit v ((s).underlyingUnit z)
  obtain ⟨hx, hy, hreal, hfinite⟩ := D.multiplier_eq_and_isConj_units_of_stableLocalComponents h
  have hintegral := D.hasCofiniteIntegralUnitaryConjugators_of_regular γ hreg y hy
    (fun v => (hdiag v γ).symm ▸ hfinite v)
  have hcofinite : ∀ᶠ v : FinitePlace E in cofinite,
      IsTwistedConjugate ((sE).baseChange (FiniteCompletion E v)).unitary (MonoidHom.id _)
        (extendUnit (FiniteCompletion E v) ((s).underlyingUnit γ)) (pUnit v y) := by
    filter_upwards [hintegral] with v hv
    obtain ⟨u, hu, heq, -, -⟩ := hv
    rw [← hdiag v γ]
    exact ⟨u, hu, heq⟩
  obtain ⟨η, hm, ⟨d, hd⟩, hηreal, hηfinite⟩ :=
    D.exists_rationalRepresentative_of_localUnitaryClasses hD γ x y hx hy hreal hfinite hcofinite
  have hηreg : PEL.KottwitzPointCount.IsRegularRational D η := by
    let : DivisionRing A := D.divisionRingOfIsDivision hD
    let : FiniteDimensional F A := D.finite
    let : Algebra.IsCentral F A := D.central
    change (reducedCharpoly F A ((s).underlyingUnit η : A)).Separable
    rw [hd, reducedCharpoly_units_conj]
    exact hreg
  have hηmult : Points.multiplier s Af (atFinite η) = Points.multiplier s Af y := by
    rw [← hy]
    simp only [finiteAdelicDiagonal, diagonalPoints_multiplier, hm]
  have hlocal (v : FinitePlace E) :
      IsTwistedConjugate ((sE).baseChange (FiniteCompletion E v)).unitary (MonoidHom.id _)
        (pUnit v (atFinite η)) (pUnit v y) := by
    rw [hdiag v η]
    exact hηfinite v
  have hηambient (v : FinitePlace E) : IsConj (pUnit v (atFinite η)) (pUnit v y) := by
    obtain ⟨u, -, hu⟩ := hlocal v
    exact isConj_iff.mpr ⟨u⁻¹, by simpa only [inv_inv, MonoidHom.id_apply] using hu⟩
  have hηconj := D.isConj_finiteAdelic_of_localUnitary_of_cofiniteIntegral hηmult hlocal
    (D.hasCofiniteIntegralUnitaryConjugators_of_regular η hηreg y hηmult hηambient)
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hcomplex : IsConj ((s).pointsMap j ((s).diagonalPoints ℝ γ))
      ((s).pointsMap j ((s).diagonalPoints ℝ η)) :=
    h.1.trans (((s).pointsMap j).map_isConj hηreal.symm)
  rw [pointsMap_diagonalPoints, pointsMap_diagonalPoints] at hcomplex
  exact ⟨η, D.isGeometricallyConjugate_of_isConj_diagonalPoints ℂ hcomplex, hηreal, hηconj⟩

set_option maxHeartbeats 1500000 in
omit [IsScalarTower E F A] [FiniteDimensional F A] in
/-- A real and finite adelic class locally stably conjugate to a regular
rational similitude of a division algebra has a rational representative in
the same geometric class. -/
theorem exists_rationalLift_of_hasStableLocalComponents
    (hD : D.IsDivision) (γ : (s).similitudes) (hreg : PEL.KottwitzPointCount.IsRegularRational D γ)
    (x : (s).Points ℝ) (y : (s).FiniteAdelicPoints) (h : HasStableLocalComponents D γ x y) :
    ∃ η : (s).similitudes, (s).IsGeometricallyConjugate γ η ∧
      IsConj ((s).diagonalPoints ℝ η) x ∧ IsConj (atFinite η) y := by
  let : Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  let : FiniteDimensional F A := D.finite
  have hdegree : Module.finrank ℚ F = Module.finrank ℚ E * 2 := by
    rw [← Module.finrank_mul_finrank ℚ E F, Algebra.IsQuadraticExtension.finrank_eq_two E F]
  have hlift (x : E) : ∃ y : F, algebraMap F A y = algebraMap E A x := by
    apply (Algebra.mem_bot (R := F)).mp
    apply Algebra.IsCentral.out
    exact Subalgebra.mem_center_iff.mpr (fun a => (Algebra.commutes x a).symm)
  choose f hf using hlift
  let e : E →+* F :=
    { toFun := f
      map_one' := (algebraMap F A).injective (by simp only [hf, _root_.map_one])
      map_mul' := fun a b => (algebraMap F A).injective (by simp only [_root_.map_mul, hf])
      map_zero' := (algebraMap F A).injective (by simp only [hf, map_zero])
      map_add' := fun a b => (algebraMap F A).injective (by simp only [map_add, hf]) }
  let involution := D.involution
  have onCenter := D.onCenter
  have rank_gt_one := D.rank_gt_one
  have central := D.central
  have simple := D.simple
  have finite := D.finite
  have dimension := D.dimension
  let : Algebra E F := e.toAlgebra
  let : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq (fun a => (hf a).symm)
  let : Algebra.IsQuadraticExtension E F :=
    { finrank_eq_two' := Nat.eq_of_mul_eq_mul_left
        (show 0 < Module.finrank ℚ E from Module.finrank_pos)
        ((Module.finrank_mul_finrank ℚ E F).trans hdegree) }
  let D' : CentralSimpleUnitaryData E F A n :=
    { involution := involution
      onCenter := onCenter
      rank_gt_one := rank_gt_one
      central := central
      simple := simple
      finite := finite
      dimension := dimension }
  exact D'.exists_rationalLift_of_hasStableLocalComponents_of_tower hD γ hreg x y h

omit [IsScalarTower E F A] [FiniteDimensional F A] in
/-- Every ordinary adelic class in a regular rational stable class has a rational lift. -/
theorem nonempty_regularAdelicLift (hD : D.IsDivision) (a : RegularRationalStableClass D)
    (b : RegularAdelicClass D a) : Nonempty (RegularAdelicLift D a b) := by
  let z := Quotient.out b
  obtain ⟨η, hη⟩ := D.exists_rationalLift_of_hasStableLocalComponents hD a.representative.val
    a.representative.property z.val.1 z.val.2 z.property
  exact ⟨⟨η, hη⟩⟩

omit [IsScalarTower E F A] [FiniteDimensional F A] in
/-- Rational points meet the adelic classes in a real-elliptic regular stable class. -/
theorem regularAdelicClassesMet : RegularAdelicClassesMetStatement D := by
  intro hD γ hreg _ x y h
  exact D.exists_rationalLift_of_hasStableLocalComponents hD γ hreg x y h

end Langlands.Shimura.CentralSimpleUnitaryData
