import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels
import Langlands.Geometry.Building.MultipliableRootGroupHeisenbergCoordinates
import Langlands.GroupScheme.IntegralModel.SchemeMorphismExtension
import Langlands.GroupScheme.IntegralModel.CocharacterConjugationAction
import Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion

/-! # A retraction of a multipliable root group adapted to the lattice charts

Let `a` be a relative root over the maximal unramified field `K` with `2a` a relative root, and
let valued unitary coordinates `R_{E/K} U_{L/E} → U_a` carry a Heisenberg normal form of a
representative `j_U : U → G` of `U_a` (`ValuedUnitaryHeisenbergCoordinates`), with comparison
homomorphism `ψ : R_{E/K} U_{L/E} → U`. Here `K ⊆ E ⊆ L` with `L/E` separable quadratic; write
`X = U_{L/E}`, a group over `E`, and `Z = U^0_{L/E}` for its central subgroup. A parameter
`(u, v) ∈ X(E)` gives a `K`-point of the Weil restriction `R_{E/K} X`, and the image of that
point in `G(K)` is the coordinate point of `(u, v)`.

The chart data of the normal form consist of `K`-linear maps `A` (bijective) and `B` on `L`
and a `K`-bilinear map `H` on `L × L`. The quadratic correction is
`Q(A u) = -(H(u, u) + B(t u σ(u)))`, where `t = traceOneMax` is the trace-one element of
maximal valuation used by the lattice charts, and the retraction
`incl(w) · sec(x) ↦ w + Q(x)` of the normal form is a morphism of schemes from `U` to the
representative `U₂` of `U_{2a}`. Its definition does not involve `ψ`.

The point computations assume `Q.IsChart`: `ψ` sends the Weil-restriction point of a parameter
`(u, v)` to the chart point `incl(B v + H(u, u)) · sec(A u)` of the normal form. Under this
assumption, applying to the Weil-restriction point of `(u, v)` first `ψ`, then the retraction,
then `incl : U₂ → U` and then `j_U` gives the coordinate point of the central parameter
`(0, v - t u σ(u))`.

Assume `Q.IsChart`, `Q.coords.IsDoubleRootCentral` (the coordinate point of a parameter
`(u, v)` lies in `U_{2a}(K)` exactly when `u = 0`) and `r ≥ 0`. Then the composite above takes
every parameter whose coordinate point lies in the block `U_{a,x,r} U_{2a,x,r}` to a point of
`U_{2a,x,r}`: by the Library's form of KP Lemma C.4.2 (`exists_fieldPoint_iff`, applied to the
quadratic extension `L/E`) the parameters of the block, the elements of
`X(E)_{r'} · Z(E)_s`, are the field points of the coordinate data `latticeData r' s` with
coordinates in the integers of `E`, where `r' = latticeDepth x r` and
`s = 2 latticeDepth x (r/2) ≤ 2r'`, and the central parameter keeps the central coordinate.
-/

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option allowUnsafeReducibility true in
attribute [local irreducible] Corepresented.groupScheme AffineWeil.corepresentableBy

attribute [local instance] SU3Root.unitaryParameterGroup_isAffine
  SU3Root.unitaryParameterGroup_locallyOfFiniteType

/-! ### The block meets the doubled root group in its filtration subgroup -/

section Block

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]

/-- For `r ≥ 0`, a point of the block `U_{a,y,r} U_{2a,y,r}` lying in `U_{2a}(K)` lies in
`U_{2a,y,r}`. -/
theorem mem_filtration_double_of_mem_filtrationBlock (B : MaximalUnramified.BuildingData F G)
    (y : B.Apartment) (a : relativeRoots B.i)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) {r : ℝ} (hr : 0 ≤ r)
    {g : rationalPoints G} (hg : g ∈ B.apartment.filtrationBlock y (fun _ => r) a)
    (hg2 : g ∈ rootGroupPoints B.i (2 • (a : characterLattice B.S))) :
    g ∈ B.apartment.filtration y (2 • (a : characterLattice B.S)) r := by
  rw [KPApartmentData.mem_filtrationBlock,
    B.apartment.doubleFiltration_of_mem y (a : characterLattice B.S) _ h2] at hg
  obtain ⟨u, hu, v, hv, rfl⟩ := hg
  have hv' : v ∈ rootGroupPoints B.i (2 • (a : characterLattice B.S)) ∧
      (r : WithTop ℝ) ≤ y.val (2 • (a : characterLattice B.S)) v := hv
  have hu' : u ∈ rootGroupPoints B.i (a : characterLattice B.S) ∧
      (r : WithTop ℝ) ≤ y.val (a : characterLattice B.S) u := hu
  have hu2 : u ∈ rootGroupPoints B.i (2 • (a : characterLattice B.S)) := by
    have h := (rootGroupPoints B.i (2 • (a : characterLattice B.S))).mul_mem hg2
      ((rootGroupPoints B.i (2 • (a : characterLattice B.S))).inv_mem hv'.1)
    rwa [mul_inv_cancel_right] at h
  have hu'' : u ∈ B.apartment.filtration y (2 • (a : characterLattice B.S)) r := by
    refine KPApartmentData.mem_filtration.mpr ⟨hu2, ?_⟩
    rw [y.isValuation.double (a : characterLattice B.S) a.2 h2 u hu2, two_nsmul]
    have h0 : (0 : WithTop ℝ) ≤ y.val (a : characterLattice B.S) u :=
      le_trans (WithTop.coe_nonneg.mpr hr) hu'.2
    exact le_trans hu'.2 (le_add_of_nonneg_left h0)
  exact Subgroup.mul_mem _ hu'' hv

end Block

namespace ValuedUnitaryRootGroupCoordinates

open SU3Root

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (P : ValuedUnitaryRootGroupCoordinates B a)

/-- A `K`-point `g` of the Weil restriction `R_{E/K} X`, `X = U_{L/E}`, is an integral point of
the block model exactly when its parameter `P.pointsEquiv g ∈ X(E)` lies in
`X(E)_{r'} · Z(E)_s`, with `Z = U^0_{L/E}`, `r' = latticeDepth y r` and
`s = 2 latticeDepth y (r/2)`. -/
theorem mem_blockModel_integralPoints_iff (y : B.Apartment) (r : ℝ)
    (g : rationalPoints P.weilGroup) :
    g ∈ (P.blockModel y r).integralPoints ↔
      P.pointsEquiv g ∈ P.normalizedValuation_isRamified.filtrationProduct (P.latticeDepth y r)
        (2 * P.latticeDepth y (r / 2)) := by
  with_reducible
    exact P.normalizedValuation_isRamified.mem_integralPoints_canonicalWeilLatticeModel_iff
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
      P.integers P.base P.extension P.normalizedValuation_isValuationIntegers
      (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)) g

/-- **The central companion of a block point.** The coordinate point of a parameter
`p ∈ U_{L/E}(E)` is the image in `G(K)`, under the coordinate inclusion, of the `K`-point
`P.pointsEquiv.symm p` of the Weil restriction `R_{E/K} U_{L/E}`. Assume
`P.IsDoubleRootCentral` and that `2a` is a relative root. For `r ≥ 0` and a parameter
`p = (u, v)` whose coordinate point lies in the block `U_{a,y,r} U_{2a,y,r}`, the central
parameter `p₀ = (0, v - t u σ(u))` (with `t = traceOneMax`, the trace-one element of maximal
valuation of the lattice charts) exists and its coordinate point lies in `U_{2a,y,r}`. -/
theorem exists_central_mem_filtration (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) {r : ℝ}
    (hr : 0 ≤ r) (p : rationalParameters P.base P.extension)
    (hw : rationalPoints.map P.inclusion (P.pointsEquiv.symm p) ∈
      B.apartment.filtrationBlock y (fun _ => r) a) :
    ∃ p₀ : rationalParameters P.base P.extension, p₀.first = 0 ∧
      p₀.second = p.second - P.normalizedValuation_isRamified.traceOneMax * p.first *
        conjugation P.base P.extension p.first ∧
      rationalPoints.map P.inclusion (P.pointsEquiv.symm p₀) ∈
        B.apartment.filtration y (2 • (a : characterLattice B.S)) r := by
  have hq := P.isRootSubgroup
  let := hq.1
  have hs : 2 * P.latticeDepth y (r / 2) ≤ 2 * P.latticeDepth y r := by
    have := P.latticeDepth_mono y (show r / 2 ≤ r by linarith)
    linarith
  -- The parameter lies in `X(E)_{r'} · Z(E)_s`.
  have hset := P.blockModel_integralPoints_map hP h2 y r
  have hw' := (Set.ext_iff.mp hset _).mpr hw
  obtain ⟨w', hw'', hww⟩ := hw'
  have hww' : w' = P.pointsEquiv.symm p := (cancel_mono P.inclusion.hom.hom).1 hww
  have hmem : P.pointsEquiv.symm p ∈ (P.blockModel y r).integralPoints := by
    rw [← hww']
    exact hw''
  have hp : p ∈ P.normalizedValuation_isRamified.filtrationProduct (P.latticeDepth y r)
      (2 * P.latticeDepth y (r / 2)) := by
    have h := (P.mem_blockModel_integralPoints_iff y r (P.pointsEquiv.symm p)).mp hmem
    rwa [MulEquiv.apply_symm_apply] at h
  obtain ⟨α, β, hαβ⟩ := (P.normalizedValuation_isRamified.exists_fieldPoint_iff
    P.normalizedValuation_isValuationIntegers _ _ hs p).mpr hp
  -- The central parameter with the same central coordinate.
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : rationalParameters P.base P.extension,
      p₀ = fieldPoint (P.normalizedValuation_isRamified.latticeData (P.latticeDepth y r)
        (2 * P.latticeDepth y (r / 2)))
        (fun i => algebraMap P.integers P.base ((0 : ULift.{u} (Fin 2) → P.integers) i))
        (algebraMap P.integers P.base β) := ⟨_, rfl⟩
  have hfirst : p₀.first = 0 := by
    have h := first_fieldPoint (P.normalizedValuation_isRamified.latticeData (P.latticeDepth y r)
        (2 * P.latticeDepth y (r / 2)))
      (fun i => algebraMap P.integers P.base ((0 : ULift.{u} (Fin 2) → P.integers) i))
      (algebraMap P.integers P.base β)
    rw [← hp₀] at h
    rw [h]
    simp
  have hD : (P.normalizedValuation_isRamified.latticeData (P.latticeDepth y r)
      (2 * P.latticeDepth y (r / 2)) :
        CoordinateData P.base P.extension (ULift.{u} (Fin 2))).traceOne =
      P.normalizedValuation_isRamified.traceOneMax := rfl
  have hsecond : p₀.second = p.second - P.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation P.base P.extension p.first := by
    have h1 := second_fieldPoint (P.normalizedValuation_isRamified.latticeData
        (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)))
      (fun i => algebraMap P.integers P.base (α i)) (algebraMap P.integers P.base β)
    have h2' := second_fieldPoint (P.normalizedValuation_isRamified.latticeData
        (P.latticeDepth y r) (2 * P.latticeDepth y (r / 2)))
      (fun i => algebraMap P.integers P.base ((0 : ULift.{u} (Fin 2) → P.integers) i))
      (algebraMap P.integers P.base β)
    rw [← hαβ, hD] at h1
    rw [← hp₀, hD, hfirst, map_zero, mul_zero, add_zero] at h2'
    linear_combination h2' - h1
  refine ⟨p₀, hfirst, hsecond, ?_⟩
  have hp₀mem : p₀ ∈ P.normalizedValuation_isRamified.filtrationProduct (P.latticeDepth y r)
      (2 * P.latticeDepth y (r / 2)) :=
    (P.normalizedValuation_isRamified.exists_fieldPoint_iff
      P.normalizedValuation_isValuationIntegers _ _ hs p₀).mp ⟨0, β, hp₀⟩
  have hmem₀ : P.pointsEquiv.symm p₀ ∈ (P.blockModel y r).integralPoints :=
    (P.mem_blockModel_integralPoints_iff y r (P.pointsEquiv.symm p₀)).mpr
      (by rw [MulEquiv.apply_symm_apply]; exact hp₀mem)
  have hblock := (Set.ext_iff.mp hset _).mp (P.map_inclusion_mem_map hmem₀)
  have h2a : rationalPoints.map P.inclusion (P.pointsEquiv.symm p₀) ∈
      rootGroupPoints B.i (2 • (a : characterLattice B.S)) :=
    (P.mem_rootGroupPoints_double_iff hP _).mpr (by rw [MulEquiv.apply_symm_apply]; exact hfirst)
  exact mem_filtration_double_of_mem_filtrationBlock B y a h2 hr hblock h2a

/-- The inverse canonical point comparison applies the two inverse coordinate maps in order. -/
private theorem canonicalWeilRationalPointsEquiv_symm_apply
    (A k O E L : Type u)
    [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]
    [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
    [Algebra A O] [Algebra A E] [Algebra k E]
    [IsScalarTower A O E] [IsScalarTower A k E]
    [Module.Finite A O] [Module.Projective A O] [Module.Finite k E] [Module.Projective k E]
    [Field L] [Algebra E L] [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]
    (p : rationalParameters E L) :
    (IntegralChart.canonicalWeilRationalPointsEquiv A k O E L).symm p =
      (AffineWeil.sectionsEquiv k E (unitaryParameterGroup E L)).symm
        ((unitaryRationalPointsEquiv E L).symm p) :=
  MulEquiv.symm_trans_apply (AffineWeil.sectionsEquiv k E (unitaryParameterGroup E L))
    (unitaryRationalPointsEquiv E L) p

attribute [local instance 1100] Module.Free.of_divisionRing in
/-- The rational point `P.pointsEquiv.symm p` of a parameter `p ∈ U_{L/E}(E)` is obtained by
applying first `unitaryRationalPointsEquiv.symm`, which gives the `E`-point of `U_{L/E}` with
parameter `p`, and then `AffineWeil.sectionsEquiv.symm`, which gives the corresponding
`K`-point of the Weil restriction `R_{E/K} U_{L/E}`. -/
theorem pointsEquiv_symm_eq (p : rationalParameters P.base P.extension) :
    P.pointsEquiv.symm p = (AffineWeil.sectionsEquiv (inertiaFixedField F) P.base
      (unitaryParameterGroup P.base P.extension)).symm
      ((unitaryRationalPointsEquiv P.base P.extension).symm p) := by
  let : Module.Projective (inertiaFixedField F) P.base := Module.Projective.of_free
  with_reducible
    exact canonicalWeilRationalPointsEquiv_symm_apply
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F)
      P.integers P.base P.extension p

end ValuedUnitaryRootGroupCoordinates

namespace ValuedUnitaryHeisenbergCoordinates

open SU3Root RelativeRoot RelativeRoot.UnitaryChartUpgrade

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (Q : ValuedUnitaryHeisenbergCoordinates B a)

/-! ### The quadratic correction -/

/-- The conjugation of `L / E`, as a `K`-linear map. -/
abbrev conjugationLinear : Q.coords.extension →ₗ[inertiaFixedField F] Q.coords.extension :=
  ((conjugation Q.coords.base Q.coords.extension).toAlgHom.restrictScalars
    (inertiaFixedField F)).toLinearMap

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
attribute [local instance 1100] Pi.Function.module Function.hasSMul Function.smulCommClass
  LinearMap.module in
/-- The `K`-bilinear form `(y, y') ↦ -(H(y, y') + B(t y σ(y')))`, with `t` the trace-one element
of the lattice charts. -/
def correctionForm : Q.coords.extension →ₗ[inertiaFixedField F]
    Q.coords.extension →ₗ[inertiaFixedField F] (Fin Q.m → inertiaFixedField F) :=
  -(Q.chartData.H + LinearMap.compr₂ (R := inertiaFixedField F) (A := inertiaFixedField F)
    (((LinearMap.mul (inertiaFixedField F) Q.coords.extension).compl₂ Q.conjugationLinear) ∘ₗ
      LinearMap.mulLeft (inertiaFixedField F) Q.coords.normalizedValuation_isRamified.traceOneMax)
    Q.chartData.B)

theorem correctionForm_apply (y y' : Q.coords.extension) :
    Q.correctionForm y y' = -(Q.chartData.H y y' + Q.chartData.B
      (Q.coords.normalizedValuation_isRamified.traceOneMax * y *
        conjugation Q.coords.base Q.coords.extension y')) := by
  simp [correctionForm, LinearMap.compr₂_apply, LinearMap.compl₂_apply]

/-- The coefficients of the quadratic correction in the coordinates `A`. -/
def correctionCoeff : Fin Q.d → Fin Q.d → Fin Q.m → inertiaFixedField F :=
  fun s t => Q.correctionForm
    ((LinearEquiv.ofBijective Q.chartData.A Q.chartData.bijective_A).symm
      (Pi.basisFun (inertiaFixedField F) (Fin Q.d) s))
    ((LinearEquiv.ofBijective Q.chartData.A Q.chartData.bijective_A).symm
      (Pi.basisFun (inertiaFixedField F) (Fin Q.d) t))

/-- The basis mapped back by `A` gives the coefficients of the associated quadratic map. -/
private theorem quad_bilinearCoefficients {K L : Type u} [Field K] [AddCommGroup L] [Module K L]
    {d m : ℕ} (A : L →ₗ[K] (Fin d → K)) (hA : Function.Bijective A)
    (H : L →ₗ[K] L →ₗ[K] (Fin m → K)) (x : L) :
    quad K (fun s t => H
      ((LinearEquiv.ofBijective A hA).symm (Pi.basisFun K (Fin d) s))
      ((LinearEquiv.ofBijective A hA).symm (Pi.basisFun K (Fin d) t))) (A x) = H x x := by
  let e := LinearEquiv.ofBijective A hA
  let v := fun i => e.symm (Pi.basisFun K (Fin d) i)
  have hsum : ∑ i, A x i • v i = x := by
    simpa only [v, Module.Basis.map_repr, Module.Basis.map_apply, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Pi.basisFun_repr, LinearEquiv.ofBijective_apply, e] using
        ((Pi.basisFun K (Fin d)).map e.symm).sum_repr x
  exact (bilin_sum_smul H v (A x)).symm.trans (congrArg (fun y => H y y) hsum)

/-- The quadratic correction in the coordinate `A u` is `-(H(u, u) + B(t u σ(u)))`. -/
theorem quad_correctionCoeff (u : Q.coords.extension) :
    quad (inertiaFixedField F) Q.correctionCoeff (Q.chartData.A u) = Q.correctionForm u u := by
  unfold correctionCoeff
  exact quad_bilinearCoefficients Q.chartData.A Q.chartData.bijective_A Q.correctionForm u

/-- **The retraction** `Q.U → Q.U₂`, a morphism of schemes from the representative of `U_a`
to the representative of `U_{2a}`, adapted to the lattice charts. -/
abbrev retraction : Q.U.X ⟶ Q.U₂.X :=
  Q.normalForm.retraction Q.e Q.e' Q.correctionCoeff

/-- The rational point of the Weil restriction `R_{E/K} U_{L/E}` attached to a unitary
parameter `p ∈ U_{L/E}(E)`. -/
abbrev parameterPoint (p : rationalParameters Q.coords.base Q.coords.extension) :
    rationalPoints Q.coords.weilGroup :=
  Q.coords.pointsEquiv.symm p

variable {Q}

set_option allowUnsafeReducibility true in
attribute [local reducible] ValuedUnitaryHeisenbergCoordinates.IsChart UnitaryChartData.IsChart

/-- The parameter point maps to the chart point specified by the unitary coordinates. -/
private theorem parameterPoint_eq_chartPoint (hQ : Q.IsChart)
    (p : rationalParameters Q.coords.base Q.coords.extension) :
    rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) =
      Q.normalForm.chartPoint Q.e Q.e' (Q.chartData.A p.first)
        (Q.chartData.B p.second + Q.chartData.H p.first p.first) := by
  with_reducible
    exact (congrArg (rationalPoints.map Q.chartData.ψ) (Q.coords.pointsEquiv_symm_eq p)).trans
      (hQ p)

/-- Assume `Q.IsChart`. Applying to the Weil-restriction point `Q.parameterPoint p` of
`p = (u, v)` first `ψ`, then the retraction `Q.U → Q.U₂` and then `incl : Q.U₂ → Q.U` gives
`incl` of the point of `Q.U₂` with vector coordinates `B(v - t u σ(u))`. -/
theorem parameterPoint_comp_retraction (hQ : Q.IsChart)
    (p : rationalParameters Q.coords.base Q.coords.extension) :
    (rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) ≫ Q.retraction) ≫
        Q.normalForm.inclusion.hom.hom =
      (rationalVectorCoordinates Q.e').symm (Multiplicative.ofAdd (Q.chartData.B (p.second -
        Q.coords.normalizedValuation_isRamified.traceOneMax * p.first *
          conjugation Q.coords.base Q.coords.extension p.first))) ≫
        Q.normalForm.inclusion.hom.hom := by
  let w := Q.chartData.B p.second + Q.chartData.H p.first p.first
  have hretract := Q.normalForm.chartPoint_comp_retraction_comp_inclusion'
    Q.correctionCoeff Q.he Q.he' (Q.chartData.A p.first) w
  have hvec : w + quad (inertiaFixedField F) Q.correctionCoeff (Q.chartData.A p.first) =
      Q.chartData.B (p.second - Q.coords.normalizedValuation_isRamified.traceOneMax * p.first *
        conjugation Q.coords.base Q.coords.extension p.first) := by
    dsimp only [w]
    rw [Q.quad_correctionCoeff, Q.correctionForm_apply, map_sub]
    abel
  exact (congrArg (fun z : rationalPoints Q.U =>
    (z ≫ Q.retraction) ≫ Q.normalForm.inclusion.hom.hom)
    (parameterPoint_eq_chartPoint hQ p)).trans
    (hretract.trans (congrArg (fun v => (rationalVectorCoordinates Q.e').symm
      (Multiplicative.ofAdd v) ≫ Q.normalForm.inclusion.hom.hom) hvec))

/-- Assume `Q.IsChart`. For a central parameter `p = (0, v)`, applying `ψ` to the
Weil-restriction point `Q.parameterPoint p` gives `incl` of the point of `Q.U₂` with vector
coordinates `B v`. -/
theorem parameterPoint_of_first_eq_zero (hQ : Q.IsChart)
    (p : rationalParameters Q.coords.base Q.coords.extension) (hp : p.first = 0) :
    rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) =
      (rationalVectorCoordinates Q.e').symm (Multiplicative.ofAdd (Q.chartData.B p.second)) ≫
        Q.normalForm.inclusion.hom.hom := by
  refine (parameterPoint_eq_chartPoint hQ p).trans ?_
  rw [HeisenbergNormalForm.chartPoint, hp, map_zero, map_zero, add_zero, ofAdd_zero,
    map_one, Q.normalForm.one_sec, mul_one]

/-- Applying to the Weil-restriction point `Q.parameterPoint p` first `ψ` and then `j_U` gives
the coordinate point of `p` in `G(K)`, the image of `Q.parameterPoint p` under the coordinate
inclusion. -/
theorem map_parameterPoint_comp_jU (p : rationalParameters Q.coords.base Q.coords.extension) :
    rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) ≫ Q.jU.hom.hom =
      rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) := by
  with_reducible
    exact (rationalPoints.map_apply Q.jU
      (rationalPoints.map Q.chartData.ψ (Q.parameterPoint p))).symm.trans
      ((rationalPoints.map_comp_apply Q.chartData.ψ Q.jU (Q.parameterPoint p)).symm.trans
        (congrArg (fun f => rationalPoints.map f (Q.parameterPoint p)) Q.comp_eq))

/-- Assume `Q.IsChart`. Let `p = (u, v)` and let `p₀ = (0, v - t u σ(u))` be a central
parameter. Applying to the Weil-restriction point `Q.parameterPoint p` first `ψ`, then the
retraction `Q.U → Q.U₂`, then `incl : Q.U₂ → Q.U` and then `j_U : Q.U → G` gives the
coordinate point of `p₀` in `G(K)`. -/
theorem retraction_comp_eq (hQ : Q.IsChart)
    (p p₀ : rationalParameters Q.coords.base Q.coords.extension) (h0 : p₀.first = 0)
    (hsec : p₀.second = p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation Q.coords.base Q.coords.extension p.first) :
    ((rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) ≫ Q.retraction) ≫
        Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom =
      rationalPoints.map Q.coords.inclusion (Q.parameterPoint p₀) := by
  have e2 : Q.chartData.B (p.second - Q.coords.normalizedValuation_isRamified.traceOneMax *
      p.first * conjugation Q.coords.base Q.coords.extension p.first) =
      Q.chartData.B p₀.second := by
    rw [hsec]
  calc ((rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) ≫ Q.retraction) ≫
        Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom
      = ((rationalVectorCoordinates Q.e').symm (Multiplicative.ofAdd (Q.chartData.B
          (p.second - Q.coords.normalizedValuation_isRamified.traceOneMax * p.first *
            conjugation Q.coords.base Q.coords.extension p.first))) ≫
          Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom :=
        congrArg (fun f => f ≫ Q.jU.hom.hom) (parameterPoint_comp_retraction hQ p)
    _ = ((rationalVectorCoordinates Q.e').symm (Multiplicative.ofAdd (Q.chartData.B p₀.second)) ≫
          Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom :=
        congrArg (fun v => ((rationalVectorCoordinates Q.e').symm (Multiplicative.ofAdd v) ≫
          Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom) e2
    _ = rationalPoints.map Q.chartData.ψ (Q.parameterPoint p₀) ≫ Q.jU.hom.hom :=
        congrArg (fun f => f ≫ Q.jU.hom.hom) (parameterPoint_of_first_eq_zero hQ p₀ h0).symm
    _ = rationalPoints.map Q.coords.inclusion (Q.parameterPoint p₀) :=
        map_parameterPoint_comp_jU p₀

/-- **Integrality of the retraction.** Assume `Q.coords.IsDoubleRootCentral`, `Q.IsChart` and
that `2a` is a relative root. Let `r ≥ 0` and let `p` be a parameter whose coordinate point
lies in the block `U_{a,y,r} U_{2a,y,r}`. Applying to the Weil-restriction point
`Q.parameterPoint p` first `ψ`, then the retraction `Q.U → Q.U₂`, then `incl : Q.U₂ → Q.U` and
then `j_U : Q.U → G` gives a point of `U_{2a,y,r}`. -/
theorem retraction_mem_filtration (hQc : Q.coords.IsDoubleRootCentral) (hQ : Q.IsChart)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) {r : ℝ}
    (hr : 0 ≤ r) (p : rationalParameters Q.coords.base Q.coords.extension)
    (hw : rationalPoints.map Q.coords.inclusion (Q.parameterPoint p) ∈
      B.apartment.filtrationBlock y (fun _ => r) a) :
    ((rationalPoints.map Q.chartData.ψ (Q.parameterPoint p) ≫ Q.retraction) ≫
        Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom ∈
      B.apartment.filtration y (2 • (a : characterLattice B.S)) r := by
  obtain ⟨p₀, hp₀first, hp₀second, hp₀⟩ :=
    Q.coords.exists_central_mem_filtration hQc h2 y hr p hw
  exact (retraction_comp_eq hQ p p₀ hp₀first hp₀second).symm ▸ hp₀

end ValuedUnitaryHeisenbergCoordinates

end Langlands.Geometry.Building
