import Langlands.AbelianScheme.Tate.ComplexRegularFrameChange
import Langlands.AbelianScheme.Tate.ComplexWeilFaithfulness
import Langlands.AbelianScheme.ComplexRationalLift

/-! # Rational isogenies from regular period frames -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponentialSystem

open Global Langlands.Shimura.PEL Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.SchemeModule Langlands.GroupScheme

local notation "Af" => FiniteAdeles ℚ
local notation "P" => (fun _ : ℕ => True)

section Frames

variable (u : ComplexExponentialSystem) {X Y : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D]
  (iX : D →ₐ[ℚ] Rationalization.End X) (iY : D →ₐ[ℚ] Rationalization.End Y)
  (fX : u.RegularPeriodFrame iX) (fY : u.RegularPeriodFrame iY)

set_option quotPrecheck false in
local notation "VX" => (Fin (u.obj X).dimension → ℂ)
set_option quotPrecheck false in
local notation "VY" => (Fin (u.obj Y).dimension → ℂ)
set_option quotPrecheck false in
local notation "QX" => (ℚ ⊗[ℤ] (u.obj X).periodLattice)

/-- The inverse real realization turns complex scalars into right
multiplication by the realized complex structure. -/
theorem realRegularPeriodEquiv_symm_smul (z : ℂ) (v : VX) :
    (u.realRegularPeriodEquiv iX fX).symm (z • v) =
      (u.realRegularPeriodEquiv iX fX).symm v * u.realRegularPeriodHom iX fX z := by
  apply (u.realRegularPeriodEquiv iX fX).injective
  rw [LinearEquiv.apply_symm_apply, realRegularPeriodHom_apply, LinearEquiv.apply_symm_apply]

theorem realRegularPeriodEquiv_one_tmul (a : D) :
    u.realRegularPeriodEquiv iX fX ((1 : ℝ) ⊗ₜ[ℚ] a) = u.rationalPeriodInclusion X (fX a) := by
  rw [realRegularPeriodEquiv_tmul, one_smul]

/-- Two regular frames realizing the same complex structure on the real
regular module give a complex-linear map between the actual Lie
coordinates: realize through the second frame what the first frame
realizes. -/
def frameLieMap (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    VX →ₗ[ℂ] VY where
  toFun v := u.realRegularPeriodEquiv iY fY ((u.realRegularPeriodEquiv iX fX).symm v)
  map_add' v w := by rw [map_add, map_add]
  map_smul' z v := by
    rw [realRegularPeriodEquiv_symm_smul, ← hH, realRegularPeriodHom_apply]
    rfl

theorem frameLieMap_apply (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX)
    (v : VX) :
    u.frameLieMap iX iY fX fY hH v =
      u.realRegularPeriodEquiv iY fY ((u.realRegularPeriodEquiv iX fX).symm v) := rfl

/-- On rational periods the Lie map is the rational frame change. -/
theorem frameLieMap_period (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX)
    (a : QX) :
    u.frameLieMap iX iY fX fY hH (u.rationalPeriodInclusion X a) =
      u.rationalPeriodInclusion Y (fY (fX.symm a)) := by
  have h1 : (u.realRegularPeriodEquiv iX fX).symm (u.rationalPeriodInclusion X a) =
      (1 : ℝ) ⊗ₜ[ℚ] fX.symm a := by
    rw [LinearEquiv.symm_apply_eq, realRegularPeriodEquiv_one_tmul, LinearEquiv.apply_symm_apply]
  rw [frameLieMap_apply, h1, realRegularPeriodEquiv_one_tmul]

theorem frameLieMap_mem_range
    (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX)
    (x : VX) (hx : x ∈ (u.obj X).periodLattice) :
    u.frameLieMap iX iY fX fY hH x ∈ LinearMap.range (u.rationalPeriodInclusion Y) := by
  have hx' : u.rationalPeriodInclusion X
      ((1 : ℚ) ⊗ₜ[ℤ] (⟨x, hx⟩ : (u.obj X).periodLattice)) = x := by
    rw [rationalPeriodInclusion_tmul, one_smul]
  rw [← hx', frameLieMap_period]
  exact LinearMap.mem_range_self _ _

theorem frameLieMap_symm (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX)
    (v : VX) :
    u.frameLieMap iY iX fY fX hH.symm (u.frameLieMap iX iY fX fY hH v) = v := by
  rw [frameLieMap_apply, frameLieMap_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

/-- The Lie map intertwines the differentials of the two rational actions. -/
theorem frameLieMap_left (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX)
    (d : D) (v : VX) :
    u.frameLieMap iX iY fX fY hH (u.rationalCoordinateDifferential (iX d).asHom v) =
      u.rationalCoordinateDifferential (iY d).asHom (u.frameLieMap iX iY fX fY hH v) := by
  obtain ⟨x, rfl⟩ := (u.realRegularPeriodEquiv iX fX).surjective v
  rw [← realRegularPeriodEquiv_left, frameLieMap_apply, frameLieMap_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, realRegularPeriodEquiv_left]

variable (hR : ComplexTorusFullFaithfulnessStatement)

/-- The rational homomorphism whose differential is the Lie map of two
regular frames with the same complex structure. -/
def frameHom (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    Hom0 X Y :=
  (u.existsUnique_rationalHom_of_periods hR (u.frameLieMap iX iY fX fY hH)
    (u.frameLieMap_mem_range iX iY fX fY hH)).choose

theorem rationalCoordinateDifferential_frameHom
    (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    u.rationalCoordinateDifferential (u.frameHom iX iY fX fY hR hH) =
      u.frameLieMap iX iY fX fY hH :=
  (u.existsUnique_rationalHom_of_periods hR (u.frameLieMap iX iY fX fY hH)
    (u.frameLieMap_mem_range iX iY fX fY hH)).choose_spec.1

/-- On rational periods the rational homomorphism is the frame change. -/
theorem rationalPeriodMap_frameHom
    (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) (a : QX) :
    u.rationalPeriodMap (u.frameHom iX iY fX fY hR hH) a = fY (fX.symm a) := by
  apply u.rationalPeriodInclusion_injective Y
  rw [← rationalCoordinateDifferential_period, rationalCoordinateDifferential_frameHom,
    frameLieMap_period]

theorem frameHom_comp (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    comp0 X Y X (u.frameHom iX iY fX fY hR hH) (u.frameHom iY iX fY fX hR hH.symm) = id0 X := by
  apply u.rationalCoordinateDifferential_injective hR
  rw [rationalCoordinateDifferential_comp, rationalCoordinateDifferential_frameHom,
    rationalCoordinateDifferential_frameHom, rationalCoordinateDifferential_id]
  exact LinearMap.ext (u.frameLieMap_symm iX iY fX fY hH)

/-- Two regular frames with the same complex structure give a rational
isomorphism of the abelian schemes. -/
def frameIso (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    Rationalization.of X ≅ Rationalization.of Y where
  hom := u.frameHom iX iY fX fY hR hH
  inv := u.frameHom iY iX fY fX hR hH.symm
  hom_inv_id := u.frameHom_comp iX iY fX fY hR hH
  inv_hom_id := u.frameHom_comp iY iX fY fX hR hH.symm

theorem frameIso_hom (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    (u.frameIso iX iY fX fY hR hH).hom = u.frameHom iX iY fX fY hR hH := rfl

set_option maxRecDepth 4000 in
/-- The rational isomorphism of two regular frames is equivariant. -/
theorem frameIso_intertwines
    (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) (d : D) :
    Rationalization.comp X X Y (iX d).asHom (u.frameIso iX iY fX fY hR hH).hom =
      Rationalization.comp X Y Y (u.frameIso iX iY fX fY hR hH).hom (iY d).asHom := by
  apply u.rationalCoordinateDifferential_injective hR
  rw [frameIso_hom, ← comp0_eq_comp, ← comp0_eq_comp, rationalCoordinateDifferential_comp,
    rationalCoordinateDifferential_comp, rationalCoordinateDifferential_frameHom]
  exact LinearMap.ext (u.frameLieMap_left iX iY fX fY hH d)

set_option maxRecDepth 4000 in
/-- The second frame is the transport of the first one along the rational
isomorphism of the two frames. -/
theorem regularFrameMap_frameIso
    (hH : u.realRegularPeriodHom iY fY = u.realRegularPeriodHom iX fX) :
    u.regularFrameMap iX iY (u.frameIso iX iY fX fY hR hH)
      (u.frameIso_intertwines iX iY fX fY hR hH) fX = fY := by
  let := u.periodModule iX
  let := u.periodModule iY
  apply LinearEquiv.ext
  intro a
  rw [regularFrameMap_apply, frameIso_hom, rationalPeriodMap_frameHom,
    LinearEquiv.symm_apply_apply]

end Frames

section Weil

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (u : ComplexExponentialSystem) {X Y : AbelianScheme ComplexBase}
  (hX : HasDualScheme X) (geometryX : DualSchemeGeometry X hX)
  (MX : LineBundle ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (evaluationX : tensorObj (poincareFamily X hX).obj.carrier MX.obj ≅
    structureSheaf ((relativeSpace X.X.hom).obj (dualScheme X hX)))
  (hY : HasDualScheme Y) (geometryY : DualSchemeGeometry Y hY)
  (MY : LineBundle ((relativeSpace Y.X.hom).obj (dualScheme Y hY)))
  (evaluationY : tensorObj (poincareFamily Y hY).obj.carrier MY.obj ≅
    structureSheaf ((relativeSpace Y.X.hom).obj (dualScheme Y hY)))
  (additivity : DualSchemeMapAdditivity preservation stability X Y hX hY)

local notation "DX" => dualAbelianSchemeFromEvaluation X hX geometryX preservation MX
  evaluationX stability composition unitCoherence associativity comparison symmetry
local notation "DY" => dualAbelianSchemeFromEvaluation Y hY geometryY preservation MY
  evaluationY stability composition unitCoherence associativity comparison symmetry
local notation "alongX" => rationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hX geometryX MX evaluationX
  compatibility complexTest
local notation "alongY" => rationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hY geometryY MY evaluationY
  compatibility complexTest
local notation "multiple" => IsRationalDualPullbackMultiple preservation composition
  unitCoherence associativity comparison symmetry stability hX hY geometryX geometryY
  MX evaluationX MY evaluationY additivity
local notation "finiteValueX" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability X (u.obj X) hX geometryX MX
  evaluationX
local notation "finiteValueY" => complexPolarizationWeilValue preservation composition
  unitCoherence associativity comparison symmetry stability Y (u.obj Y) hY geometryY MY
  evaluationY

include square universality compatibility u in
/-- Over the complex point, if a rational homomorphism `f` pulls the rational
Weil pairing of `lamY` back to `q` times that of `lamX`, then
`f^∨ lamY f = q lamX` in rational homomorphisms. -/
theorem isRationalDualPullbackMultiple_of_similitude (q : ℚ) (f : Hom0 X Y)
    (lamX : Hom0 X DX) (lamY : Hom0 Y DY)
    (hf : ∀ x y : Tate.Rational X complexTest P,
      alongY lamY P (Tate.rationalHomMap complexTest P f x)
          (Tate.rationalHomMap complexTest P f y) =
        q • alongX lamX P x y) :
    multiple q f lamX lamY := by
  apply rationalWeilAlongHom0Complex_injective preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility (u.obj X)
    hX geometryX MX evaluationX
  beta_reduce
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [← rationalWeilAlongHom0BilinearMap_pullback preservation composition unitCoherence
    associativity comparison symmetry stability hX hY geometryX geometryY MX evaluationX MY
    evaluationY additivity compatibility rationalWeilFunctoriality complexTest P f lamY x y,
    hf, rationalWeilAlongHom0BilinearMap_smul]

include square universality compatibility in
/-- If the rational period map of `f : X → Y` pulls the rational Riemann form
`ΩY` back to `q` times `ΩX`, that is `ΩY(f v, f w) = q ΩX(v, w)`, and both
Riemann forms describe the finite Weil pairings of `lamX` and `lamY` through
the same exponential sign (`hBX`, `hBY`), then `f^∨ lamY f = q lamX` in
rational homomorphisms. -/
theorem isRationalDualPullbackMultiple_of_riemannForms
    (h : RationalProfiniteIntegerAdeleComparison) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (lamX : X ⟶ DX) (ΩX : ComplexRiemannForm (u.obj X).periodLattice)
    (hBX : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValueX lamX n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ ΩX.integralForm x y)
    (lamY : Y ⟶ DY) (ΩY : ComplexRiemannForm (u.obj Y).periodLattice)
    (hBY : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj Y).periodLattice),
      finiteValueY lamY n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ ΩY.integralForm x y)
    (q : ℚ) (f : Hom0 X Y)
    (hΩ : ∀ v w : ℚ ⊗[ℤ] (u.obj X).periodLattice,
      (u.obj Y).rationalRiemannForm ΩY (u.rationalPeriodMap f v) (u.rationalPeriodMap f w) =
        q * (u.obj X).rationalRiemannForm ΩX v w) :
    multiple q f (Rationalization.ofHom lamX) (Rationalization.ofHom lamY) := by
  apply isRationalDualPullbackMultiple_of_similitude preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility u hX
    geometryX MX evaluationX hY geometryY MY evaluationY additivity
  intro x y
  let := Tate.finiteAdeleModule X complexTest P h
  let := Tate.finiteAdeleModule Y complexTest P h
  let := TateTwist.Divisibility.finiteAdeleModule Γ(complexTest.left, ⊤) P h
  have := TateTwist.Divisibility.finiteAdeleModule_scalarTower Γ(complexTest.left, ⊤) P h
  obtain ⟨v, rfl⟩ := ((u.obj X).adelicRationalPeriodEquiv h).surjective x
  obtain ⟨w, rfl⟩ := ((u.obj X).adelicRationalPeriodEquiv h).surjective y
  rw [adelicRationalPeriodEquiv_naturality, adelicRationalPeriodEquiv_naturality,
    rationalWeilAlongHom0BilinearMap_ofHom, rationalWeilAlongHom0BilinearMap_ofHom,
    ← adelicWeilAlongHomBilinearMap_apply preservation composition unitCoherence
      associativity comparison symmetry stability hY geometryY MY evaluationY compatibility
      complexTest lamY P h,
    ← adelicWeilAlongHomBilinearMap_apply preservation composition unitCoherence
      associativity comparison symmetry stability hX geometryX MX evaluationX compatibility
      complexTest lamX P h,
    adelicWeil_adelicRationalPeriodEquiv preservation composition unitCoherence associativity
      comparison symmetry stability compatibility (u.obj Y) hY geometryY MY evaluationY h ε hε
      lamY ΩY.integralForm hBY,
    adelicWeil_adelicRationalPeriodEquiv preservation composition unitCoherence associativity
      comparison symmetry stability compatibility (u.obj X) hX geometryX MX evaluationX h ε hε
      lamX ΩX.integralForm hBX]
  have hform : ((ΩY.integralForm.baseChange ℚ).baseChange Af
      ((u.rationalPeriodMap f).baseChange Af v) ((u.rationalPeriodMap f).baseChange Af w)) =
      algebraMap ℚ Af q * (ΩX.integralForm.baseChange ℚ).baseChange Af v w := by
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv', mul_add]
    | tmul a v =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp only [map_add, hw, hw', mul_add]
      | tmul b w =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul]
        have := hΩ v w
        simp only [ComplexExponential.rationalRiemannForm] at this
        rw [this, mul_smul, Algebra.smul_def q]
  rw [hform, ← smul_eq_mul, map_smul, algebraMap_smul]

include square universality compatibility in
/-- Let `ΩX` and `ΩY` describe the finite Weil pairings of `lamX` and `lamY`
through the same exponential sign (`hBX`, `hBY`). If an equivariant rational
isomorphism `e` carries the regular frame `fX` to `fY` and the normalized
period forms satisfy `N_Y(a, a') = q N_X(a, a')`, then
`e^∨ lamY e = q lamX` in rational homomorphisms. -/
theorem isRationalDualPullbackMultiple_of_normalizedForms
    (h : RationalProfiniteIntegerAdeleComparison) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (lamX : X ⟶ DX) (ΩX : ComplexRiemannForm (u.obj X).periodLattice)
    (hBX : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj X).periodLattice),
      finiteValueX lamX n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ ΩX.integralForm x y)
    (lamY : Y ⟶ DY) (ΩY : ComplexRiemannForm (u.obj Y).periodLattice)
    (hBY : ∀ (n : ℕ) (hn : 0 < n) (x y : (u.obj Y).periodLattice),
      finiteValueY lamY n hn x y =
        TateTwist.Divisibility.complexExponentialRoot ε n ^ ΩY.integralForm x y)
    {D : Type} [Ring D] [Algebra ℚ D]
    (iX : D →ₐ[ℚ] Rationalization.End X) (iY : D →ₐ[ℚ] Rationalization.End Y)
    (fX : u.RegularPeriodFrame iX) (fY : u.RegularPeriodFrame iY)
    (e : Rationalization.of X ≅ Rationalization.of Y)
    (he : ∀ d, Rationalization.comp X X Y (iX d).asHom e.hom =
      Rationalization.comp X Y Y e.hom (iY d).asHom)
    (hf : u.regularFrameMap iX iY e he fX = fY) (q : ℚ)
    (hq : ∀ a a' : D, u.normalizedRegularForm iY fY ΩY a a' =
      q * u.normalizedRegularForm iX fX ΩX a a') :
    multiple q e.hom (Rationalization.ofHom lamX) (Rationalization.ofHom lamY) := by
  let := u.periodModule iX
  let := u.periodModule iY
  apply isRationalDualPullbackMultiple_of_riemannForms preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility u hX
    geometryX MX evaluationX hY geometryY MY evaluationY additivity h ε hε lamX ΩX hBX lamY
    ΩY hBY q e.hom
  intro v w
  obtain ⟨a, rfl⟩ := fX.surjective v
  obtain ⟨a', rfl⟩ := fX.surjective w
  have hfa (b : D) : u.rationalPeriodMap e.hom (fX b) = fY b := by
    rw [← hf, regularFrameMap_apply]
  have := hq a a'
  simp only [normalizedRegularForm, LinearMap.neg_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply] at this
  rw [hfa, hfa]
  linarith

end Weil

end Langlands.AbelianScheme.ComplexExponentialSystem
