import Langlands.AbelianScheme.ComplexPeriodNeighborhoodTransport
import Langlands.AbelianScheme.Tate.ComplexRegularFrameChange
import Langlands.AbelianScheme.Tate.AdelicBaseChange

/-! # Étale transport of the Tate periods across a period neighborhood -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology

/-- Equal geometric points have equal fibre functors. -/
def fiberFunctorCongr {S : Scheme.{0}} {Ω : Type} [Field Ω] {s₁ s₂ : Spec (.of Ω) ⟶ S}
    (h : s₁ = s₂) (h₁ : ∀ Y : Cover S, Finite (Fiber s₁ Y))
    (h₂ : ∀ Y : Cover S, Finite (Fiber s₂ Y)) :
    fiberFunctor s₁ h₁ ≅ fiberFunctor s₂ h₂ := by
  subst h
  exact Iso.refl _

/-- Transport along equal geometric points is the identification of the two
test schemes. -/
theorem levelTransport_fiberFunctorCongr (htor : TorsionFiniteEtaleStatement.{0})
    {S : Scheme.{0}} (A : AbelianScheme S) (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    {Ω : Type} [Field Ω] {s₁ s₂ : Spec (.of Ω) ⟶ S} (h : s₁ = s₂)
    (h₁ : ∀ Y : Cover S, Finite (Fiber s₁ Y)) (h₂ : ∀ Y : Cover S, Finite (Fiber s₂ Y))
    (w : 𝟙 _ ≫ s₂ = s₁) (x : GroupScheme.Tate.Level A.toGrp (Over.mk s₁) n) :
    Tate.levelTransport htor A n hn hu (fiberFunctorCongr h h₁ h₂) x =
      GroupScheme.Tate.levelTestIso A.toGrp (Over.isoMk (Iso.refl (Spec (.of Ω))) w) n x := by
  subst h
  change Tate.levelTransport htor A n hn hu (Iso.refl _) x = _
  rw [Tate.levelTransport_refl]
  apply GroupScheme.Tate.toSection_injective A.toGrp (Over.mk s₁) n
  change (Additive.toMul x).val =
    (Over.isoMk (Iso.refl (Spec (.of Ω))) w).inv ≫ (Additive.toMul x).val
  have hinv : (Over.isoMk (Iso.refl (Spec (.of Ω))) w).inv = 𝟙 (Over.mk s₁) := by
    apply Over.OverMorphism.ext
    rfl
  rw [hinv, Category.id_comp]

namespace ComplexPeriodNeighborhood

variable {S : Over ComplexBase} {A : AbelianScheme S.left}
  {system : ComplexExponentialSystem} {p : RationalPoint ℂ S}
  (N : ComplexPeriodNeighborhood A system p)
  (htor : TorsionFiniteEtaleStatement.{0})
  (hu : ∀ n : GroupScheme.Tate.Index (fun _ : ℕ => True), IsUnit (n.val : Γ(S.left, ⊤)))
  {d : ℕ} [IsAffine S.left] (hS : SmoothOfRelativeDimension d S.hom)

private local instance (X : Over ComplexBase) : TopologicalSpace (RationalPoint ℂ X) :=
  rationalSchemeTopology ℂ X

/-- The analytic path in a period neighborhood, as an isomorphism of the
fibre functors at the identity-test presentations `𝟙 ≫ q` of its endpoints. -/
def identityPath {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z)) :
    fiberFunctor (𝟙 _ ≫ q.val.left) hq' ≅ fiberFunctor (𝟙 _ ≫ r.val.left) hr' :=
  fiberFunctorCongr (Category.id_comp _) hq' hq ≪≫
    complexPeriodNeighborhoodPath A N hS γ hq hr ≪≫
    fiberFunctorCongr (Category.id_comp _).symm hr hr'

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Étale transport along an analytic path in a period neighborhood carries
the division points of each period basis vector, pulled back to the
identity-test presentation, to the corresponding division points. -/
theorem levelTransport_periodBasis {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (n : ℕ) (hn : 0 < n) (i : Fin N.rank) :
    Tate.levelTransport htor A n hn (hu ⟨n, hn, trivial⟩) (N.identityPath hS γ hq hr hq' hr')
        (GroupScheme.Tate.levelBaseChange q.val.left A.toGrp (Over.mk (𝟙 _)) n
          ((system.obj (complexAbelianFiber A q.val)).periodTorsionMap n hn
            (N.periodBasis q i))) =
      GroupScheme.Tate.levelBaseChange r.val.left A.toGrp (Over.mk (𝟙 _)) n
        ((system.obj (complexAbelianFiber A r.val)).periodTorsionMap n hn
          (N.periodBasis r i)) := by
  unfold identityPath
  rw [Tate.levelTransport_trans, Tate.levelTransport_trans,
    levelTransport_fiberFunctorCongr htor A n hn (hu ⟨n, hn, trivial⟩) (Category.id_comp _)
      hq' hq rfl]
  change Tate.levelTransport htor A n hn (hu ⟨n, hn, trivial⟩)
      (fiberFunctorCongr (Category.id_comp _).symm hr hr')
      (Tate.levelTransport htor A n hn (hu ⟨n, hn, trivial⟩)
        (complexPeriodNeighborhoodPath A N hS γ hq hr)
        (complexFamilyPeriodLevel A N q n hn i)) = _
  rw [levelTransport_complexFamilyPeriodLevel A N htor n hn (hu ⟨n, hn, trivial⟩) hS γ hq hr i,
    levelTransport_fiberFunctorCongr htor A n hn (hu ⟨n, hn, trivial⟩)
      (Category.id_comp _).symm hr hr' (by simp)]
  apply GroupScheme.Tate.toSection_injective
  change (Over.isoMk (Iso.refl _) _).inv ≫ ((Over.isoMk (Iso.refl _) _).inv ≫ _) = _
  rw [← Category.assoc]
  convert Category.id_comp _
  all_goals rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Étale transport of the full integral Tate module carries the diagonal
period of each basis vector to the diagonal period of the corresponding
basis vector. -/
theorem integralTransport_periodBasis {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z)) (i : Fin N.rank) :
    Tate.integralTransport htor A (fun _ => True) hu (N.identityPath hS γ hq hr hq' hr')
        (GroupScheme.Tate.integralBaseChange q.val.left A.toGrp (Over.mk (𝟙 _)) (fun _ => True)
          ((system.obj (complexAbelianFiber A q.val)).periodTateMap (N.periodBasis q i))) =
      GroupScheme.Tate.integralBaseChange r.val.left A.toGrp (Over.mk (𝟙 _)) (fun _ => True)
        ((system.obj (complexAbelianFiber A r.val)).periodTateMap (N.periodBasis r i)) := by
  apply Subtype.ext
  funext k
  exact N.levelTransport_periodBasis htor hu hS γ hq hr hq' hr' k.val k.property.1 i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The integral Tate transport between the identity-test Tate modules of two
fibres. -/
def integralTateTransport {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z)) :
    GroupScheme.Tate.Full (complexAbelianFiber A q.val).toGrp complexTest ≃+
      GroupScheme.Tate.Full (complexAbelianFiber A r.val).toGrp complexTest :=
  (GroupScheme.Tate.integralBaseChange q.val.left A.toGrp (Over.mk (𝟙 _)) (fun _ => True)).trans
    ((Tate.integralTransport htor A (fun _ => True) hu (N.identityPath hS γ hq hr hq' hr')).trans
      (GroupScheme.Tate.integralBaseChange r.val.left A.toGrp (Over.mk (𝟙 _))
        (fun _ => True)).symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The integral Tate transport carries the diagonal period of every period to
the diagonal period of its transported period. -/
theorem integralTateTransport_periodTateMap {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (v : (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.integralTateTransport htor hu hS γ hq hr hq' hr'
        ((system.obj (complexAbelianFiber A q.val)).periodTateMap v) =
      (system.obj (complexAbelianFiber A r.val)).periodTateMap (N.periodTransport q r v) := by
  have hv : v ∈ Submodule.span ℤ (Set.range (N.periodBasis q)) := by
    rw [(N.periodBasis q).span_eq]
    trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [periodTransport_basis]
    change (GroupScheme.Tate.integralBaseChange r.val.left A.toGrp (Over.mk (𝟙 _))
      (fun _ => True)).symm (Tate.integralTransport htor A (fun _ => True) hu
        (N.identityPath hS γ hq hr hq' hr')
        (GroupScheme.Tate.integralBaseChange q.val.left A.toGrp (Over.mk (𝟙 _))
          (fun _ => True)
          ((system.obj (complexAbelianFiber A q.val)).periodTateMap (N.periodBasis q i)))) = _
    rw [N.integralTransport_periodBasis htor hu hS γ hq hr hq' hr' i, AddEquiv.symm_apply_apply]
  | zero =>
    rw [LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.map_zero, AddEquiv.map_zero]
  | add x y _ _ hx hy =>
    rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, AddEquiv.map_add, hx, hy]
  | smul c x _ hx =>
    rw [LinearEquiv.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← hx]
    exact (N.integralTateTransport htor hu hS γ hq hr hq' hr').toAddMonoidHom.map_zsmul c _

/-- The rational Tate transport between the identity-test Tate modules of two
fibres. -/
def rationalTateTransport {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z)) :
    Tate.RationalFull (complexAbelianFiber A q.val) complexTest ≃ₗ[ℚ]
      Tate.RationalFull (complexAbelianFiber A r.val) complexTest :=
  (N.integralTateTransport htor hu hS γ hq hr hq' hr').toIntLinearEquiv.baseChange ℤ ℚ _ _

theorem rationalTateTransport_tmul {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z)) (c : ℚ)
    (x : GroupScheme.Tate.Full (complexAbelianFiber A q.val).toGrp complexTest) :
    N.rationalTateTransport htor hu hS γ hq hr hq' hr' (c ⊗ₜ[ℤ] x) =
      c ⊗ₜ[ℤ] N.integralTateTransport htor hu hS γ hq hr hq' hr' x :=
  rfl

variable (h : Global.RationalProfiniteIntegerAdeleComparison)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The rational Tate transport is the base change of the Tate modules of the
family followed by étale transport and inverse base change. -/
theorem rationalTateTransport_eq {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (x : Tate.RationalFull (complexAbelianFiber A q.val) complexTest) :
    N.rationalTateTransport htor hu hS γ hq hr hq' hr' x =
      (GroupScheme.Tate.rationalBaseChange r.val.left A.toGrp (Over.mk (𝟙 _))
          (fun _ => True)).symm
        (Tate.rationalTransport htor A (fun _ => True) hu (N.identityPath hS γ hq hr hq' hr')
          (GroupScheme.Tate.rationalBaseChange q.val.left A.toGrp (Over.mk (𝟙 _))
            (fun _ => True) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y => rfl
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The rational Tate transport is linear for the finite adeles. -/
theorem rationalTateTransport_finiteAdeleAction {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (a : Global.FiniteAdeles ℚ) (x : Tate.RationalFull (complexAbelianFiber A q.val) complexTest) :
    N.rationalTateTransport htor hu hS γ hq hr hq' hr'
        (Tate.finiteAdeleAction (complexAbelianFiber A q.val) complexTest (fun _ => True) h a x) =
      Tate.finiteAdeleAction (complexAbelianFiber A r.val) complexTest (fun _ => True) h a
        (N.rationalTateTransport htor hu hS γ hq hr hq' hr' x) := by
  have h1 (y : Tate.RationalFull (complexAbelianFiber A q.val) complexTest) :
      GroupScheme.Tate.rationalBaseChange q.val.left A.toGrp (Over.mk (𝟙 _)) (fun _ => True)
          (Tate.finiteAdeleAction (complexAbelianFiber A q.val) complexTest (fun _ => True) h a y) =
        Tate.finiteAdeleAction A (Over.mk (𝟙 _ ≫ q.val.left)) (fun _ => True) h a
          (GroupScheme.Tate.rationalBaseChange q.val.left A.toGrp (Over.mk (𝟙 _))
            (fun _ => True) y) :=
    Tate.rationalBaseChange_finiteAdeleAction q.val.left (Over.mk (𝟙 _)) (fun _ => True) A h a y
  have h2 (y : Tate.RationalFull (complexAbelianFiber A r.val) complexTest) :
      GroupScheme.Tate.rationalBaseChange r.val.left A.toGrp (Over.mk (𝟙 _)) (fun _ => True)
          (Tate.finiteAdeleAction (complexAbelianFiber A r.val) complexTest (fun _ => True) h a y) =
        Tate.finiteAdeleAction A (Over.mk (𝟙 _ ≫ r.val.left)) (fun _ => True) h a
          (GroupScheme.Tate.rationalBaseChange r.val.left A.toGrp (Over.mk (𝟙 _))
            (fun _ => True) y) :=
    Tate.rationalBaseChange_finiteAdeleAction r.val.left (Over.mk (𝟙 _)) (fun _ => True) A h a y
  rw [rationalTateTransport_eq, rationalTateTransport_eq]
  apply (GroupScheme.Tate.rationalBaseChange r.val.left A.toGrp (Over.mk (𝟙 _))
    (fun _ => True)).injective
  rw [h2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h1]
  exact Tate.rationalTransport_finiteAdeleAction htor A (fun _ => True) hu h _ a _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The rational Tate transport is compatible with the finite-adelic period
comparisons and the rational period transport. -/
theorem rationalTateTransport_adelicRationalPeriodEquiv {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (w : Global.FiniteAdeles ℚ ⊗[ℚ]
      (ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice)) :
    N.rationalTateTransport htor hu hS γ hq hr hq' hr'
        ((system.obj (complexAbelianFiber A q.val)).adelicRationalPeriodEquiv h w) =
      (system.obj (complexAbelianFiber A r.val)).adelicRationalPeriodEquiv h
        (LinearEquiv.baseChange ℚ (Global.FiniteAdeles ℚ) _ _ (N.rationalPeriodTransport q r) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a y =>
    induction y using TensorProduct.inductionOn with
    | tmul c v =>
      rw [LinearEquiv.baseChange_tmul, rationalPeriodTransport_tmul]
      change N.rationalTateTransport htor hu hS γ hq hr hq' hr'
          (Tate.finiteAdeleAction (complexAbelianFiber A q.val) complexTest (fun _ => True) h
            (c • a) ((1 : ℚ) ⊗ₜ[ℤ] (system.obj (complexAbelianFiber A q.val)).periodTateMap v)) =
        Tate.finiteAdeleAction (complexAbelianFiber A r.val) complexTest (fun _ => True) h
          (c • a) ((1 : ℚ) ⊗ₜ[ℤ] (system.obj (complexAbelianFiber A r.val)).periodTateMap
            (N.periodTransport q r v))
      rw [rationalTateTransport_finiteAdeleAction, rationalTateTransport_tmul,
        integralTateTransport_periodTateMap]
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy', map_add, map_add]
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', map_add, map_add]

variable {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] End0 A)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The rational Tate transport carries the finite-adelic frame of a regular
frame to the finite-adelic frame of the transported regular frame. -/
theorem rationalTateTransport_adelicRegularPeriodFrame {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (f : system.RegularPeriodFrame (N.fiberAction i q)) (x : Global.FiniteAdeles ℚ ⊗[ℚ] D) :
    N.rationalTateTransport htor hu hS γ hq hr hq' hr'
        (system.adelicRegularPeriodFrame (N.fiberAction i q) h f x) =
      system.adelicRegularPeriodFrame (N.fiberAction i r) h (N.transportedFrame i q r f) x := by
  let := system.periodModule (N.fiberAction i q)
  let := system.periodModule_isScalarTower (N.fiberAction i q)
  let := system.periodModule (N.fiberAction i r)
  let := system.periodModule_isScalarTower (N.fiberAction i r)
  rw [ComplexExponentialSystem.adelicRegularPeriodFrame_apply,
    ComplexExponentialSystem.adelicRegularPeriodFrame_apply,
    rationalTateTransport_adelicRationalPeriodEquiv]
  refine congrArg ((system.obj (complexAbelianFiber A r.val)).adelicRationalPeriodEquiv h) ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a d =>
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Tate frames related by the rational Tate transport have the same frame
unit for a regular frame and its transport. -/
theorem periodFrameUnit_rationalTateTransport {q r : N.neighborhood} (γ : Path q r)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ r.val.left) Z))
    (f : system.RegularPeriodFrame (N.fiberAction i q))
    (ηq : letI := Shimura.PEL.scalarExtensionAlgebraModule D D (Global.FiniteAdeles ℚ)
      Tate.AdelicFrame (complexAbelianFiber A q.val) h (N.fiberAction i q)
        (Global.FiniteAdeles ℚ ⊗[ℚ] D) (𝟙 ComplexBase))
    (ηr : letI := Shimura.PEL.scalarExtensionAlgebraModule D D (Global.FiniteAdeles ℚ)
      Tate.AdelicFrame (complexAbelianFiber A r.val) h (N.fiberAction i r)
        (Global.FiniteAdeles ℚ ⊗[ℚ] D) (𝟙 ComplexBase))
    (hη : ∀ z, ηr z = N.rationalTateTransport htor hu hS γ hq hr hq' hr' (ηq z)) :
    system.periodFrameUnit (N.fiberAction i r) h (N.transportedFrame i q r f) ηr =
      system.periodFrameUnit (N.fiberAction i q) h f ηq := by
  apply system.periodFrameUnit_eq_of_apply_one
  rw [hη, system.periodFrameUnit_spec (N.fiberAction i q) h f ηq 1, one_mul,
    rationalTateTransport_adelicRegularPeriodFrame]

end ComplexPeriodNeighborhood

end Langlands.AbelianScheme
