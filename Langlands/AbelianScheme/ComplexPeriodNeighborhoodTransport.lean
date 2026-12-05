import Langlands.AbelianScheme.ComplexPeriodPath
import Langlands.AbelianScheme.ComplexRegularModule
import Langlands.AbelianScheme.RationalBaseChange
import Langlands.AbelianScheme.RationalAlgebraAction

/-! # Transport of periods across a period neighborhood -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.AbelianScheme.ComplexPeriodNeighborhood

section Generic

variable {ι R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

/-- The change of coordinates between two bases indexed by the same type
intertwines two linear maps with the same matrices. -/
theorem basisChange_comm (b : Module.Basis ι R M) (b' : Module.Basis ι R M')
    (g : M →ₗ[R] M) (g' : M' →ₗ[R] M')
    (hg : ∀ i j, b.repr (g (b j)) i = b'.repr (g' (b' j)) i) (v : M) :
    (b.repr.trans b'.repr.symm) (g v) = g' ((b.repr.trans b'.repr.symm) v) := by
  have key : (b.repr.trans b'.repr.symm).toLinearMap ∘ₗ g =
      g' ∘ₗ (b.repr.trans b'.repr.symm).toLinearMap := by
    apply b.ext
    intro j
    apply b'.repr.injective
    ext i
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, Module.Basis.repr_self]
    rw [hg i j]
    simp
  exact LinearMap.congr_fun key v

/-- Scalar extension preserves an intertwining relation. -/
theorem baseChange_comm (S : Type*) [CommRing S] [Algebra R S] (e : M ≃ₗ[R] M')
    (g : M →ₗ[R] M) (g' : M' →ₗ[R] M') (he : ∀ v, e (g v) = g' (e v)) (c : S)
    (x : S ⊗[R] M) :
    LinearEquiv.baseChange R S M M' e ((c • g.baseChange S) x) =
      (c • g'.baseChange S) (LinearEquiv.baseChange R S M M' e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul d v =>
    simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul,
      LinearEquiv.baseChange_tmul, he]
  | add x y hx hy => simp only [map_add, hx, hy]

end Generic

open Langlands.AlgebraicGeometry.PointTopology

variable {S : Over ComplexBase} {A : AbelianScheme S.left}
  {system : ComplexExponentialSystem} {p : RationalPoint ℂ S}
  (N : ComplexPeriodNeighborhood A system p)

/-- The integral period transport between two fibers of a period
neighborhood: the change of coordinates between the two period bases. -/
def periodTransport (q r : N.neighborhood) :
    (system.obj (complexAbelianFiber A q.val)).periodLattice ≃ₗ[ℤ]
      (system.obj (complexAbelianFiber A r.val)).periodLattice :=
  (N.periodBasis q).repr.trans (N.periodBasis r).repr.symm

@[simp] theorem periodTransport_basis (q r : N.neighborhood) (i : Fin N.rank) :
    N.periodTransport q r (N.periodBasis q i) = N.periodBasis r i := by
  simp [periodTransport]

@[simp] theorem repr_periodTransport (q r : N.neighborhood)
    (v : (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    (N.periodBasis r).repr (N.periodTransport q r v) = (N.periodBasis q).repr v := by
  simp [periodTransport]

/-- A period neighborhood is a path-connected space. -/
theorem pathConnectedSpace :
    letI := rationalSchemeTopology ℂ S
    PathConnectedSpace N.neighborhood :=
  letI := rationalSchemeTopology ℂ S
  isPathConnected_iff_pathConnectedSpace.mp N.isPathConnected

/-- The matrix of an endomorphism of the family in the period bases is the
same at all points of a period neighborhood: it is continuous with values in
a discrete space on a connected space. -/
theorem endomorphismMatrix_eq (f : A ⟶ A) (q r : N.neighborhood) (i j : Fin N.rank) :
    (N.periodBasis q).repr
        (system.periodMap ((baseChange q.val.left).map f) (N.periodBasis q j)) i =
      (N.periodBasis r).repr
        (system.periodMap ((baseChange r.val.left).map f) (N.periodBasis r j)) i := by
  let := rationalSchemeTopology ℂ S
  have := N.pathConnectedSpace
  have : DiscreteTopology (Matrix (Fin N.rank) (Fin N.rank) ℤ) :=
    inferInstanceAs (DiscreteTopology (Fin N.rank → Fin N.rank → ℤ))
  have h := PreconnectedSpace.constant inferInstance (N.continuous_endomorphism f)
    (x := q) (y := r)
  exact congrFun (congrFun h i) j

/-- The period transport intertwines the period maps of every endomorphism of
the family. -/
theorem periodTransport_periodMap (f : A ⟶ A) (q r : N.neighborhood)
    (v : (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.periodTransport q r (system.periodMap ((baseChange q.val.left).map f) v) =
      system.periodMap ((baseChange r.val.left).map f) (N.periodTransport q r v) :=
  basisChange_comm (N.periodBasis q) (N.periodBasis r) _ _
    (N.endomorphismMatrix_eq f q r) v

/-- The rational period transport between two fibers. -/
def rationalPeriodTransport (q r : N.neighborhood) :
    ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice ≃ₗ[ℚ]
      ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A r.val)).periodLattice :=
  LinearEquiv.baseChange ℤ ℚ _ _ (N.periodTransport q r)

@[simp] theorem rationalPeriodTransport_tmul (q r : N.neighborhood) (c : ℚ)
    (v : (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.rationalPeriodTransport q r (c ⊗ₜ[ℤ] v) = c ⊗ₜ[ℤ] N.periodTransport q r v :=
  rfl

/-- The rational period transport intertwines the rational period maps of
the fiberwise pullbacks of every endomorphism of the family. -/
theorem rationalPeriodTransport_tmul_periodMap (f : A ⟶ A) (c : ℚ) (q r : N.neighborhood)
    (x : ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.rationalPeriodTransport q r
        (system.rationalPeriodMap (c ⊗ₜ[ℤ] (baseChange q.val.left).map f) x) =
      system.rationalPeriodMap (c ⊗ₜ[ℤ] (baseChange r.val.left).map f)
        (N.rationalPeriodTransport q r x) := by
  rw [ComplexExponentialSystem.rationalPeriodMap_tmul,
    ComplexExponentialSystem.rationalPeriodMap_tmul]
  exact baseChange_comm ℚ (N.periodTransport q r) _ _
    (N.periodTransport_periodMap f q r) c x

/-- Fiberwise pullback of rational endomorphisms of the family. -/
def fiberHom (q : N.neighborhood) :
    Hom0 A A →ₗ[ℚ] Hom0 (complexAbelianFiber A q.val) (complexAbelianFiber A q.val) :=
  rationalBaseChangeHom q.val.left

theorem fiberHom_tmul (q : N.neighborhood) (c : ℚ) (f : A ⟶ A) :
    N.fiberHom q (c ⊗ₜ[ℤ] f) = c ⊗ₜ[ℤ] (baseChange q.val.left).map f :=
  rationalBaseChangeHom_tmul q.val.left c f

/-- The rational period map on a fiber of the pullback of a rational
endomorphism of the family. -/
def fiberPeriodMap (φ : Hom0 A A) (q : N.neighborhood) :
    (ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) →ₗ[ℚ]
      (ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :=
  system.rationalPeriodMap (A := complexAbelianFiber A q.val)
    (B := complexAbelianFiber A q.val) (N.fiberHom q φ)

theorem fiberPeriodMap_tmul (c : ℚ) (f : A ⟶ A) (q : N.neighborhood) :
    N.fiberPeriodMap (c ⊗ₜ[ℤ] f) q =
      system.rationalPeriodMap (c ⊗ₜ[ℤ] (baseChange q.val.left).map f) := by
  unfold fiberPeriodMap
  rw [fiberHom_tmul]

theorem fiberPeriodMap_add (φ ψ : Hom0 A A) (q : N.neighborhood) :
    N.fiberPeriodMap (φ + ψ) q = N.fiberPeriodMap φ q + N.fiberPeriodMap ψ q := by
  unfold fiberPeriodMap
  rw [map_add, map_add]

/-- The rational period transport intertwines the fiberwise rational period
maps of every rational endomorphism of the family. -/
theorem rationalPeriodTransport_fiberPeriodMap (φ : Hom0 A A) (q r : N.neighborhood)
    (x : ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.rationalPeriodTransport q r (N.fiberPeriodMap φ q x) =
      N.fiberPeriodMap φ r (N.rationalPeriodTransport q r x) := by
  induction φ using TensorProduct.inductionOn with
  | tmul c f =>
    rw [fiberPeriodMap_tmul, fiberPeriodMap_tmul]
    exact N.rationalPeriodTransport_tmul_periodMap f c q r x
  | add φ ψ hφ hψ =>
    rw [fiberPeriodMap_add, fiberPeriodMap_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, hφ, hψ]

variable {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] End0 A)

/-- Fiberwise pullback of rational endomorphisms as an algebra map. -/
def fiberEnd (q : N.neighborhood) : End0 A →ₐ[ℚ] End0 (complexAbelianFiber A q.val) :=
  rationalBaseChangeEnd q.val.left A

/-- The rational action of `D` on a fiber: the action of the pullback of the
family with its rational action along the point. -/
def fiberAction (q : N.neighborhood) : D →ₐ[ℚ] End0 (complexAbelianFiber A q.val) :=
  ((RationalAlgebraAction.pullback q.val.left).obj (RationalAlgebraAction.of A i)).action

theorem fiberAction_eq (q : N.neighborhood) : N.fiberAction i q = (N.fiberEnd q).comp i :=
  rfl

theorem fiberAction_smul (q : N.neighborhood) (d : D)
    (x : ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    letI := system.periodModule (N.fiberAction i q)
    d • x = N.fiberPeriodMap (i d).asHom q x :=
  rfl

/-- The rational period transport is linear for the period modules of a
rational algebra action on the family. -/
def regularPeriodTransport (q r : N.neighborhood) :
    letI := system.periodModule (N.fiberAction i q)
    letI := system.periodModule (N.fiberAction i r)
    (ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) ≃ₗ[D]
      (ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A r.val)).periodLattice) := by
  letI := system.periodModule (N.fiberAction i q)
  letI := system.periodModule (N.fiberAction i r)
  exact
    { toFun := N.rationalPeriodTransport q r
      invFun := (N.rationalPeriodTransport q r).symm
      left_inv := (N.rationalPeriodTransport q r).left_inv
      right_inv := (N.rationalPeriodTransport q r).right_inv
      map_add' := (N.rationalPeriodTransport q r).map_add
      map_smul' := fun d x => by
        rw [N.fiberAction_smul i q d x, RingHom.id_apply, N.fiberAction_smul i r d]
        exact N.rationalPeriodTransport_fiberPeriodMap (i d).asHom q r x }

@[simp] theorem regularPeriodTransport_apply (q r : N.neighborhood)
    (x : ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.regularPeriodTransport i q r x = N.rationalPeriodTransport q r x :=
  rfl

/-- The rational regular frame of a fiber obtained by transporting a regular
frame of another fiber. -/
def transportedFrame (q r : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) :
    system.RegularPeriodFrame (N.fiberAction i r) :=
  letI := system.periodModule (N.fiberAction i q)
  letI := system.periodModule (N.fiberAction i r)
  f.trans (N.regularPeriodTransport i q r)

theorem transportedFrame_apply (q r : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) (a : D) :
    N.transportedFrame i q r f a = N.rationalPeriodTransport q r (f a) :=
  rfl

/-- Real coordinates on the Lie space of a fiber in its period basis. -/
def realCoordinates (q : N.neighborhood) :
    (Fin (system.obj (complexAbelianFiber A q.val)).dimension → ℂ) ≃ₗ[ℝ] (Fin N.rank → ℝ) :=
  ((N.periodBasis q).ofZLatticeBasis ℝ
    (system.obj (complexAbelianFiber A q.val)).periodLattice).equivFun

theorem realCoordinates_period (q : N.neighborhood)
    (w : (system.obj (complexAbelianFiber A q.val)).periodLattice) (j : Fin N.rank) :
    N.realCoordinates q (w : Fin (system.obj (complexAbelianFiber A q.val)).dimension → ℂ) j =
      ((N.periodBasis q).repr w j : ℝ) := by
  unfold realCoordinates
  rw [Module.Basis.equivFun_apply, Module.Basis.ofZLatticeBasis_repr_apply]

/-- The rational period transport preserves real coordinates in the period
bases. -/
theorem realCoordinates_rationalPeriodTransport (q r : N.neighborhood)
    (v : ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.realCoordinates r (system.rationalPeriodInclusion (complexAbelianFiber A r.val)
        (N.rationalPeriodTransport q r v)) =
      N.realCoordinates q (system.rationalPeriodInclusion (complexAbelianFiber A q.val) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c w =>
    rw [rationalPeriodTransport_tmul, ComplexExponentialSystem.rationalPeriodInclusion_tmul,
      ComplexExponentialSystem.rationalPeriodInclusion_tmul, ← Rat.cast_smul_eq_qsmul ℝ,
      ← Rat.cast_smul_eq_qsmul ℝ, map_smul, map_smul]
    congr 1
    funext j
    rw [realCoordinates_period, realCoordinates_period, repr_periodTransport]
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The real realization of a regular frame followed by the real period
coordinates. -/
def realFrameCoordinates (q : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) :
    (ℝ ⊗[ℚ] D) ≃ₗ[ℝ] (Fin N.rank → ℝ) :=
  (system.realRegularPeriodEquiv (N.fiberAction i q) f).trans (N.realCoordinates q)

/-- The transported regular frames have the same real period coordinates. -/
theorem realCoordinates_transportedFrame (q r : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) (x : ℝ ⊗[ℚ] D) :
    N.realCoordinates r (system.realRegularPeriodEquiv (N.fiberAction i r)
        (N.transportedFrame i q r f) x) = N.realFrameCoordinates i q f x := by
  unfold realFrameCoordinates
  rw [LinearEquiv.trans_apply]
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    rw [ComplexExponentialSystem.realRegularPeriodEquiv_tmul,
      ComplexExponentialSystem.realRegularPeriodEquiv_tmul, map_smul, map_smul,
      transportedFrame_apply, realCoordinates_rationalPeriodTransport]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The matrix of multiplication by `i` in a real coordinate system acts on
coordinate vectors by matrix multiplication. -/
theorem realCoordinates_complexI (q : N.neighborhood) (w : Fin N.rank → ℝ) :
    N.realCoordinates q (Complex.I • (N.realCoordinates q).symm w) =
      (complexStructureInPeriodBasis (system.obj (complexAbelianFiber A q.val))
        (N.periodBasis q)).mulVec w := by
  let L : (Fin N.rank → ℝ) →ₗ[ℝ] (Fin N.rank → ℝ) :=
    (N.realCoordinates q).toLinearMap ∘ₗ
      (Complex.I • (LinearMap.id :
        (Fin (system.obj (complexAbelianFiber A q.val)).dimension → ℂ) →ₗ[ℝ]
          (Fin (system.obj (complexAbelianFiber A q.val)).dimension → ℂ))) ∘ₗ
      (N.realCoordinates q).symm.toLinearMap
  have hM : complexStructureInPeriodBasis (system.obj (complexAbelianFiber A q.val))
      (N.periodBasis q) = LinearMap.toMatrix' L := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [hM, LinearMap.toMatrix'_mulVec]
  rfl

/-- The complex structure of a transported regular frame, in the real
coordinates of the original frame, is the period matrix of multiplication by
`i` at the new point applied to the coordinates of `1`. -/
theorem realRegularPeriodHom_transportedFrame (q r : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) :
    N.realFrameCoordinates i q f
        (system.realRegularPeriodHom (N.fiberAction i r) (N.transportedFrame i q r f)
          Complex.I) =
      (complexStructureInPeriodBasis (system.obj (complexAbelianFiber A r.val))
        (N.periodBasis r)).mulVec (N.realFrameCoordinates i q f 1) := by
  obtain ⟨e, he⟩ : ∃ e, e = system.realRegularPeriodEquiv (N.fiberAction i r)
      (N.transportedFrame i q r f) := ⟨_, rfl⟩
  have hG (x : ℝ ⊗[ℚ] D) : N.realFrameCoordinates i q f x = N.realCoordinates r (e x) := by
    rw [he]
    exact (N.realCoordinates_transportedFrame i q r f x).symm
  have hH : system.realRegularPeriodHom (N.fiberAction i r) (N.transportedFrame i q r f)
      Complex.I = e.symm (Complex.I • e 1) := by
    rw [he]
    apply (system.realRegularPeriodEquiv (N.fiberAction i r)
      (N.transportedFrame i q r f)).injective
    rw [LinearEquiv.apply_symm_apply, ← system.realRegularPeriodHom_apply (N.fiberAction i r)
      (N.transportedFrame i q r f) Complex.I 1, one_mul]
  calc N.realFrameCoordinates i q f
        (system.realRegularPeriodHom (N.fiberAction i r) (N.transportedFrame i q r f)
          Complex.I)
      = N.realCoordinates r (e (e.symm (Complex.I • e 1))) := by rw [hH, hG]
    _ = N.realCoordinates r (Complex.I • (N.realCoordinates r).symm
          (N.realCoordinates r (e 1))) := by
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    _ = _ := by rw [N.realCoordinates_complexI r, ← hG]

/-- The transported complex structures vary continuously in the real
coordinates of the original frame. -/
theorem continuous_realRegularPeriodHom_transportedFrame (q : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) :
    letI := rationalSchemeTopology ℂ S
    Continuous (fun r : N.neighborhood => N.realFrameCoordinates i q f
      (system.realRegularPeriodHom (N.fiberAction i r) (N.transportedFrame i q r f)
        Complex.I)) := by
  let := rationalSchemeTopology ℂ S
  simp only [realRegularPeriodHom_transportedFrame]
  exact N.continuous_complexStructure.matrix_mulVec continuous_const

end Langlands.AbelianScheme.ComplexPeriodNeighborhood
