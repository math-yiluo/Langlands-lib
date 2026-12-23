import Langlands.Endoscopy.EllipticSL2.UpperRootValue
import Langlands.Endoscopy.EllipticSL2.UpperConjugation
import Langlands.GroupScheme.Rational.CorootRationalGaloisTransport

/-! # Rationality of the splitting in upper coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1536
set_option maxHeartbeats 60000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [Field K] [Algebra F K]
local notation "bc" => algebraBaseMap F K

section Points

variable {G : GroupScheme (Spec (CommRingCat.of F))}

open GaloisPointComparison

private theorem basePoints_affine
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((GroupScheme.baseChange bc).obj G).X) :
    basePoints F K G x = Lie.affineBaseChangeEquiv F K G K
      ((Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫ x) := by
  unfold basePoints
  rw [MulEquiv.trans_apply]
  apply congrArg (Lie.affineBaseChangeEquiv F K G K)
  rfl

theorem basePoints_eq_baseChangeCoeffEquiv
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((GroupScheme.baseChange bc).obj G).X) :
    basePoints F K G x = baseChangeCoeffEquiv F K G x := by
  rw [basePoints_affine]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, Lie.affineBaseChangeEquiv_left]
  change (𝟙 _ ≫ x.left) ≫ _ = _
  rw [Category.id_comp]

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (pin : GaloisPinningData F K G)

local notation "p" => pin.toSplitPinning
local notation "b" => basePoints F K G

theorem galoisAction_coroot (σ : K ≃ₐ[F] K) (j : pin.rootIndex) :
    (p).rootDatum.coroot ((pin.galoisAction σ).indexEquiv j) =
      cocharacterLattice.galoisRepresentation F K pin.torus σ ((p).rootDatum.coroot j) := by
  have he : (pin.galoisAction σ).coweightMap
      ((p).rootDatum.coroot ((pin.galoisAction σ).indexEquiv j)) = (p).rootDatum.coroot j := by
    rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  change cocharacterLattice.galoisRepresentation F K pin.torus σ⁻¹ _ = _ at he
  rw [← he, Representation.self_inv_apply]

omit [LocallyOfFiniteType G.X.hom] in
theorem basePoints_pinnedCorootPoint (j : pin.rootIndex) (v : Kˣ) :
    b (pinnedCorootPoint pin j v ≫ (p).inclusion.hom.hom) =
      baseChangeCoeffEquiv F K G (rationalCocharacterValue F K G
        (CommGroupScheme.groupHom ((p).rootDatum.coroot j) ≫
          (GroupScheme.baseChange bc).map pin.inclusion) v) := by
  rw [basePoints_eq_baseChangeCoeffEquiv, pinnedCorootPoint_eq, Category.assoc]
  rfl

/-- Galois transports both the pinned coroot and its unit argument. -/
theorem pinnedCorootPoint_smul (σ : K ≃ₐ[F] K) (j : pin.rootIndex) (v : Kˣ) :
    σ • b (pinnedCorootPoint pin j v ≫ (p).inclusion.hom.hom) =
      b (pinnedCorootPoint pin ((pin.galoisAction σ).indexEquiv j)
        (Units.map σ.toMonoidHom v) ≫ (p).inclusion.hom.hom) := by
  rw [basePoints_pinnedCorootPoint, basePoints_pinnedCorootPoint, galoisAction_coroot]
  have h := congrArg (baseChangeCoeffEquiv F K G)
    (cocharacterLattice.rationalValue_galoisRepresentation F K pin.torus pin.inclusion
      σ ((p).rootDatum.coroot j) v)
  exact (baseChangeCoeffEquiv_rationalConjugate F K G σ _).symm.trans h

variable {pin} {M : affinePoints G (CommAlgCat.of F K) →* SL(2, K)}
  {t : Fˣ} {a : pin.toSplitPinning.base.support}
  (r : UpperRootCoordinates pin M t a) (hi : Function.Injective M)
  (hs : ∀ (σ : K ≃ₐ[F] K) z, M (σ • z) =
    Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (M z))

include r hi hs

/-- The diagonal formula forces the chosen simple root to be Galois fixed. -/
theorem UpperRootCoordinates.fixed [Infinite K] (σ : K ≃ₐ[F] K) :
    (pin.galoisAction σ).indexEquiv a = a.val := by
  apply (p).rootDatum.coroot.injective
  apply Additive.toMul.injective
  apply Grp.hom_ext
  let : Mono (p).inclusion.hom.hom := IsClosedSubgroup.mono_overHom (p).isMaximalTorus.2.1
  apply (cancel_mono (p).inclusion.hom.hom).mp
  apply isSplitTorus_gm.hom_ext_kpoints
  intro x
  let v := Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K))) x
  let u := Units.map σ.symm.toMonoidHom v
  have hv : Units.map σ.toMonoidHom u = v := Units.ext (σ.apply_symm_apply _)
  have h := pinnedCorootPoint_smul pin σ a.val u
  rw [hv] at h
  have hx : (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm v = x :=
    MulEquiv.symm_apply_apply _ _
  rw [← Category.assoc, ← Category.assoc, ← hx]
  rw [← pinnedCorootPoint_eq pin ((pin.galoisAction σ).indexEquiv a) v,
    ← pinnedCorootPoint_eq pin a.val v]
  apply (b).injective
  apply hi
  rw [← h, hs, r.diagonal, r.diagonal]
  apply Subtype.ext
  change (diag2 (u : K) u.ne_zero).val.map σ = _
  rw [diag2_coe', diag2_coe']
  have hu : σ (u : K) = v := congrArg Units.val hv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hu]

/-- For a cyclic character lattice, the root fixed above is the only simple root. -/
theorem UpperRootCoordinates.rational_of_cyclic [IsAlgClosed K] [CharZero K]
    (c : characterLattice (p).torus ≃+ ℤ) : IsRationalSplitting pin := by
  let := (p).isReduced
  have ha (j : (p).base.support) : j = a :=
    Subtype.ext (eq_of_isPos_rankOne _ _ c ((p).base.isPos_of_mem_support j.property)
      ((p).base.isPos_of_mem_support a.property))
  constructor
  · intro σ j
    have he := r.fixed hi hs σ
    constructor
    · intro hj
      rw [show j = a.val from congrArg Subtype.val (ha ⟨j, hj⟩), he]
      exact a.property
    · intro hj
      have hj' := congrArg Subtype.val (ha ⟨_, hj⟩)
      rw [(pin.galoisAction σ).indexEquiv.injective (hj'.trans he.symm)]
      exact a.property
  · intro σ j k x y _ hx hy z
    obtain rfl := ha j
    obtain rfl := ha k
    exact r.rootPoint_smul hi hs hx hy σ z

end Points

variable [CharZero F] [CharZero K] [IsSepClosure F K] {d : F} [Fact (¬ IsSquare d)]
  (τ : Extension d →ₐ[F] K)

attribute [local instance] coverAffine coverSmooth

variable {t : Fˣ} {pin : GaloisPinningData F K (ellipticChoice F d).cover}
  {a : pin.toSplitPinning.base.support}

include τ in
/-- The rational splitting condition follows from the three upper coordinates. -/
theorem UpperRootCoordinates.isRationalSplitting
    (r : UpperRootCoordinates pin (coverMatrix d K) t a) : IsRationalSplitting pin := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨e, _⟩ := exists_eigenbasisIso τ (a := a) r.diagonal
  apply r.rational_of_cyclic coverMatrix_injective coverMatrix_smul
  exact (characterLattice.congr e).trans
    ((characterLattice.congr ((CommGroupScheme.baseChange bc).mapIso
      (ellipticProjectionIso d))).trans
        (quadraticCharacterCoordinate F (Extension d) K
          (Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)) τ))

/-- A presentation from upper coordinates alone, for the chosen quadratic embedding. -/
def UpperRootCoordinates.presentation
    (r : UpperRootCoordinates pin (coverMatrix d K) t a) : UpperRootPresentation τ t :=
  r.toPresentation τ (r.isRationalSplitting τ)

end Langlands.Endoscopy.EllipticSL2
