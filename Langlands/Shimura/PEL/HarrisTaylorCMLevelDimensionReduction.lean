import Langlands.Shimura.PEL.HarrisTaylorCMTangentDimensionStatement
import Langlands.Shimura.PEL.HarrisTaylorCMLevelDimensionStatement
import Langlands.AlgebraicGeometry.SmoothFieldRelativeDimensionDescent

/-! # Relative dimension of the Harris CM level schemes from tangent dimensions

The relative dimension statement `CMLevelRelativeDimensionStatement` follows from the tangent
dimension statement `CMTangentDimensionStatement`. See
`HarrisTaylorCMLevelDimensionReduction.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FirstOrderLifts

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀)}
  {preservation : pullbackTensorComparisonIsIsoStatement.{0}}
  {composition : PullbackTensorCompositionStatement.{0}}
  {unitCoherence : PullbackTensorUnitCoherenceStatement.{0}}
  {associativity : ExplicitPullbackTensorAssociativityStatement.{0}}
  {comparison : TensorMonoidalLeftUnitorComparisonStatement.{0}}
  {symmetry : PullbackTensorSymmetryStatement.{0}}
  {stability : PicardZeroPullbackStatement.{0}}
  {square : MumfordBundlePicardZeroStatement.{0}}
  {universality : PicardZeroUniversalBaseChangeStatement.{0}}
  {dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0}}
  {polarizationStability : PolarizationBaseChangeStatement.{0}}
  {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : Global.RationalProfiniteIntegerAdeleComparison}
  {htor : TorsionFiniteEtaleStatement.{0}}

local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality
local notation "firstTest" => firstOrderTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

namespace CMLevelRepresentation

variable {U : SmallCMLevel D}
  (R : CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor U)
  {κ : Type} [Field κ] (p : Spec (.of κ) ⟶ R.base.obj.left)

theorem uliftYoneda_map_up {T T' : DisBases} (r : T ⟶ T') (G : T' ⟶ R.base) :
    (uliftYoneda.{1}.obj R.base).map r.op ⟨G⟩ = ⟨r ≫ G⟩ :=
  rfl

/-- A point `p : Spec κ ⟶ S_U` of the representing scheme, as a morphism of test bases from
`Spec κ` with the composite structure morphism. -/
def testPoint : test κ (p ≫ R.base.obj.hom) ⟶ R.base :=
  ObjectProperty.homMk (Over.homMk p rfl)

/-- The moduli class over `Spec κ` corresponding to a point `p` of the representing scheme. -/
def pointClass : ((moduli).obj U).obj (Opposite.op (test κ (p ≫ R.base.obj.hom))) :=
  R.represents.hom.app _ ⟨R.testPoint p⟩

/-- A first-order lift of `p`, as a morphism of test bases from `Spec (κ ⊕ κᵏ)`. -/
def liftHom {k : ℕ} (g : Lift R.base.obj.hom p k) :
    firstTest κ (p ≫ R.base.obj.hom) k ⟶ R.base :=
  ObjectProperty.homMk (Over.homMk g.1 g.2.2)

theorem firstOrderTestPoint_comp_liftHom {k : ℕ} (g : Lift R.base.obj.hom p k) :
    firstOrderTestPoint D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ (p ≫ R.base.obj.hom) k ≫ R.liftHom p g =
      R.testPoint p := by
  ext : 1
  apply Over.OverMorphism.ext
  exact g.2.1

theorem firstOrderTestMap_comp_liftHom {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (g : Lift R.base.obj.hom p k) :
    firstOrderTestMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ (p ≫ R.base.obj.hom) φ ≫ R.liftHom p g =
      R.liftHom p (Lift.map R.base.obj.hom p φ g) := by
  ext : 1
  apply Over.OverMorphism.ext
  rfl

/-- The first-order lifts of a point `p` of the representing scheme are the tangent fibre of
the moduli presheaf at the class of `p`. -/
def liftEquiv (k : ℕ) :
    Lift R.base.obj.hom p k ≃
      tangentFibre D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor U κ (p ≫ R.base.obj.hom) (R.pointClass p) k where
  toFun g := ⟨R.represents.hom.app _ ⟨R.liftHom p g⟩,
    (NatTrans.naturality_apply R.represents.hom
      (firstOrderTestPoint D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ (p ≫ R.base.obj.hom) k).op
      ⟨R.liftHom p g⟩).symm.trans
      (congrArg (R.represents.hom.app _)
        ((R.uliftYoneda_map_up _ _).trans
          (congrArg ULift.up (R.firstOrderTestPoint_comp_liftHom p g))))⟩
  invFun y := ⟨(R.represents.inv.app _ y.1).down.hom.left, by
    have h1 := NatTrans.naturality_apply R.represents.inv
      (firstOrderTestPoint D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality κ (p ≫ R.base.obj.hom) k).op y.1
    have h2 : R.represents.inv.app _ (R.pointClass p) = ⟨R.testPoint p⟩ :=
      Iso.hom_inv_id_app_apply R.represents _ ⟨R.testPoint p⟩
    have h3 := h2.symm.trans ((congrArg (R.represents.inv.app _) y.2).symm.trans h1)
    exact (congrArg (fun a : ULift (test κ (p ≫ R.base.obj.hom) ⟶ R.base) => a.down.hom.left)
      h3).symm,
    Over.w (R.represents.inv.app _ y.1).down.hom⟩
  left_inv g := by
    apply Subtype.ext
    exact congrArg
      (fun a : ULift (firstTest κ (p ≫ R.base.obj.hom) k ⟶ R.base) => a.down.hom.left)
      (Iso.hom_inv_id_app_apply R.represents _ ⟨R.liftHom p g⟩)
  right_inv y := by
    apply Subtype.ext
    exact Iso.inv_hom_id_app_apply R.represents _ y.1

theorem liftEquiv_map {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (g : Lift R.base.obj.hom p k) :
    R.liftEquiv p l (Lift.map R.base.obj.hom p φ g) =
      tangentFibreMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor U κ (p ≫ R.base.obj.hom) (R.pointClass p) φ (R.liftEquiv p k g) := by
  apply Subtype.ext
  change R.represents.hom.app _ ⟨R.liftHom p (Lift.map R.base.obj.hom p φ g)⟩ =
    ((moduli).obj U).map (firstOrderTestMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality κ (p ≫ R.base.obj.hom) φ).op
      (R.represents.hom.app _ ⟨R.liftHom p g⟩)
  have h1 : (⟨R.liftHom p (Lift.map R.base.obj.hom p φ g)⟩ :
      ULift (firstTest κ (p ≫ R.base.obj.hom) l ⟶ R.base)) =
      (uliftYoneda.{1}.obj R.base).map (firstOrderTestMap D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality κ
        (p ≫ R.base.obj.hom) φ).op ⟨R.liftHom p g⟩ :=
    (congrArg ULift.up (R.firstOrderTestMap_comp_liftHom p φ g).symm).trans
      (R.uliftYoneda_map_up _ _).symm
  have h2 := NatTrans.naturality_apply R.represents.hom
    (firstOrderTestMap D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality κ (p ≫ R.base.obj.hom) φ).op ⟨R.liftHom p g⟩
  exact (congrArg (R.represents.hom.app
    (Opposite.op (firstTest κ (p ≫ R.base.obj.hom) l))) h1).trans h2

/-- The relative dimension of a standard-smooth chart of the representing scheme through a
point `p : Spec κ ⟶ S_U` is the tangent dimension `n - 1`. -/
theorem eq_of_tangentDimension
    (htan : CMLevelTangentDimensionStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor U)
    {V₀ : (Spec (.of F)).Opens} (hV₀ : IsAffineOpen V₀) {V : R.base.obj.left.Opens}
    (hV : IsAffineOpen V) (e : V ≤ R.base.obj.hom ⁻¹ᵁ V₀) (hpV : Set.range p ⊆ V) (m : ℕ)
    (hm : (R.base.obj.hom.appLE V₀ V e).hom.IsStandardSmoothOfRelativeDimension m) :
    m = n - 1 := by
  obtain ⟨W, _, _, _, hW, eW, heW⟩ := htan κ (p ≫ R.base.obj.hom) (R.pointClass p)
  rw [← hW]
  refine relativeDimension_eq_finrank R.base.obj.hom p hV₀ hV e hpV m hm
    (fun k => (R.liftEquiv p k).trans (eW k)) ?_
  intro k l φ g
  exact (congrArg (eW l) (R.liftEquiv_map p φ g)).trans (heW k l φ (R.liftEquiv p k g))

end CMLevelRepresentation

/-- **Relative dimension from tangent dimensions.** The tangent dimension statement for the
Harris CM moduli problem implies that every representing scheme at a sufficiently small level is
smooth of relative dimension `n - 1` over `F`. -/
theorem cmLevelRelativeDimensionStatement_of_cmTangentDimensionStatement
    (htan : CMTangentDimensionStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor) :
    CMLevelRelativeDimensionStatement D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor := by
  intro hdiv hn U R
  have := R.smooth
  constructor
  intro x
  obtain ⟨V₀, hV₀, V, hV, hx, e, hst⟩ := Smooth.exists_isStandardSmooth R.base.obj.hom x
  let : Algebra Γ(Spec (.of F), V₀) Γ(R.base.obj.left, V) :=
    (R.base.obj.hom.appLE V₀ V e).hom.toAlgebra
  have : Algebra.IsStandardSmooth Γ(Spec (.of F), V₀) Γ(R.base.obj.left, V) := hst
  obtain ⟨m, hm⟩ := exists_standardSmooth_dimension Γ(Spec (.of F), V₀) Γ(R.base.obj.left, V)
  refine ⟨V₀, hV₀, V, hV, hx, e, ?_⟩
  have hmW : m = n - 1 :=
    R.eq_of_tangentDimension (R.base.obj.left.fromSpecResidueField x) (htan hdiv hn U) hV₀ hV e
      (by
        rintro _ ⟨s, rfl⟩
        exact (congrArg (· ∈ V) (Scheme.fromSpecResidueField_apply x s)).mpr hx) m hm
  subst hmW
  exact hm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
