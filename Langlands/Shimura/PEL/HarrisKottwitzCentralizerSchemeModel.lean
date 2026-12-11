import Langlands.GroupScheme.AffinePointIso
import Langlands.Shimura.PEL.HarrisKottwitzAdelicFibreComparison

/-! # The involutive algebra model of the rational centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Opposite _root_.AlgebraicGeometry
open NumberField Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.BaseChange Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.AlgebraInvolution

variable {k A S T : Type} [Field k] [Ring A] [Algebra k A]
  [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  (σ : AlgebraInvolution k A) (g₀ : σ.similitudes)

local notation "τ" => σ.similitudeCentralizerInvolution g₀

/-- Inclusion of the centralizer of a diagonal similitude commutes with
change of coefficients. -/
theorem similitudeCentralizerPointsEquiv_naturality (f : S →ₐ[k] T) (x : (τ).Points S) :
    (σ.similitudeCentralizerPointsEquiv g₀ T ((τ).pointsMap f x)).val =
      σ.pointsMap f (σ.similitudeCentralizerPointsEquiv g₀ S x).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change (σ.similitudeCentralizerInclusion g₀ T)
        (changeCoefficients f (x.val.1 : S ⊗[k] σ.similitudeCentralizerAlgebra g₀)) =
      changeCoefficients f ((σ.similitudeCentralizerInclusion g₀ S) (x.val.1 : _))
    generalize (x.val.1 : S ⊗[k] σ.similitudeCentralizerAlgebra g₀) = z
    induction z using TensorProduct.inductionOn with
    | tmul r b => rfl
    | add y z hy hz => simp only [_root_.map_add, hy, hz]
  · rfl

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "gq" => (s).similitudes
local notation "V" => (algSpec (CommRingCat.of ℚ))
local notation "Z" => rationalCentralizer D

private theorem diagonal_affinePoint (g₀ : gq) (R : CommAlgCat ℚ) :
    D.rationalAffinePointsEquiv R (toUnit ((V).obj (op R)) ≫ rationalSchemePoint D g₀) =
      (s).diagonalPoints R g₀ := by
  let x := D.rationalPointsEquiv.symm g₀
  let a : CommAlgCat.of ℚ ℚ ⟶ R := CommAlgCat.ofHom (Algebra.ofId ℚ R)
  let i : ((V).obj (op (CommAlgCat.of ℚ ℚ))) ⟶ 𝟙_ (Over (Spec (CommRingCat.of ℚ))) :=
    (ringTestSelfIso ℚ).hom
  have hx : i ≫ rationalSchemePoint D g₀ = x :=
    (rationalCoeffEquiv ℚ G).apply_symm_apply _
  have he : (G).affinePointMap a x = toUnit ((V).obj (op R)) ≫ rationalSchemePoint D g₀ := by
    rw [GroupScheme.affinePointMap_apply, ← hx, ← Category.assoc]
    exact congrArg (· ≫ rationalSchemePoint D g₀) (toUnit_unique _ _)
  exact (congrArg (D.rationalAffinePointsEquiv R) he.symm).trans
    ((D.affinePointsEquiv_affinePointMap_rational a x).trans
      (congrArg ((s).diagonalPoints R) (D.rationalPointsEquiv.apply_symm_apply g₀)))

private def centralizerAmbientEquiv (g₀ : gq) (R : CommAlgCat ℚ) :
    ((G).pointCentralizer (rationalSchemePoint D g₀)).carrier ((V).obj (op R)) ≃*
      twistedCentralizer (MonoidHom.id ((s).Points R)) ((s).diagonalPoints R g₀) := by
  let e : ((V).obj (op R) ⟶ (G).X) ≃* (s).Points R := D.rationalAffinePointsEquiv R
  let x₀ := toUnit ((V).obj (op R)) ≫ rationalSchemePoint D g₀
  have h₀ : e x₀ = (s).diagonalPoints R g₀ := diagonal_affinePoint D g₀ R
  have h (x : (V).obj (op R) ⟶ (G).X) :
      x ∈ ((G).pointCentralizer (rationalSchemePoint D g₀)).carrier ((V).obj (op R)) ↔
        e x ∈ twistedCentralizer (MonoidHom.id ((s).Points R)) ((s).diagonalPoints R g₀) := by
    rw [GroupScheme.mem_pointCentralizer, twistedCentralizer_id,
      Subgroup.mem_centralizer_singleton_iff, ← h₀]
    change (x * x₀ = x₀ * x) ↔ (e x * e x₀ = e x₀ * e x)
    constructor
    · intro h
      simpa only [_root_.map_mul] using congrArg e h
    · intro h
      apply e.injective
      simpa only [_root_.map_mul] using h
  exact { Equiv.subtypeEquiv e.toEquiv h with
    map_mul' := fun a b => Subtype.ext (e.map_mul a.val b.val) }

/-- On affine test algebras the rational centralizer consists of
similitudes of the centralizer algebra with its restricted involution. -/
def rationalCentralizerAffinePointsEquiv (g₀ : gq) (R : CommAlgCat ℚ) :
    (Z g₀).group.affinePoints R ≃* ((s).similitudeCentralizerInvolution g₀).Points R :=
  (((Z g₀).represents.pointsEquiv _).trans (centralizerAmbientEquiv D g₀ R)).trans
    ((s).similitudeCentralizerPointsEquiv g₀ R).symm

theorem rationalCentralizerAffinePointsEquiv_inclusion (g₀ : gq) (R : CommAlgCat ℚ)
    (x : (Z g₀).group.affinePoints R) :
    ((s).similitudeCentralizerPointsEquiv g₀ R (rationalCentralizerAffinePointsEquiv D g₀ R x)).val =
      D.rationalAffinePointsEquiv R (x ≫ (Z g₀).hom.hom.hom) := by
  simp only [rationalCentralizerAffinePointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

theorem rationalCentralizerAffinePointsEquiv_naturality (g₀ : gq) {R T : CommAlgCat ℚ}
    (f : R ⟶ T) (x : (Z g₀).group.affinePoints R) :
    rationalCentralizerAffinePointsEquiv D g₀ T ((Z g₀).group.affinePointMap f x) =
      ((s).similitudeCentralizerInvolution g₀).pointsMap f.hom
        (rationalCentralizerAffinePointsEquiv D g₀ R x) := by
  apply ((s).similitudeCentralizerPointsEquiv g₀ T).injective
  apply Subtype.ext
  rw [similitudeCentralizerPointsEquiv_naturality, rationalCentralizerAffinePointsEquiv_inclusion,
    rationalCentralizerAffinePointsEquiv_inclusion, GroupScheme.affinePointMap_apply,
    Category.assoc, D.rationalAffinePointsEquiv_naturality]
  rfl

/-- The scheme of similitudes of the centralizer algebra represents the
ordinary rational centralizer. -/
def rationalCentralizerSchemeIso (g₀ : gq) {d : ℕ}
    (b : Module.Basis (Fin d) ℚ ((s).similitudeCentralizerAlgebra g₀)) :
    (Z g₀).group ≅ groupScheme b ((s).similitudeCentralizerInvolution g₀) := by
  let τ := (s).similitudeCentralizerInvolution g₀
  let : IsAffineHom (G).X.hom := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom
      (algebraMap ℚ ((s).similitudeCoordinateRing D.rationalBasis))))
    infer_instance
  let : IsAffineHom (Z g₀).group.X.hom := (Z g₀).closed.isAffineHom
  let : IsAffine (Z g₀).group.X.left := isAffine_of_isAffineHom (Z g₀).group.X.hom
  let e (R : CommAlgCat ℚ) : (groupScheme b τ).affinePoints R ≃* (τ).Points R :=
    affinePointsEquiv b τ R
  have he {R T : CommAlgCat ℚ} (f : R ⟶ T) (x : (groupScheme b τ).affinePoints R) :
      e T ((groupScheme b τ).affinePointMap f x) = (τ).pointsMap f.hom (e R x) :=
    affinePointsEquiv_naturality b τ f x
  refine isoOfAffinePoints
    (fun R => (rationalCentralizerAffinePointsEquiv D g₀ R).trans (e R).symm) ?_
  intro R T f x
  apply (e T).injective
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  refine (rationalCentralizerAffinePointsEquiv_naturality D g₀ f x).trans ?_
  let y := rationalCentralizerAffinePointsEquiv D g₀ R x
  exact ((he f ((e R).symm y)).trans
    (congrArg ((τ).pointsMap f.hom) ((e R).apply_symm_apply y))).symm

end Langlands.Shimura.PEL.KottwitzPointCount
