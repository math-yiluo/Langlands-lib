import Langlands.Endoscopy.Weighted.FacetOrbitDepthModel
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.GroupScheme.Rational.NormalizedRootExistenceProof
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Lie.AffineBracketMatrix

/-! # Choosing a pinning adapted to chart vectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.SplitExistence Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.Endoscopy.Nonstandard Matrix
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe u i x y

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {D : BasedDatum.{i,x,y}} {R : Set D.I} {L : LeviCoordinates p D R}

/-- A choice of nonzero vector in every root line, indexed by Levi coordinates. -/
structure LeviCoordinates.RootVectors (L : LeviCoordinates p D R) where
  raw : R → Additive (lieKernel G K)
  nonzero (a : R) : raw a ≠ 0
  mem (a : R) : raw a ∈ weightSpace p.inclusion (L.weight (D.datum.root a))

namespace LeviCoordinates.RootVectors

variable (V : L.RootVectors)

def vector (j : p.rootIndex) : weightSpace p.inclusion (p.rootDatum.root j) :=
  ⟨V.raw (L.index j), by rw [← L.root]; exact V.mem _⟩

theorem vector_ne (j : p.rootIndex) : V.vector j ≠ 0 :=
  fun h => V.nonzero _ (congrArg Subtype.val h)

/-- Identify a root line with the field using the prescribed vector. -/
def line (j : p.rootIndex) : K ≃ₗ[K] weightSpace p.inclusion (p.rootDatum.root j) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (V.vector j)) <| by
    refine ⟨smul_left_injective K (V.vector_ne j), ?_⟩
    have h := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
      p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum j
    exact (finrank_eq_one_iff_of_nonzero' _ (V.vector_ne j)).mp h

variable (b : p.rootDatum.Base)

/-- Keep the torus, root datum and labels. Choose the supplied base and the
given vectors on its simple roots. -/
def pin : SplitPinning G :=
  { p with base := b, pinning := { trivialization := fun a => V.line a } }

def coords : LeviCoordinates (V.pin b) D R where
  weight := L.weight
  index := L.index
  root := L.root
  pairing := L.pairing

theorem rootVector (a : b.support) :
    (V.pin b).pinning.rootVector a = V.raw (L.index a.val) := by
  change ((1 : K) • V.vector a.val).val = _
  rw [one_smul]
  rfl

end LeviCoordinates.RootVectors

namespace Facet

variable {E : ChevalleyData p.rootDatum p.base} (M : E.ChevGroup K)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth
local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of K) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

/-- Matrix coordinates on the Lie algebra through the pinned comparison. -/
def pinnedLieMatrix : Additive (lieKernel G K) →ₗ[K] Matrix (Fin E.n) (Fin E.n) K :=
  (M.lieMat K).comp (Lie.targetMapLinear (p.chevalleyIso M).groupIso.inv K)

theorem pinnedLieMatrix_injective : Function.Injective (pinnedLieMatrix M) :=
  (M.lieMat_injective K).comp (Lie.targetMapLinear_injective (p.chevalleyIso M).groupIso.inv K)

theorem pinnedLieMatrix_derivative (j : p.rootIndex) :
    pinnedLieMatrix M (Lie.targetMapLinear (p.chevalleyRootParametrization M j).hom K
      (VectorGroup.standardEpsilon K)) = E.eF j := by
  let e := (p.chevalleyIso M).groupIso
  change M.lieMat K (Lie.targetMapLinear e.inv K
    (Lie.targetMapLinear (M.u j ≫ e.hom) K (VectorGroup.standardEpsilon K))) = _
  rw [← LinearMap.comp_apply (Lie.targetMapLinear e.inv K), ← Lie.targetMapLinear_comp,
    Category.assoc, Iso.hom_inv_id,
    Category.comp_id, targetMapLinear_u_standardEpsilon, M.lieMat_rootLie]

/-- On every root line a nonzero vector has matrix a nonzero scalar
multiple of the first divided power. -/
theorem pinnedLieMatrix_root (j : p.rootIndex) (v : Additive (lieKernel G K))
    (hv : v ∈ weightSpace p.inclusion (p.rootDatum.root j)) (hne : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ pinnedLieMatrix M v = c • E.eF (F := K) j := by
  let a := p.chevalleyRootParametrization M j
  let X := Lie.targetMapLinear a.hom K (VectorGroup.standardEpsilon K)
  have hX : X ∈ weightSpace p.inclusion (p.rootDatum.root j) := by
    have h := LinkedRoots.tangent_mem a.torus_equivariant
    rw [gaEpsilon_eq_standardEpsilon] at h
    exact h
  have hneX : X ≠ 0 := by
    let : Mono a.hom.hom.hom := a.represents.1
    exact (map_ne_zero_iff _ (Lie.targetMapLinear_injective a.hom K)).mpr
      (VectorGroup.standardEpsilon_ne_zero K)
  let Y : weightSpace p.inclusion (p.rootDatum.root j) := ⟨X, hX⟩
  have hdim := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum j
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' Y
    (fun h => hneX (congrArg Subtype.val h))).mp hdim ⟨v, hv⟩
  have hcv : c • X = v := congrArg Subtype.val hc
  refine ⟨c, fun h => hne (by rw [← hcv, h, zero_smul]), ?_⟩
  rw [← hcv, map_smul, show pinnedLieMatrix M X = _ from pinnedLieMatrix_derivative M j]

theorem pinnedLieMatrix_adjoint (g : Lie.AffinePoints G K) (v : Additive (lieKernel G K)) :
    pinnedLieMatrix M (adjoint G K g v) =
      (modelMatrix M g).val * pinnedLieMatrix M v * ((modelMatrix M g)⁻¹).val := by
  unfold pinnedLieMatrix modelMatrix
  rw [LinearMap.comp_apply, targetMapLinear_adjoint, M.lieMat_adjoint, Category.assoc]
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing

theorem pinnedLieMatrix_lie [LocallyOfFiniteType G.X.hom] (v w : Additive (lieKernel G K)) :
    pinnedLieMatrix M ⁅v, w⁆ =
      pinnedLieMatrix M v * pinnedLieMatrix M w - pinnedLieMatrix M w * pinnedLieMatrix M v := by
  let m := (GeneralLinear.DualNumber.pointKernelLieEquiv
    (n := Fin E.n) (R := CommRingCat.of K) (A := K)).symm.toLieHom.comp
      ((Lie.targetMapLieHom M.i K).comp (Lie.targetMapLieHom (p.chevalleyIso M).groupIso.inv K))
  change m ⁅v, w⁆ = m v * m w - m w * m v
  rw [LieHom.map_lie, Ring.lie_def]

/-- The torus acts diagonally on every test algebra, including the dual numbers. -/
theorem pinnedTorus_matrix (A : Type u) [CommRing A] [Algebra K A]
    (h : Lie.AffinePoints p.torus.toGrp A) :
    (GeneralLinear.affinePointsEquiv (Fin E.n) (CommRingCat.of K) (CommAlgCat.of K A)
      ((h ≫ p.inclusion.hom.hom) ≫ (p.chevalleyIso M).groupIso.inv.hom.hom ≫ M.i.hom.hom)).val =
      Matrix.diagonal (fun a => (Lie.characterValue (E.wt a) h : A)) := by
  let τ := (p.chevalleyIso M).torusIso
  let ψ := (p.chevalleyIso M).groupIso
  have hinv := torusTransport_inverse_square τ ψ (p.chevalleyIso_square M)
  have hcomp : p.inclusion ≫ ψ.inv ≫ M.i =
      CommGroupScheme.groupHom τ.inv ≫ E.torusToGL K := by
    rw [← Category.assoc, hinv, Category.assoc, M.t_comp]
  have he : (h ≫ p.inclusion.hom.hom) ≫ ψ.inv.hom.hom ≫ M.i.hom.hom =
      (h ≫ (CommGroupScheme.groupHom τ.inv).hom.hom) ≫ (E.torusToGL K).hom.hom := by
    simp only [Category.assoc, ← Grp.comp_hom_hom]
    rw [hcomp]
  rw [he, E.affinePointsEquiv_torusToGL, coe_torusHom]
  apply congrArg Matrix.diagonal
  funext a
  have hv := characterValue_charOf A (E.wt a)
    (h ≫ (CommGroupScheme.groupHom τ.inv).hom.hom)
  rw [← Lie.characterValue_comp, ← characterLattice.congr_apply, chevalleyIso_charOf p M] at hv
  exact congrArg Units.val hv.symm

theorem modelMatrix_torus (h : Lie.AffinePoints p.torus.toGrp K) :
    (modelMatrix M (h ≫ p.inclusion.hom.hom)).val =
      Matrix.diagonal (fun a => (Lie.characterValue (E.wt a) h : K)) :=
  pinnedTorus_matrix M K h

theorem pinnedLieMatrix_toral (ξ : lieKernel p.torus.toGrp K) :
    pinnedLieMatrix M (toralVector p ξ) =
      Matrix.diagonal (fun a => (Lie.characterValue (E.wt a) ξ.val : DualNumber K).snd) := by
  rw [pinnedLieMatrix, LinearMap.comp_apply, M.lieMat_apply]
  change GeneralLinear.DualNumber.coefficients (GeneralLinear.affinePointsEquiv
    (Fin E.n) (CommRingCat.of K) (CommAlgCat.of K (DualNumber K))
    (((ξ.val ≫ p.inclusion.hom.hom) ≫ (p.chevalleyIso M).groupIso.inv.hom.hom) ≫
      M.i.hom.hom)) = _
  rw [Category.assoc (ξ.val ≫ p.inclusion.hom.hom)]
  ext a b
  simp only [GeneralLinear.DualNumber.coefficients, Matrix.of_apply,
    pinnedTorus_matrix M, Matrix.diagonal_apply]
  split_ifs <;> rfl

theorem pinnedLieMatrix_toral_coords (L : LeviCoordinates p D R)
    (Y : ToralPoint D K) (ξ : lieKernel p.torus.toGrp K) (hξ : IsToralTangent ξ (L.coordinates Y)) :
    pinnedLieMatrix M (toralVector p ξ) =
      Matrix.diagonal (fun a => Y (L.weight.symm (E.wt a))) := by
  rw [pinnedLieMatrix_toral]
  apply congrArg Matrix.diagonal
  funext a
  have h := L.coordinates_apply Y (L.weight.symm (E.wt a))
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h]
  exact (hξ (E.wt a)).symm

end Facet
end Langlands.Endoscopy.Weighted
