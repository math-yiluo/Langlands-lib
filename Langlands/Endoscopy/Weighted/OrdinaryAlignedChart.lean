import Langlands.Endoscopy.Weighted.OrdinaryCoverAlignment
import Langlands.Endoscopy.Weighted.OrdinaryChart
import Langlands.Endoscopy.Weighted.ScalarChartPoints
import Langlands.Endoscopy.Weighted.DiagramWeylChangeIdentities
import Langlands.Endoscopy.Weighted.ToralChartVector

/-! # Centralizer charts compatible with a lifted correction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie Ngo
open Nonstandard LocalGalois.Separable KostantTransition
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

open LocalDuality TransferFactor

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}

variable {K : Type u} [Field K] [Algebra F K] (φ : SeparableClosure F ≃ₐ[F] K)
    (a : AlgebraicFundamentalGroup.Choice F C.M) [IsAffineHom a.cover.X.hom]
    [LocallyOfFiniteType a.cover.X.hom] (d : GaloisPinningData F K a.cover)

local notation "Ω" => SeparableClosure F
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)
local notation "P" => d.toSplitPinning
local notation "πK" => coverPoints F K a
local notation "πΩ" => coverPoints F (SeparableClosure F) a

open Representation DiagramWeylChange GroupScheme.TorusPointsTensorGalois
variable {U φ a d} (R : U.CoverCorrection a b Z)

omit [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
/-- Use the diagonalizer of the correction also for the rational centralizer chart. -/
theorem CoverCorrection.chart (hw : WeylUnitCentralizerStatement _ C.P.toSplitPinning)
    (hx : toralOrbit S Z = b.val) : ∃ D : U.OrdinaryChart b Z, D.g = πΩ R.g := by
  obtain ⟨z, hz, hu, _, -, -, -, -, g, hg, -⟩ := U.represents b Z hx
  have hd : C.Diagonalizes (U.y b) Z g := ⟨z.ξ, hz ▸ z.tangent, hg⟩
  have he := (LocalLevi.diagonalizes_iff.mp R.diagonalizes).trans
    ((LocalLevi.diagonalizes_iff.mp hd).symm.trans hg)
  have hf := full_of_pinning C.P hw C.weylM z.ξ z.x z.tangent hu
  rw [← he] at hf
  obtain ⟨⟨T, j, hm, hj⟩, hc⟩ := toralConjugation C.M C.P.torus C.P.inclusion
    (U.y b) (πΩ R.g) C.P.isMaximalTorus hf
  obtain ⟨c, hconj, -⟩ := hc T j hj
  obtain ⟨d', hd', -⟩ := (torusDuality F Ω T hm.1).1.2.2.1
  have : IsClosedImmersion j.hom.hom.left := hm.2.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  exact ⟨⟨hx, T, j, hj, hm, πΩ R.g, z, hz, he, c, hconj, d', hd'⟩, rfl⟩

namespace CoverAlignment
variable (L : U.CoverAlignment φ a d) (A : U.OrdinaryChart b Z)

/-- The cocharacter in the centralizer labelled by a root of the cover. -/
def chartCoroot (i : d.rootIndex) : cocharacterLattice (baseChanged F Ω A.T) :=
  A.cocharacters (D.datum.coroot (C.L.index (L.M.e i)))

open private map_point from Langlands.Endoscopy.Weighted.OrdinaryCoverAlignment

private theorem conjugate_comp {G : Type*} [Group G] (x y z : G) :
    x⁻¹ * y * z * (x⁻¹ * y)⁻¹ = x⁻¹ * (y * z * y⁻¹) * x := by group

/-- A projected coroot is the value of the chart cocharacter, transported back
from the coefficient field of the model. -/
theorem projected (hg : A.g = πΩ R.g) (i : d.rootIndex) (t : Kˣ) :
    πK (L.frame R * Splitting.embed d (Splitting.corootValue P i t) * (L.frame R)⁻¹) =
      Lie.affineMap C.M φ.toAlgHom (ScalarPoints.atUnit F Ω A.T (L.chartCoroot A i)
        (Units.map φ.symm.toRingEquiv.toMonoidHom t) ≫ A.j.hom.hom) := by
  let u := Units.map φ.symm.toRingEquiv.toMonoidHom t
  have hc := (conjugatesTori_symm A.conj).atUnit (C.P.rootDatum.coroot (L.M.e i)) u
  have he := L.points (rationalPoints.map (P).inclusion (Splitting.corootValue P i t))
  rw [L.M.coroot] at he
  have he := (congrArg (Lie.affineMap C.M φ.toAlgHom)
    (Lie.affineBaseChangeEquiv_target F Ω C.P.inclusion (cartanCoroot C.P.toSplitPinning (L.M.e i) u)).symm).trans he
  change Lie.affineMap C.M φ.toAlgHom
    (ScalarPoints.atUnit F Ω C.P.torus (C.P.rootDatum.coroot (L.M.e i)) u ≫ C.P.inclusion.hom.hom) =
    πK (L.m * Splitting.embed d (Splitting.corootValue P i t) * L.m⁻¹) at he
  rw [chartCoroot, A.coroot]
  change _ = Lie.affineMap C.M φ.toAlgHom (ScalarPoints.atUnit F Ω A.T
    (cocharacterLattice.congr A.c.symm (C.P.rootDatum.coroot (L.M.e i))) u ≫ A.j.hom.hom)
  rw [hc, hg, inv_inv, frame, conjugate_comp]
  conv_rhs => rw [map_mul, map_mul, he, map_inv]
  rw [map_mul, map_mul, map_inv, map_point]

section Descent
variable {E : Type u} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    {M : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Evaluation after extending scalars and returning along a field isomorphism. -/
theorem mapped_atUnit (j : T.toGrp ⟶ M) (s : E ≃ₐ[F] K) (hs : ∀ y : K, s (algebraMap K E y) = y)
    (ν : cocharacterLattice (baseChanged F K T)) (nuE : cocharacterLattice (baseChanged F E T))
    (hnuE : cocharacterLattice.towerExtension F K E T ν = nuE) (t : Kˣ) :
    Lie.affineMap M s.toAlgHom (ScalarPoints.atUnit F E T nuE
      (Units.map s.symm.toRingEquiv.toMonoidHom t) ≫ j.hom.hom) =
      ScalarPoints.atUnit F K T ν t ≫ j.hom.hom := by
  subst nuE
  have hu : Units.map s.symm.toRingEquiv.toMonoidHom t =
      Units.map (algebraMap K E).toMonoidHom t := Units.ext (s.symm_apply_eq.mpr (hs t).symm)
  rw [hu, ScalarPoints.extend_atUnit]
  have hj (x : Points K T.toGrp) : GaloisPoint.relativeExtend F K E T.toGrp x ≫ j.hom.hom =
      Lie.affineMap M (IsScalarTower.toAlgHom F K E) (x ≫ j.hom.hom) := Category.assoc _ _ _
  rw [hj, ← Lie.affineMap_comp, show s.toAlgHom.comp (IsScalarTower.toAlgHom F K E) = AlgHom.id F K
    from AlgHom.ext hs, Lie.affineMap_id]
end Descent

end CoverAlignment
end LocalLieFamily
end Langlands.Endoscopy.Weighted
