import Langlands.Endoscopy.Weighted.SplitCentralizerTransport
import Langlands.GroupScheme.UnramifiedIntegralCosetDescent
import Langlands.GroupScheme.IntegralModel.UnramifiedTorusFiniteSplitting
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization

/-! # A single unramified diagonalizer for the integral orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GroupScheme.GaloisPointComparison Langlands.LocalGalois.Separable GeometricLie RationalLie
open PrimeDescent ClassFieldTheory.Local UnramifiedUnitLangProof
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

attribute [local instance] actualDescentPointTop descentPointGroup
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F
local notation "Ω" => SeparableClosure F

namespace GeometricLie
variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Pass through an arbitrarily prescribed finite unramified stage when
choosing a finite unramified field of definition of a point. -/
theorem towerPoint_finite [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (P : UnramifiedStage F) (g : rationalPoints (baseChanged F (L) G)) :
    ∃ Q : UnramifiedStage F, P.K ≤ Q.K ∧ ∃ a : rationalPoints (baseChanged F Q.K G),
      towerPoint Ω G a = towerPoint Ω G g := by
  obtain ⟨E, hfin, hgal, hE, b, hb⟩ := GaloisPoint.exists_finiteUnramified_definition G
    (baseChangeCoeffEquiv F (L) G g)
  let Q : UnramifiedStage F :=
    { K := P.K ⊔ E
      unramified := (finiteUnramifiedMaximality F _).mp (sup_le P.le_inertia hE) }
  have h : E ≤ Q.K := le_sup_right
  let a := G.affinePointMap (CommAlgCat.ofHom (IntermediateField.inclusion h)) b
  refine ⟨Q, le_sup_left, (baseChangeCoeffEquiv F Q.K G).symm a, ?_⟩
  rw [towerPoint_val, towerPoint_val, MulEquiv.apply_symm_apply, ← hb]
  unfold a
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← MonoidHom.comp_apply,
    ← affinePointMap_comp]
  rfl

end GeometricLie

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    {x y : Space C.M}
local notation "M₀" => baseChanged F (L) C.M
private local instance affine {K : Type u} [Field K] [Algebra F K] :
    IsAffineHom (baseChanged F K C.M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F K)))

variable (A : C.ToralModel)

section Splitting
open Langlands.LocalGalois IntegralModel IntegralModel.UnramifiedTorusSplitting
attribute [local instance] unramifiedTorusSplittingNormedField unramifiedTorusSplittingUltrametric
  unramifiedTorusSplittingComplete unramifiedTorusSplittingHasExtension
  unramifiedTorusSplittingIntegerAlgebra

include A in
/-- The pinned torus splits generically at a finite unramified stage. -/
theorem exists_splitting_stage : ∃ P : UnramifiedStage F,
    IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F P.K)).obj C.P.torus.toGrp) := by
  obtain ⟨E, hfin, hgal, -, hunr, hs⟩ :=
    exists_finiteUnramified_isSplitTorus F A.relative.commGroupScheme A.relative
  have : IsScalarTower ↥𝒪[F] (extensionIntegers F E) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨⟨E, hunr⟩, ?_⟩
  exact IsSplitTorus.of_iso (A.torus.baseChangeGenericIso (extensionIntegers F E) E).symm
    (hs.baseChange (Spec.algebraMap (extensionIntegers F E) E))

end Splitting

include A in
/-- A point diagonalizing over the maximal unramified field is already
defined over a finite unramified stage splitting the pinned torus. -/
theorem finiteDiagonalization {g : rationalPoints M₀}
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g)) : C.FiniteDiagonalization x Z := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨P, hs⟩ := A.exists_splitting_stage
  obtain ⟨Q, h, a, ha⟩ := towerPoint_finite P g
  refine ⟨Q, WeilProductRestriction.isSplitTorus_of_le h hs, a, ?_⟩
  rwa [ha]

/-- A diagonalizer over the inertia fixed field with integral target
and integral Galois defects. -/
def UnramifiedDiagonalization (x : Space C.M) (Z : ToralPoint D Ω) : Prop :=
  ∃ g : rationalPoints M₀, C.Diagonalizes x Z (towerPoint Ω C.M g) ∧
    g • RationalLie.extend (L) x ∈ unramifiedLattice A.levi ∧
    ∀ σ : (L) ≃ₐ[F] (L), g * (rationalConjugate F (L) C.M σ g)⁻¹ ∈
      A.levi.baseChangeUnramified.integralPoints

/-- The one diagonalizer controls every integral representative. -/
theorem integralOrbit_of_unramified (hr : ToralRegular Z)
    (hu : FML.ord F (lieDiscriminant F x) = 0) (h : A.UnramifiedDiagonalization x Z) :
    IntegralOrbit A.levi x := by
  obtain ⟨g, hg, hz, hd⟩ := h
  exact A.integralOrbit_of_finite hr hu hg hz hd fun _ hy _ =>
    (A.finiteDiagonalization hg).of_geometric hr hy

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
