import Langlands.Endoscopy.Weighted.UnramifiedPairDefect
import Langlands.Endoscopy.Weighted.UnramifiedCosetCount

/-! # A common toral target for the unramified pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
local notation "L" => inertiaFixedField F
local notation "K" => SeparableClosure F
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
private local instance affine : IsAffineHom (M₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F (L))))

/-- An unramified diagonalization at a finite stage gives the same Lie target
as any diagonalizer over the inertia fixed field with the same coordinates. -/
theorem LocalLevi.FiniteDiagonalization.same_target {x y : Space C.M}
    (hy : C.FiniteDiagonalization y Z) {g : rationalPoints M₀}
    (hg : C.Diagonalizes x Z (towerPoint K C.M g)) :
    ∃ d : rationalPoints M₀, d • RationalLie.extend (L) y = g • RationalLie.extend (L) x := by
  obtain ⟨P, -, f, hf⟩ := hy
  let a := C.M.affinePointMap (CommAlgCat.ofHom (IntermediateField.inclusion P.le_inertia))
    (baseChangeCoeffEquiv F P.K C.M f)
  let d := (baseChangeCoeffEquiv F (L) C.M).symm a
  have he : towerPoint K C.M d = towerPoint K C.M f := by
    unfold d
    rw [towerPoint_val, towerPoint_val, MulEquiv.apply_symm_apply]
    unfold a
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
    rfl
  refine ⟨d, ?_⟩
  apply Lie.lieKernelMapLinear_base_injective (L) K M₀
  apply (Lie.kernelBaseChangeLinearEquiv F (L) C.M K).injective
  change Lie.kernelBaseChangeLinearEquiv F (L) C.M K
    (GeometricLie.extend K M₀ (d • RationalLie.extend (L) y)).val =
    Lie.kernelBaseChangeLinearEquiv F (L) C.M K
    (GeometricLie.extend K M₀ (g • RationalLie.extend (L) x)).val
  rw [towerPoint_smul, towerPoint_smul, he]
  exact (LocalLevi.diagonalizes_iff.mp hf).trans (LocalLevi.diagonalizes_iff.mp hg).symm

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem baseEndpoint_geometric (b : RegularParameter π ρ S) (c : LeviClasses (U.y b)) :
    GeometricConjugate (U.y b) (U.baseEndpoint b c) :=
  ⟨_, (GeometricLie.extend_endpoint K C.M (U.y b) ((U.orbit b).A.repr c)).symm⟩

theorem baseEndpoint_distinguished (b : RegularParameter π ρ S) :
    ∃ m : rationalPoints C.M, m • U.y b = U.baseEndpoint b (U.distinguished b) := by
  let t : Transporter (Points K C.M) (GeometricLie.extend K C.M (U.y b)) :=
    ⟨1, by rw [one_smul]; exact (GeometricLie.extend K C.M (U.y b)).property⟩
  have ht : GeometricLie.endpoint K C.M (U.y b) t = U.y b := by
    apply (fixedEquiv K C.M).injective
    apply Subtype.ext
    exact (GeometricLie.extend_endpoint K C.M (U.y b) t).trans (one_smul _ _)
  obtain ⟨m, hm⟩ := (rationalClass_eq_iff K C.M (U.y b) ((U.orbit b).A.repr (U.distinguished b)) t).mp
    ((U.orbit b).A.class_repr (U.distinguished b))
  exact ⟨m, ht ▸ hm⟩

/-- The pinned diagonalizer and choices for every class, all with the same
integral target. At the distinguished class the defects agree exactly. -/
structure PairPositions (A : C.ToralModel) (b : RegularParameter π ρ S)
    (Z : ToralPoint D (SeparableClosure F)) (i : D.I) where
  g : rationalPoints M₀
  z : RegularCartan C.P.toSplitPinning
  a : C.P.toSplitPinning.rootIndex
  regular : ToralRegular Z
  diag : C.Diagonalizes (U.y b) Z (towerPoint K C.M g)
  integral : g • RationalLie.extend (L) (U.y b) ∈ unramifiedLattice A.levi
  coordinates : z.x = C.L.coordinates Z
  exceptional : C.PositiveException z (Z (D.datum.root i)) a
  defect : ∀ σ : Gal(K/F), (C.exceptionalFactor a (z.value a) σ)⁻¹ *
    (towerPoint K C.M g * (σ • towerPoint K C.M g)⁻¹) ∈ modelPoints A.levi
  change : LeviClasses (U.y b) → rationalPoints M₀
  same : ∀ c, change c • RationalLie.extend (L) (U.baseEndpoint b c) =
    g • RationalLie.extend (L) (U.y b)
  origin : ∀ σ, positionDefect (change (U.distinguished b)) σ = positionDefect g σ

theorem pairPositions_nonempty {A : C.ToralModel} (hr : ToralRegular Z)
    (hd : A.PairDiagonalization (U.y b) Z i) : Nonempty (U.PairPositions A b Z i) := by
  have hdiag (c : LeviClasses (U.y b)) := hd.finite hr (U.baseEndpoint_geometric b c)
  obtain ⟨g, z, a, hg, ht, he, ha, hf⟩ := hd
  have aux (c : LeviClasses (U.y b)) : ∃ d : rationalPoints M₀,
      d • RationalLie.extend (L) (U.baseEndpoint b c) = g • RationalLie.extend (L) (U.y b) ∧
      (c = U.distinguished b → ∀ σ, positionDefect d σ = positionDefect g σ) := by
    by_cases h : c = U.distinguished b
    · subst c
      obtain ⟨m, hm⟩ := U.baseEndpoint_distinguished b
      refine ⟨g * (rationalExtend F (L) C.M m)⁻¹, ?_, fun _ σ => ?_⟩
      · rw [← hm, extend_action, mul_smul, inv_smul_smul]
      · rw [positionDefect, positionDefect, map_mul, map_inv, rationalConjugate_rationalExtend]
        group
    · obtain ⟨d, h'⟩ := (hdiag c).same_target hg
      exact ⟨d, h', fun h'' => (h h'').elim⟩
  choose d hs ho using aux
  exact ⟨⟨g, z, a, hr, hg, ht, he, ha, hf, d, hs, ho _ rfl⟩⟩

namespace PairPositions
variable {U} {A : C.ToralModel} (P : U.PairPositions A b Z i)

def target : Space M₀ := P.g • RationalLie.extend (L) (U.y b)

def offset (c : LeviClasses (U.y b)) (σ : (L) ≃ₐ[F] (L)) : rationalPoints M₀ :=
  positionDefect (P.change c) σ * (positionDefect P.g σ)⁻¹

theorem offset_origin (σ : (L) ≃ₐ[F] (L)) : P.offset (U.distinguished b) σ = 1 := by
  rw [offset, P.origin, mul_inv_cancel]

local notation "j₀" => _root_.CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F)))
  C.P.inclusion

theorem mem_torus_iff (r : rationalPoints M₀) :
    r ∈ (rationalPoints.map (j₀)).range ↔ r • P.target = P.target := by
  rw [← mem_stabilizer_iff, stabilizer_eq_elementCentralizer, target, ← (P.diag.centralizer P.regular).2]
  rw [SubgroupFunctor.mem_range, MonoidHom.mem_range]
  rfl

theorem offset_mem (c : LeviClasses (U.y b)) (σ : (L) ≃ₐ[F] (L)) :
    P.offset c σ ∈ (rationalPoints.map (j₀)).range := by
  have hs := congrArg (Lie.baseChangeGaloisEquiv F (L) C.M σ) (P.same c)
  rw [conjugate_smul, conjugate_smul, RationalLie.conjugate_extend, RationalLie.conjugate_extend] at hs
  rw [P.mem_torus_iff, offset, positionDefect, positionDefect, target, mul_smul, mul_inv_rev,
    inv_inv, mul_smul, mul_smul, inv_smul_smul, ← hs, inv_smul_smul, P.same]

theorem translation_mem {c : LeviClasses (U.y b)} (R : U.StabilizerTorus b c) (l : R.Parameters) :
    transportedTranslations (rationalExtend F (L) C.M) (P.change c) R.translations l ∈
      (rationalPoints.map (j₀)).range := by
  have hs : R.translations l ∈ stabilizer (rationalPoints C.M) (U.baseEndpoint b c) := by
    rw [stabilizer_eq_elementCentralizer, baseEndpoint, ← R.centralizes.2]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  rw [P.mem_torus_iff, target, ← P.same c]
  change (P.change c * rationalExtend F (L) C.M (R.translations l) * (P.change c)⁻¹) • _ = _
  rw [mul_smul, inv_smul_smul, mul_smul, ← extend_action, mem_stabilizer_iff.mp hs]

def positions (c : LeviClasses (U.y b)) : Set (rationalPoints M₀) :=
  fixedPositions A.levi P.target (positionDefect (P.change c))

theorem support (h : U.Normalized) (c : LeviClasses (U.y b)) :
    c ∈ U.baseSupport h b ↔ (P.positions c).Nonempty := by
  rw [U.mem_baseSupport_iff_fixedPositions h b c A (P.change c), P.same c]
  rfl

theorem count {I : Type*} (h : U.Normalized) (c : LeviClasses (U.y b)) (R : U.StabilizerTorus b c)
    {x : I → rationalPoints M₀}
    (hx : CosetRepresentatives (transportedTranslations (rationalExtend F (L) C.M) (P.change c)
      R.translations) A.levi.baseChangeUnramified.integralPoints (P.positions c) x) :
    U.baseCosetCount h b c = (ENat.card I : ℝ≥0∞) := by
  apply U.baseCosetCount_eq_card_fixedPositions h b c A (P.change c) R (x := x)
  rw [P.same c]
  exact hx

end PairPositions
end LocalLieFamily
end Langlands.Endoscopy.Weighted
