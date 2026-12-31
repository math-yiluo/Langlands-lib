import Langlands.Endoscopy.Weighted.LocalAmbientOrbits
import Langlands.Endoscopy.Weighted.CompletedStableOrbit
import Langlands.Endoscopy.Weighted.CompletedOrbitChart
import Langlands.GroupScheme.Rational.TensorTorusPoints

/-! # Completed transporters for the actual local Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open LocalGalois.Separable.UnramifiedCompletion
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] LocalLieFamily.upperAffine

namespace GeometricLie
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "GK" => baseChanged F K G

/-- The two descriptions of a transporter agree by scalar extension of the
adjoint action. -/
theorem upper_smul_iff (x y : RationalLie.Space G) (g : rationalPoints GK) :
    g • RationalLie.extend K x = RationalLie.extend K y ↔
      baseChangeCoeffEquiv F K G g • (extend K G x).val = (extend K G y).val := by
  have hc : Lie.affineBaseChangeEquiv F K G K (AffineWeil.sectionsCoeffEquiv K GK g) =
      baseChangeCoeffEquiv F K G g := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left, baseChangeCoeffEquiv_left]
  let b := Lie.kernelBaseChangeLinearEquiv F K G K
  change adjoint GK K (AffineWeil.sectionsCoeffEquiv K GK g) (b.symm (extend K G x).val) =
    b.symm (extend K G y).val ↔ _
  rw [← b.injective.eq_iff]
  dsimp only [b]
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, hc]
  rfl

theorem mem_upper_orbit_iff (x y : RationalLie.Space G) :
    RationalLie.extend K y ∈ MulAction.orbit (rationalPoints GK) (RationalLie.extend K x) ↔
      y ∈ rationalStableOrbit (extend K G x) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, (upper_smul_iff K x y g).mp hg⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective a
    exact ⟨g, (upper_smul_iff K x y g).mpr ha⟩

/-- Points of a commutative group after extension of scalars. -/
abbrev upperPoints (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((CommGroupScheme.baseChange (baseMap F K)).obj T).X

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)

def upperMap : upperPoints K T →* rationalPoints GK :=
  rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map i)

omit [IsAffineHom G.X.hom] in
theorem upperMap_conjugate (σ : K ≃ₐ[F] K) (z : upperPoints K T) :
    rationalConjugate F K G σ (upperMap K i z) = upperMap K i (rationalConjugate F K T.toGrp σ z) :=
  TensorTorusPoints.rationalConjugate_map F K i σ z

omit [IsAffineHom G.X.hom] in
theorem upperMap_injective (hi : Mono i.hom.hom) : Function.Injective (upperMap K i) := by
  intro x y h
  apply (baseChangeCoeffEquiv F K T.toGrp).injective
  apply (cancel_mono i.hom.hom).mp
  have he := congrArg (baseChangeCoeffEquiv F K G) h
  exact (baseChangeCoeffEquiv_map F K i x).symm.trans
    (he.trans (baseChangeCoeffEquiv_map F K i y))

theorem upperMap_centralizer (x : RationalLie.Space G)
    (hi : (Lie.elementCentralizer G x.toMul).IsRepresentedBy i) (g : rationalPoints GK) :
    g • RationalLie.extend K x = RationalLie.extend K x ↔ g ∈ (upperMap K i).range := by
  rw [upper_smul_iff]
  refine (Lie.mem_elementCentralizer_adjoint_iff G x.toMul (baseChangeCoeffEquiv F K G g)).symm.trans ?_
  rw [← hi.2, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨z, rfl⟩ := (baseChangeCoeffEquiv F K T.toGrp).surjective a
    refine ⟨z, (baseChangeCoeffEquiv F K G).injective ?_⟩
    exact (baseChangeCoeffEquiv_map F K i z).trans ha
  · rintro ⟨z, rfl⟩
    exact ⟨baseChangeCoeffEquiv F K T.toGrp z, (baseChangeCoeffEquiv_map F K i z).symm⟩

end GeometricLie

namespace LocalLieFamily
open GeometricLie
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (b : RegularParameter π ρ S)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ C.G)

/-- Build transport data over any extension giving the prescribed rational
stable class. -/
def transportOfOrbit (K : Type u) [Field K] [Algebra F K]
    (h : LieOrbitRepresentatives (rationalPoints C.G)
      (rationalStableOrbit (extend K C.G (U.ambientBaseVector b))) (U.family.data b).point)
    (hi : (Lie.elementCentralizer C.G (U.ambientBaseVector b).toMul).IsRepresentedBy i) :
    U.CompletedTransport b (upperPoints K T) K where
  base := U.ambientBaseVector b
  embed := upperMap K i
  inj := upperMap_injective K i hi.1
  centralizer := upperMap_centralizer K i _ hi
  transporter c := ((mem_upper_orbit_iff K _ _).mpr (h.mem c)).choose⁻¹
  transport c := by
    rw [inv_inv]
    exact ((mem_upper_orbit_iff K _ _).mpr (h.mem c)).choose_spec
  exhaust y hy := by
    obtain ⟨c, g, hg⟩ := h.covers y ((mem_upper_orbit_iff K _ _).mp hy)
    exact ⟨c, g⁻¹, by rw [inv_inv]; exact hg.symm⟩
  distinct c d g hg := h.separates c d ⟨g, hg⟩

local notation "L" => CompletedField F

theorem completed_representatives : LieOrbitRepresentatives (rationalPoints C.G)
    (rationalStableOrbit (extend L C.G (U.ambientBaseVector b))) (U.family.data b).point := by
  rw [← rationalStableOrbit_completed (SeparableClosure F) _ (U.ambientBase_toral b)]
  exact U.ambientBase_representatives b

/-- Actual transport data with the specified full torus centralizer. -/
def completedTransport (hi : (Lie.elementCentralizer C.G (U.ambientBaseVector b).toMul).IsRepresentedBy i) :
    U.CompletedTransport b (upperPoints L T) L :=
  U.transportOfOrbit b i L (U.completed_representatives b) hi

theorem exists_completedTransport :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (j : A.toGrp ⟶ C.G),
      IsMaximalTorus j ∧ (Lie.elementCentralizer C.G (U.ambientBaseVector b).toMul).IsRepresentedBy j ∧
      ∃ D : U.CompletedTransport b (upperPoints L A) L,
        D.base = U.ambientBaseVector b ∧ D.embed = upperMap L j := by
  obtain ⟨A, j, hm, hj⟩ := U.ambientBase_toral b
  exact ⟨A, j, hm, hj, U.completedTransport b j hj, rfl, rfl⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
