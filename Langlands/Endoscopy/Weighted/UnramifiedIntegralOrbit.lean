import Langlands.Endoscopy.Weighted.PairPositions
import Langlands.Endoscopy.Weighted.IntegralLeviOrbit
import Langlands.GroupScheme.Rational.TensorTorusPoints

/-! # Integral transitivity over the maximal unramified extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "L" => inertiaFixedField F

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G)
local notation "G₀" => baseChanged F (L) G
local notation "U" => M.baseChangeUnramified.integralPoints
local notation "ι" => rationalExtend F (L) G
private local instance affine : IsAffineHom (G₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (L))))

variable (y : Space G)

/-- All integral rational members of this geometric class are conjugate to the
integral base point by units over the maximal unramified extension. -/
structure UnramifiedIntegralOrbit : Prop where
  integral : y ∈ lattice M
  transitive : ∀ x ∈ lattice M, GeometricConjugate y x →
    ∃ k ∈ U, k • extend (L) y = extend (L) x

variable {M y} {x : Space G}

/-- A transporter to the distinguished point whose Galois defects are integral. -/
structure IntegralTransport (M : IntegralModel ↥𝒪[F] F G) (y x : Space G)
    (d : rationalPoints G₀) : Prop where
  action : d • extend (L) x = extend (L) y
  defect : ∀ σ, positionDefect d σ ∈ M.baseChangeUnramified.integralPoints

theorem UnramifiedIntegralOrbit.transport (ho : UnramifiedIntegralOrbit M y)
    (hx : GeometricConjugate y x) {g : rationalPoints G} (hg : g⁻¹ • x ∈ lattice M) :
    ∃ d, IntegralTransport M y x d := by
  obtain ⟨a, ha⟩ := hx
  have he : GeometricConjugate y (g⁻¹ • x) := by
    unfold GeometricConjugate
    rw [GeometricLie.extend_smul, ← ha, ← mul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨k, hk, ht⟩ := ho.transitive _ hg he
  rw [extend_action, map_inv] at ht
  refine ⟨k⁻¹ * (ι g)⁻¹, ?_, fun σ => ?_⟩
  · rw [mul_smul, ← ht, inv_smul_smul]
  · rw [positionDefect, map_mul, map_inv, map_inv, rationalConjugate_rationalExtend,
      mul_inv_rev, inv_inv, inv_inv, mul_assoc, inv_mul_cancel_left]
    exact (U).mul_mem ((U).inv_mem hk)
      ((M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ _).mpr hk)

theorem IntegralTransport.stabilizes {d : rationalPoints G₀} (hd : IntegralTransport M y x d)
    (σ : Gal((L)/F)) : positionDefect d σ ∈ stabilizer (rationalPoints G₀) (extend (L) y) := by
  have ht := congrArg (Lie.baseChangeGaloisEquiv F (L) G σ) hd.action
  rw [conjugate_smul, conjugate_extend, conjugate_extend] at ht
  rw [mem_stabilizer_iff, positionDefect, mul_smul, ← ht, inv_smul_smul, hd.action, ht]

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ G)
local notation "T₀" => baseChanged F (L) T.toGrp
local notation "j₀" => rationalPoints.map (_root_.CategoryTheory.Functor.map (GroupScheme.baseChange (baseMap F (L))) j)

/-- The subgroup of unramified torus points acting by integral elements. -/
def torusUnits (M : IntegralModel ↥𝒪[F] F G) : Subgroup (rationalPoints T₀) :=
  M.baseChangeUnramified.integralPoints.comap (j₀)

/-- Torus elements whose classes modulo `J` are Galois fixed. -/
def torusFixedPositions (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (J : Subgroup (rationalPoints (baseChanged F (L) T.toGrp))) :
    Set (rationalPoints (baseChanged F (L) T.toGrp)) :=
  {t | ∀ σ : Gal((L)/F), t⁻¹ * rationalConjugate F (L) T.toGrp σ t ∈ J}

variable [LocallyOfFiniteType G.X.hom] [IsAffine T.X.left]
    (hj : (Lie.elementCentralizer G y.toMul).IsRepresentedBy j)
include hj in
theorem unramified_stabilizer :
    stabilizer (rationalPoints G₀) (extend (L) y) = (j₀).range := by
  have hr := Lie.elementCentralizer_isRepresentedBy_baseChange (K := L) y.toMul j hj
  rw [stabilizer_eq_elementCentralizer]
  exact congrArg (fun S => SubgroupFunctor.carrier S (Over.mk (𝟙 _))) hr.2.symm

include hj in
theorem IntegralTransport.torus_test {d : rationalPoints G₀} (hd : IntegralTransport M y x d)
    (t : rationalPoints T₀) (σ : Gal((L)/F)) :
    (j₀ t)⁻¹ * positionDefect d σ * rationalConjugate F (L) G σ (j₀ t) ∈ U ↔
      t⁻¹ * rationalConjugate F (L) T.toGrp σ t ∈ torusUnits j M := by
  have he := hd.stabilizes σ
  rw [unramified_stabilizer j hj] at he
  have hc : Commute (j₀ t)⁻¹ (positionDefect d σ) := by
    obtain ⟨a, ha⟩ := he
    let S := (CommGroupScheme.baseChange (algebraBaseMap F (L))).obj T
    have hc' (b c : Over.mk (𝟙 _) ⟶ S.X) : Commute b c := Commute.all _ _
    rw [← ha, ← map_inv]
    exact (hc' t⁻¹ a).map (j₀)
  rw [hc.eq, mul_assoc, Subgroup.mul_mem_cancel_left _ (hd.defect σ), torusUnits,
    Subgroup.mem_comap, map_mul, map_inv, TensorTorusPoints.rationalConjugate_map]

include hj in
theorem UnramifiedIntegralOrbit.fixed_iff (ho : UnramifiedIntegralOrbit M y)
    (hM : IsReductive M.group) (hx : GeometricConjugate y x) {d : rationalPoints G₀}
    (hd : IntegralTransport M y x d) (w : rationalPoints G₀) :
    w ∈ fixedPositions M (d • extend (L) x) (positionDefect d) ↔
      ∃ t ∈ torusFixedPositions T (torusUnits j M), ∃ k ∈ U, w = j₀ t * k := by
  constructor
  · intro hw
    obtain ⟨g, hg, k, hk, rfl⟩ := (mem_fixedPositions_iff M hM x d _).mp hw
    have he : GeometricConjugate y (g⁻¹ • x) := by
      obtain ⟨a, ha⟩ := hx
      unfold GeometricConjugate
      rw [GeometricLie.extend_smul, ← ha, ← mul_smul]
      exact ⟨_, rfl⟩
    obtain ⟨a, ha, ht⟩ := ho.transitive _ hg he
    have hs : d * ι g * a ∈ (j₀).range := by
      rw [← unramified_stabilizer j hj, mem_stabilizer_iff, mul_smul, ht, extend_action,
        map_inv, mul_smul, smul_inv_smul, hd.action]
    obtain ⟨t, hrepr⟩ := hs
    refine ⟨t, ?_, a⁻¹ * k, (U).mul_mem ((U).inv_mem ha) hk, by rw [hrepr, mul_assoc _ a, mul_inv_cancel_left]⟩
    have hmem : j₀ t ∈ fixedPositions M (d • extend (L) x) (positionDefect d) :=
      (mem_fixedPositions_iff M hM x d _).mpr ⟨g, hg, a, ha, hrepr⟩
    exact fun σ => (hd.torus_test j hj t σ).mp (hmem.2 σ)
  · rintro ⟨t, ht, k, hk, rfl⟩
    have hmem : j₀ t ∈ fixedPositions M (d • extend (L) x) (positionDefect d) := by
      refine ⟨?_, fun σ => (hd.torus_test j hj t σ).mpr (ht σ)⟩
      have hs : j₀ t ∈ stabilizer (rationalPoints G₀) (extend (L) y) := by
        rw [unramified_stabilizer j hj]
        exact ⟨t, rfl⟩
      rw [hd.action, mem_stabilizer_iff.mp (Subgroup.inv_mem _ hs)]
      exact (extend_mem_unramifiedLattice_iff M y).mpr ho.integral
    obtain ⟨g, hg, a, ha, he⟩ := (mem_fixedPositions_iff M hM x d _).mp hmem
    exact (mem_fixedPositions_iff M hM x d _).mpr
      ⟨g, hg, a * k, (U).mul_mem ha hk, by rw [he, mul_assoc]⟩

end RationalLie
end Langlands.Endoscopy.Weighted
