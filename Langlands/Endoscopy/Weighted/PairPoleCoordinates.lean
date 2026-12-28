import Langlands.Endoscopy.Weighted.UnramifiedRootSupport
import Langlands.Endoscopy.Weighted.PairOffsetDescent

/-! # Torus projection and simple-pole coordinates for the exceptional pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M
private local instance affine {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom (baseChanged F E C.M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F E)))
private local instance (priority := high) stageAction
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom] :
    SMul (rationalPoints H) (RationalLie.Space H) :=
  (RationalLie.rationalAdjoint H).toSMul

namespace LocalLevi.ToralModel.PoleTarget
variable {i : C.P.toSplitPinning.rootIndex}
    {x : RationalLie.Space C.M} {g : rationalPoints (baseChanged F (inertiaFixedField F) C.M)}
    (t : A.PoleTarget x Z i (towerPoint (SeparableClosure F) C.M g))
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
local notation "u₊" => A.unramifiedUpper r N
include t

private theorem torus_stage {Q : UnramifiedStage F}
    {d e : rationalPoints (baseChanged F Q.K C.M)} {c : G₀}
    (hd : towerPoint Ω C.M d = towerPoint Ω C.M g)
    (he : towerPoint Ω C.M e = towerPoint Ω C.M c) (hc : c ∈ T₀) :
    e ∈ (rationalPoints.map ((BC Q.K).map C.P.inclusion)).range := by
  have td : A.PoleTarget x Z i (towerPoint Ω C.M d) := hd.symm ▸ t
  have hfix : e • d • RationalLie.extend Q.K x = d • RationalLie.extend Q.K x := by
    apply towerImage_injective Q.K
    rw [← mul_smul, towerImage_smul, towerImage_smul, map_mul, he, hd]
    have h := congrArg (towerImage (L) C.M) ((t.torus_iff c).mp hc)
    rwa [← mul_smul, towerImage_smul, towerImage_smul, map_mul] at h
  rw [← mem_stabilizer_iff, stabilizer_eq_elementCentralizer,
    ← (td.diagonal.centralizer td.regular).2, SubgroupFunctor.mem_range] at hfix
  exact hfix

private theorem projection_one (h : C.Integral) {c : G₀} (hc : c ∈ T₀) (s v : L)
    (hk : (u₊ s)⁻¹ * (c * u₊ v) ∈ K₀) : c ∈ K₀ := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨P, hP, hP'⟩ := UnramifiedStage.exists_containing s v
  obtain ⟨Q, hle, hQ, -, d, e, hd, he⟩ := A.exists_pair_stage P g c
  have td : A.PoleTarget x Z i (towerPoint Ω C.M d) := hd.symm ▸ t
  have htor := t.torus_stage (Q := Q) hd he hc
  obtain ⟨χ, p⟩ := A.exists_toralPoleLine r N hQ h td.diagonal td.root
  let s' : Q.K := ⟨s, hle hP⟩
  let v' : Q.K := ⟨v, hle hP'⟩
  have h₁ : (1 : rationalPoints (baseChanged F Q.K C.M)) ∈
      (rationalPoints.map ((BC Q.K).map C.P.inclusion)).range := Subgroup.one_mem _
  have hmem : (1 * A.upperAt r N hQ.fixing_le s')⁻¹ * (e * A.upperAt r N hQ.fixing_le v') ∈
      (A.levi.baseChangeValued Q.K).integralPoints := by
    rw [one_mul, ← towerPoint_stage_integral_iff, map_mul, map_inv, map_mul,
      upperAt_spec, upperAt_spec, he]
    rw [← towerPoint_mem_modelPoints_iff, map_mul, map_inv, map_mul,
      unramifiedUpper_spec, unramifiedUpper_spec] at hk
    exact hk
  have hi := p.projection h₁ htor s' v' hmem
  rw [inv_one, one_mul, ← towerPoint_stage_integral_iff, he, towerPoint_mem_modelPoints_iff] at hi
  exact hi

/-- The coset modulo integral points determines the torus factor modulo integral points. -/
theorem projection (h : C.Integral) {a b : G₀} (ha : a ∈ T₀) (hb : b ∈ T₀) (s v : L)
    (hk : (a * u₊ s)⁻¹ * (b * u₊ v) ∈ K₀) : a⁻¹ * b ∈ K₀ := by
  apply t.projection_one r N h ((T₀).mul_mem ((T₀).inv_mem ha) hb) s v
  rwa [mul_inv_rev, mul_assoc, ← mul_assoc a⁻¹] at hk

end LocalLevi.ToralModel.PoleTarget

namespace LocalLieFamily.PairPositions
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

/-- Choices of integral root coordinates for the oriented exceptional root. -/
structure PoleCoordinates where
  integral : C.Integral
  maps : KostantRootMaps C.P.toSplitPinning (fun _ => 1)
  lift : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral P.a
  pole : A.PoleTarget (U.y b) Z P.a (towerPoint Ω C.M P.g)

theorem value_eq : (P.z.value P.a : Ω) = Z (D.datum.root (C.L.index P.a).val) := by
  change P.z.x (toralLinear Ω (C.P.toSplitPinning.rootDatum.root P.a)) = _
  rw [P.coordinates, ← C.L.root, C.L.coordinates_apply]

theorem poleCoordinates_nonempty (h : C.Integral)
    (ho : FML.ord F (lieDiscriminant F (U.y b)) = 2)
    (hv : 1 ≤ ν (Z (D.datum.root i))) : Nonempty P.PoleCoordinates := by
  obtain ⟨r⟩ : Nonempty (KostantRootMaps C.P.toSplitPinning (fun _ => 1)) :=
    PinnedOrbit.rootMaps C.weylM (by simp)
  obtain ⟨N⟩ := A.exists_fixedLift h P.a
  refine ⟨⟨h, r, N, P.diag, P.regular, ?_, ho, ?_⟩⟩
  · have hi := (towerImage_unramified_iff A.levi A.reductive.smooth _).mpr P.integral
    rwa [towerImage_smul] at hi
  · rw [← P.value_eq]
    rcases P.exceptional.value with h'|h'
    · rwa [h']
    · rwa [h', AddValuation.map_neg]

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)

def upper (s : L) : G₀ := A.unramifiedUpper D₀.maps D₀.lift s

theorem projection {a a' : G₀} (ha : a ∈ T₀) (ha' : a' ∈ T₀) (s v : L)
    (hk : (a * D₀.upper s)⁻¹ * (a' * D₀.upper v) ∈ K₀) : a⁻¹ * a' ∈ K₀ :=
  D₀.pole.projection D₀.maps D₀.lift D₀.integral ha ha' s v hk

theorem fibre (a : G₀) (s v : L) :
    (a * D₀.upper s)⁻¹ * (a * D₀.upper v) ∈ K₀ ↔ 0 ≤ ν ((v - s : L) : Ω) := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, upper, upper, A.unramifiedUpper_sub,
    A.unramifiedUpper_integral_iff _ _ D₀.integral]

theorem mem_iff (c : LeviClasses (U.y b)) (w : G₀) :
    w ∈ P.positions c ↔
      (∃ a ∈ T₀, ∃ s : L, 0 ≤ ν (s : Ω) + 1 ∧ (a * D₀.upper s)⁻¹ * w ∈ K₀) ∧
      ∀ σ : Δ, w⁻¹ * positionDefect (P.change c) σ * α σ w ∈ K₀ :=
  and_congr_left' (D₀.pole.support_iff D₀.maps D₀.lift D₀.integral w)

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
