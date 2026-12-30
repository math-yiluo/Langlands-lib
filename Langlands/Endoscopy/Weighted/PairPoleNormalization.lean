import Langlands.Endoscopy.Weighted.PairTranslationKernel

/-! # Removing the torus factor from a simple pole -/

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
open GroupScheme.LocalSplitCell Geometry.Building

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

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
local notation "pin" => C.P.toSplitPinning

private theorem root_scale {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {j : p.rootIndex} (X : RootCoordinate p j)
    (t : rationalPoints p.torus.toGrp) : ∃ d : kˣ, ∀ s : k,
      rationalPoints.map p.inclusion t * fieldRootPoint X.line s * (rationalPoints.map p.inclusion t)⁻¹ =
        fieldRootPoint X.line (d.val * s) := by
  let χ := p.rootDatum.root j
  refine ⟨rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm χ) t, fun s => ?_⟩
  have h : VectorGroup.charValue χ (Over.mk (𝟙 (Spec (CommRingCat.of k)))) t =
      baseRingEquiv (rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm χ)
        t : k) := ChevalleyRootFamily.charValue_eq_rationalCharacterEval χ t
  rw [rationalPoints.map_apply, fieldRootPoint, fieldRootPoint, map_mul, ← h]
  exact X.weight _ t (baseRingEquiv s)

namespace LocalLevi.ToralModel.UnramifiedCoordinate
variable {j : C.P.toSplitPinning.rootIndex} (X : A.UnramifiedCoordinate j)

theorem torus_scale (h : C.Integral) (z : RegularCartan (pin)) {a : G₀} (ha : a ∈ T₀)
    (hk : a ∈ K₀) : ∃ c : (L)ˣ, ν (c.val : Ω) = 0 ∧ ∀ s : L,
      a * X.eval s * a⁻¹ = X.eval (c.val * s) := by
  obtain ⟨y, rfl⟩ := ha
  obtain ⟨t, ht⟩ := (overField Ω C.P.torus.toGrp).surjective (towerPoint Ω C.P.torus.toGrp y)
  obtain ⟨d, hd⟩ := root_scale X.geom t
  let a := rationalPoints.map (j₀) y
  have he (s : L) : towerPoint Ω C.M (a * X.eval s * a⁻¹) =
      overField Ω C.M (fieldRootPoint X.geom.line (d.val * (s : Ω))) := by
    unfold a
    rw [map_mul, map_mul, map_inv, towerPoint_map, ← ht, ← overField_map, X.spec,
      ← map_inv, ← map_mul, ← map_mul]
    exact congrArg (overField Ω C.M) (hd s)
  have he₁ := he 1
  rw [IntermediateField.coe_one, mul_one] at he₁
  let c : (L)ˣ := Units.mk0 ⟨d.val, X.parameter_mem z he₁⟩
    (fun e => d.ne_zero (congrArg (L).val e))
  have hc (s : L) : a * X.eval s * a⁻¹ = X.eval (c.val * s) := by
    apply towerPoint_injective (L) C.M
    rw [he, X.spec, IntermediateField.coe_mul]
    rfl
  refine ⟨c, X.scale_integral X h (σ := 1) hk c ?_, hc⟩
  intro s
  rw [rationalConjugate_one]
  exact hc s

end LocalLevi.ToralModel.UnramifiedCoordinate

namespace LocalLieFamily.PairPositions
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
variable {c : LeviClasses (U.y b)} (R : U.StabilizerTorus b c)

theorem translated_mem (l : R.Parameters) {w : G₀} (hw : w ∈ P.positions c) :
    P.translation R l * w ∈ P.positions c := by
  let t := P.translation R l
  have hi : ∀ σ, P.offset c σ * P.act σ t = t * P.offset c σ := by
    apply (P.intertwine_iff c c t).mpr
    refine ⟨R.translations l, ?_⟩
    change _ = (P.change c)⁻¹ * (P.change c * rationalExtend F (L) C.M (R.translations l) *
      (P.change c)⁻¹) * P.change c
    rw [← mul_assoc (P.change c)⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]
  obtain ⟨hx, hy⟩ := hw
  constructor
  · have hm := (P.mem_torus_iff _).mp ((T₀).inv_mem (P.translation_mem R l))
    change (t * w)⁻¹ • P.target ∈ _
    change t⁻¹ • P.target = P.target at hm
    rwa [mul_inv_rev, mul_smul, hm]
  intro σ
  have h := hi σ
  rw [offset, act_apply] at h
  have hd : positionDefect (P.change c) σ * α σ t = t * positionDefect (P.change c) σ := by
    have he := congrArg (fun x => x * positionDefect P.g σ) h
    simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at he
    exact he
  change (t * w)⁻¹ * positionDefect (P.change c) σ * α σ (t * w) ∈ K₀
  rw [mul_inv_rev, map_mul, mul_assoc, ← mul_assoc (positionDefect _ _), hd,
    ← mul_assoc, mul_assoc w⁻¹, inv_mul_cancel_left]
  exact hy σ

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)
local notation "o" => U.distinguished b

theorem unit_conj {a : G₀} (ha : a ∈ T₀) (hk : a ∈ K₀) (s : PoleParameter F) :
    ∃ t : PoleParameter F, a * D₀.lower s * a⁻¹ = D₀.lower t := by
  obtain ⟨d, hd, he⟩ := (A.lowerChart D₀.maps D₀.lift).torus_scale D₀.integral P.z ha hk
  exact ⟨s.transport 1 d hd, he s.unit.val⟩

variable (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hv : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root i)) = 1)
    (R₀ : U.StabilizerTorus b (U.distinguished b))

/-- Simple poles fixed modulo the integral subgroup, with torus factor one. -/
def fixedPoles : Set (PoleParameter F) := {s | D₀.lower s ∈ P.positions (o)}

include hu hv in
theorem normalize_lower {a : G₀} (ha : a ∈ T₀) (s : PoleParameter F)
    (hx : a * D₀.lower s ∈ P.positions (o)) :
    ∃ t ∈ D₀.fixedPoles, ∃ l, (P.translation R₀ l * D₀.lower t)⁻¹ * (a * D₀.lower s) ∈ K₀ := by
  have hi : a ∈ P.offsetIntertwiners (o) (o) := by
    refine ⟨ha, fun σ => ?_⟩
    rw [P.offset_origin, inv_one, mul_one]
    have h := D₀.integral_of_lower hu hv (o) σ ha s ((D₀.lower_mem_iff (o) ha s).mp hx σ)
    rwa [P.offset_origin] at h
  obtain ⟨l, hk⟩ := P.translation_of_intertwiner R₀ D₀.integral hu hi
  obtain ⟨t, ht⟩ := D₀.unit_conj (a := (P.translation R₀ l)⁻¹ * a)
    ((T₀).mul_mem ((T₀).inv_mem (P.translation_mem R₀ l)) ha) hk s
  have hc : (P.translation R₀ l⁻¹ * (a * D₀.lower s))⁻¹ * D₀.lower t ∈ K₀ := by
    rw [map_inv, ← mul_assoc, ← ht, inv_mul_cancel_left]
    exact (K₀).inv_mem hk
  refine ⟨t, D₀.mem_of_coset (o) (P.translated_mem R₀ l⁻¹ hx) hc, l, ?_⟩
  have he := coset_mul_left (P.translation R₀ l) (coset_symm hc)
  rwa [map_inv, mul_inv_cancel_left] at he

theorem lower_separate (s t : PoleParameter F) (l : R.Parameters)
    (hk : (P.translation R l * D₀.lower s)⁻¹ * D₀.lower t ∈ K₀) :
    l = 1 ∧ 0 ≤ ν ((t.unit.val - s.unit.val : L) : Ω) := by
  have hp := D₀.lower_projection (P.translation_mem R l) (T₀).one_mem s t
    (by rw [one_mul]; exact hk)
  rw [mul_one, Subgroup.inv_mem_iff] at hp
  have he := (P.translation_integral_iff R l).mp hp
  refine ⟨he, (D₀.lower_fibre 1 s t).mp ?_⟩
  rw [he, map_one] at hk
  rwa [one_mul (D₀.lower t)]

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
