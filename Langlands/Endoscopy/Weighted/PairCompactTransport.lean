import Langlands.Endoscopy.Weighted.PairPoleCoordinates
import Langlands.Endoscopy.Weighted.UnramifiedDiagonalization

/-! # Compact stabilizers after toral diagonalization -/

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
open Langlands.AlgebraicGeometry.PointTopology ClassFieldTheory.Local
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
private local instance affine {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [Field E] [Algebra F E] : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))
private local instance source {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [Field E] [Algebra F E] : IsAffine (baseChanged F E G).X.left :=
  isAffine_of_isAffineHom (baseChanged F E G).X.hom
private local instance finiteType {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] {E : Type u} [Field E] [Algebra F E] :
    LocallyOfFiniteType (baseChanged F E G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap F E)))
private local instance (priority := high) stageAction
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom] :
    SMul (rationalPoints H) (RationalLie.Space H) :=
  (RationalLie.rationalAdjoint H).toSMul

namespace RationalLie
variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Extend rational elements to a field extension and express them
in the coordinates determined by `d`. -/
def pointInChart {E : Type u} [Field E] [Algebra F E]
    (d : rationalPoints (baseChanged F E G)) : rationalPoints G →* rationalPoints (baseChanged F E G) :=
  (MulAut.conj d).toMonoidHom.comp (rationalExtend F E G)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem towerPoint_rational {E : IntermediateField F (SeparableClosure F)}
    (a : rationalPoints G) : towerPoint Ω G (rationalExtend F E G a) =
      GaloisPoint.extend F Ω G (rationalCoeffEquiv F G a) := by
  rw [towerPoint_val, baseChangeCoeffEquiv_rationalExtend, GaloisPoint.extend,
    ← MonoidHom.comp_apply, ← affinePointMap_comp]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem pointInChart_tower {E K : IntermediateField F (SeparableClosure F)}
    {d : rationalPoints (baseChanged F E G)} {e : rationalPoints (baseChanged F K G)}
    (he : towerPoint Ω G d = towerPoint Ω G e) (a : rationalPoints G) :
    towerPoint Ω G (pointInChart d a) = towerPoint Ω G (pointInChart e a) := by
  change towerPoint Ω G (d * rationalExtend F E G a * d⁻¹) =
    towerPoint Ω G (e * rationalExtend F K G a * e⁻¹)
  simp only [map_mul, map_inv, towerPoint_rational, he]

variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
attribute [local instance] actualDescentPointTop descentPointGroup

private theorem stage_compact {E : Type u} [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (he : Continuous (algebraMap F E))
    (d : rationalPoints (baseChanged F E G)) (x : Space G)
    {T : CommGroupScheme (Spec (CommRingCat.of E))}
    {j : T.toGrp ⟶ baseChanged F E G}
    (hz : SplitToralTarget j (d • extend E x))
    {M : IntegralModel ↥𝒪[E] E (baseChanged F E G)}
    {N : IntegralModel ↥𝒪[E] E T.toGrp} (hn : RelativeTorus.IsTorus N.group)
    (φ : N.Hom M j) (J : Subgroup (rationalPoints G)) (hc : IsCompact (J : Set (rationalPoints G)))
    (hs : J ≤ stabilizer (rationalPoints G) x) : J.map (pointInChart d) ≤ M.integralPoints := by
  have hf : Continuous (pointInChart d) :=
    (continuous_const.mul (continuous_rationalExtend F E G he)).mul continuous_const
  apply hz.compact_le_integral hn φ _ (hc.image hf)
  rintro _ ⟨a, ha, rfl⟩
  apply mem_stabilizer_iff.mpr
  change (d * rationalExtend F E G a * d⁻¹) • (d • extend E x) = _
  rw [mul_smul, inv_smul_smul, mul_smul, ← extend_action, mem_stabilizer_iff.mp (hs ha)]

end RationalLie

namespace LocalLevi.ToralModel

variable (A : C.ToralModel)

theorem chart_compact {x : Space C.M} {g : rationalPoints M₀}
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g)) (hr : ToralRegular Z)
    (J : Subgroup (rationalPoints C.M)) (hc : IsCompact (J : Set (rationalPoints C.M)))
    (hj : J ≤ stabilizer (rationalPoints C.M) x) :
    J.map (pointInChart g) ≤ A.levi.baseChangeUnramified.integralPoints := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  obtain ⟨E, hs⟩ := A.exists_splitting_stage
  obtain ⟨Q, h, d, hd⟩ := towerPoint_finite E g
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation Q.K) :=
    { val_isEquiv_comap := by
        intro a b
        change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
          ValuativeRel.valuation Q.K (algebraMap F Q.K a) ≤
            ValuativeRel.valuation Q.K (algebraMap F Q.K b)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
  have hz : C.Diagonalizes x Z (towerPoint Ω C.M d) := hd.symm ▸ hg
  let : Smooth C.M.X.hom := C.redM.smooth
  have h₀ := (maximalTorusBaseChange F Ω C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  have ht : RationalLie.SplitToralTarget
      (T := (CommGroupScheme.baseChange (algebraBaseMap F Q.K)).obj C.P.torus)
      ((BC Q.K).map C.P.inclusion) (d • RationalLie.extend Q.K x) :=
    ⟨WeilProductRestriction.isSplitTorus_of_le h hs,
      (maximalTorusBaseChange F Q.K C.M _ C.P.inclusion h₀.1 h₀.2.1).mp h₀, hz.centralizer hr⟩
  have hb := RationalLie.stage_compact (spectralFiniteExtension_algebraMap_continuous F Q.K)
    d x ht (A.relative.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[Q.K]))
    (A.map.baseChangeCoefficients ↥𝒪[Q.K] Q.K) J hc hj
  rintro _ ⟨a, ha, rfl⟩
  rw [← towerPoint_mem_modelPoints_iff, ← pointInChart_tower hd, towerPoint_stage_integral_iff]
  exact hb ⟨a, ha, rfl⟩

end LocalLevi.ToralModel

namespace LocalLieFamily.PairPositions
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

theorem change_diagonalizes (c : LeviClasses (U.y b)) :
    C.Diagonalizes (U.baseEndpoint b c) Z (towerPoint Ω C.M (P.change c)) := by
  have he := congrArg (towerImage (L) C.M) (P.same c)
  rw [towerImage_smul, towerImage_smul] at he
  exact LocalLevi.diagonalizes_iff.mpr (he.trans (LocalLevi.diagonalizes_iff.mp P.diag))

end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
