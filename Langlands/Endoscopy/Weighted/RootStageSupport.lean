import Langlands.Endoscopy.Weighted.RootStageDirection

/-! # Integral support in an exceptional root coordinate at a finite stage -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.GaloisPointComparison GeometricLie PrimeDescent LocalGalois LocalModel
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "B" E => GroupScheme.baseChange (algebraBaseMap F E)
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

theorem RationalLie.stage_order {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (Q : UnramifiedStage F)
    (x : Space G) (g : rationalPoints (baseChanged F Q.K G)) :
    FML.ord Q.K (lieDiscriminant Q.K (g • extend Q.K x)) = FML.ord F (lieDiscriminant F x) := by
  rw [LeviDescentActual.lieDiscriminant_smul_rational,
    ← LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F Q.K G)]
  have he : Lie.kernelBaseChangeLieEquiv F Q.K G (extend Q.K x) =
      lieKernelMapLinear G (Algebra.ofId F Q.K) x := by
    apply Additive.toMul.injective
    exact (Lie.kernelBaseChangeEquiv F Q.K G Q.K).apply_symm_apply _
  rw [he, GeometricLie.discriminant_extend, Q.ord]

namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel}
    {i : C.P.toSplitPinning.rootIndex} {x : RationalLie.Space C.M}
    {Z : ToralPoint D (SeparableClosure F)}

/-- Geometric hypotheses on a diagonalized integral target for the
order-two root calculation, independent of the splitting stage. -/
structure PoleTarget (A : C.ToralModel) (x : RationalLie.Space C.M)
    (Z : ToralPoint D (SeparableClosure F)) (i : C.P.toSplitPinning.rootIndex)
    (m : Points Ω C.M) : Prop where
  diagonal : C.Diagonalizes x Z m
  regular : ToralRegular Z
  integral : m • (GeometricLie.extend Ω C.M x).val ∈ LocalModel.geometricLattice A.levi
  order : FML.ord F (lieDiscriminant F x) = 2
  root : 1 ≤ LocalField.algebraicExtensionAddValuation F Ω (Z (D.datum.root (C.L.index i).val))

namespace PoleTarget
variable {Q : UnramifiedStage F} {g : rationalPoints (baseChanged F Q.K C.M)}
    (t : A.PoleTarget x Z i (towerPoint (SeparableClosure F) C.M g))
local notation "z₀" => g • RationalLie.extend Q.K x
include t

theorem split (hs : IsSplitTorus ((B Q.K).obj C.P.torus.toGrp)) :
    RationalLie.SplitToralTarget
      (T := (CommGroupScheme.baseChange (algebraBaseMap F Q.K)).obj C.P.torus)
      ((B Q.K).map C.P.inclusion) z₀ := by
  let : Smooth C.M.X.hom := C.redM.smooth
  have h₀ := (maximalTorusBaseChange F Ω C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  exact ⟨hs, (maximalTorusBaseChange F Q.K C.M _ C.P.inclusion h₀.1 h₀.2.1).mp h₀,
    t.diagonal.centralizer t.regular⟩

theorem stage_mem : z₀ ∈ RationalLie.lattice (A.levi.baseChangeValued Q.K) := by
  rw [← RationalLie.towerImage_mem_iff A.levi A.reductive.smooth, RationalLie.towerImage_smul]
  exact t.integral

theorem stage_support (h : C.Integral) (hQ : Q.Covers π)
    (hs : IsSplitTorus ((B Q.K).obj C.P.torus.toGrp))
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
    (w : rationalPoints (baseChanged F Q.K C.M)) :
    w⁻¹ • z₀ ∈ RationalLie.lattice (A.levi.baseChangeValued Q.K) ↔
      ∃ a ∈ (rationalPoints.map ((B Q.K).map C.P.inclusion)).range,
        ∃ k : LocalField.ResidueField Q.K,
        (a * A.upperAt r N hQ.fixing_le (poleLift k))⁻¹ * w ∈
          (A.levi.baseChangeValued Q.K).integralPoints := by
  obtain ⟨χ, p⟩ := A.exists_toralPoleLine r N hQ h t.diagonal t.root
  have hm : IsReductive (A.levi.baseChangeValued Q.K).group := by
    let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation Q.K) :=
      { val_isEquiv_comap := by
          intro a c
          change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F c ↔
            ValuativeRel.valuation Q.K (algebraMap F Q.K a) ≤
              ValuativeRel.valuation Q.K (algebraMap F Q.K c)
          simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
    exact A.reductive.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[Q.K])
  exact p.mem_iff hm (t.split hs) t.stage_mem
    ((RationalLie.stage_order Q x g).trans t.order) w

end PoleTarget
end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
