import Langlands.Endoscopy.Weighted.RootStageDisplacement
import Langlands.Endoscopy.Weighted.BinaryChartRadicals
import Langlands.Endoscopy.Weighted.GeometricRadical
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # A regular chamber direction for the pole coordinate -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo Nonstandard
open GroupScheme.GaloisPointComparison GeometricLie PrimeDescent LocalGalois
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 14000

variable {F : Type u} [Field F]
local notation "Ω" => SeparableClosure F
local notation "b" E => algebraBaseMap F E
local notation "B" E => GroupScheme.baseChange (b E)
local notation "test" K => Functor.obj (algSpec (CommRingCat.of F)) (op (CommAlgCat.of F K))

private local instance affine {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {E : Type u} [Field E] [Algebra F E] : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F E)))

namespace GeometricLie

/-- A coefficient point in a rational radical gives a radical point at
its field of definition. -/
theorem towerPoint_radical {E K : Type u} [Field E] [Field K] [Algebra F E]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsGalois E K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    {g : rationalPoints (baseChanged F E G)}
    (hg : towerPoint K G g ∈ (Dynamic.unipotent χ).carrier (test K)) :
    g ∈ IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (Dynamic.baseChangeCocharacter (b E) χ)) := by
  have : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
  apply mem_unipotent_of_section (K := K)
  rw [Dynamic.unipotent_baseChange, SubgroupFunctor.mem_baseChange_affine_iff]
  change Lie.affineBaseChangeEquiv F E G K
    (Lie.affineMap (baseChanged F E G) (Algebra.ofId E K)
      (AffineWeil.sectionsCoeffEquiv E _ g)) ∈ _
  rw [Lie.affineBaseChangeEquiv_naturality]
  exact hg

end GeometricLie

namespace LocalLevi
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {i : C.P.toSplitPinning.rootIndex}
local notation "pin" => C.P.toSplitPinning

/-- A direction over the base field with the pinned torus as centralizer
and a strictly positive pairing with the specified geometric root. -/
structure RootDirection (C : LocalLevi π ρ S) (i : C.P.toSplitPinning.rootIndex) where
  val : cocharacterLattice C.P.torus
  centralizer : Dynamic.centralizer (CommGroupScheme.groupHom val ≫ C.P.inclusion) =
    SubgroupFunctor.range C.P.inclusion
  positive : 0 < latticePairing C.P.toSplitPinning.torus (C.P.rootDatum.root i)
    (cocharacterLattice.baseChange (algebraBaseMap F (SeparableClosure F)) C.P.torus val)

theorem exists_rootDirection (C : LocalLevi π ρ S) (i : C.P.toSplitPinning.rootIndex) :
    Nonempty (C.RootDirection i) := by
  obtain ⟨ν, hν⟩ := C.P.exists_regularCocharacter (fun σ => (C.levi.pinned σ).based)
  have hi : C.P.rootDatum.root i ∈ roots ((B Ω).map C.P.inclusion) := by
    rw [← C.P.isRootDatum.2.1]
    exact ⟨i, rfl⟩
  rcases lt_or_gt_of_ne (hν _ hi) with hn | hp
  · refine ⟨-ν, le_antisymm (C.P.centralizer_le_range _ ?_)
      (range_le_centralizer_groupHom_comp C.P.inclusion (-ν)), ?_⟩
    · intro α hα
      rw [map_neg, map_neg]
      exact neg_ne_zero.mpr (hν _ hα)
    · rw [map_neg, map_neg]
      exact neg_pos.mpr hn
  · exact ⟨ν, le_antisymm (C.P.centralizer_le_range _ hν)
      (range_le_centralizer_groupHom_comp C.P.inclusion ν), hp⟩

namespace RootDirection
variable (d : C.RootDirection i)

def cocharacter : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.M :=
  CommGroupScheme.groupHom d.val ≫ C.P.inclusion

theorem comp : Dynamic.baseChangeCocharacter (b Ω) d.cocharacter =
    CommGroupScheme.groupHom (cocharacterLattice.baseChange (b Ω) C.P.torus d.val) ≫
      (pin).inclusion := by
  rw [cocharacter, Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic]
  rfl

theorem radical (A : C.ToralModel) (r : KostantRootMaps (pin) (fun _ => 1))
    (N : KostantRootMaps.RootLift (pin) A.fixedIntegral i)
    {E : IntermediateField F (SeparableClosure F)} (hE : E.fixingSubgroup ≤ π.proj.ker) (s : E) :
    A.upperAt r N hE s ∈ IntegralModel.subgroupFunctorPoints
      (Dynamic.unipotent (Dynamic.baseChangeCocharacter (b E) d.cocharacter)) := by
  have := IsGalois.tower_top_of_isGalois F E Ω
  apply towerPoint_radical (K := Ω)
  rw [A.upperAt_spec]
  exact overField_unipotent d.comp (N.upper_weight r) d.positive (s : Ω)

theorem integral_lift (A : C.ToralModel) (Q : UnramifiedStage F) :
    ∃ χ, (A.levi.baseChangeValued Q.K).genericCocharacter χ =
      Dynamic.baseChangeCocharacter (b Q.K) d.cocharacter := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation Q.K) :=
    { val_isEquiv_comap := by
        intro a c
        change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F c ↔
          ValuativeRel.valuation Q.K (algebraMap F Q.K a) ≤
            ValuativeRel.valuation Q.K (algebraMap F Q.K c)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
  let φ := A.map.baseChangeCoefficients ↥𝒪[Q.K] Q.K
  obtain ⟨τ, hτ⟩ := IntegralModel.torusModelCocharacter Q.K _ (A.torus.baseChange ↥𝒪[Q.K] Q.K)
    (A.relative.baseChange (Spec.algebraMap ↥𝒪[F] ↥𝒪[Q.K]))
    (Dynamic.baseChangeCocharacter (b Q.K) (CommGroupScheme.groupHom d.val))
  refine ⟨τ ≫ φ.hom, ?_⟩
  change (A.levi.baseChange ↥𝒪[Q.K] Q.K).genericCocharacter (τ ≫ φ.hom) = _
  rw [IntegralModel.genericCocharacter,
    Dynamic.baseChangeCocharacter_comp, Category.assoc, φ.generic_comm, ← Category.assoc, hτ,
    cocharacter, Dynamic.baseChangeCocharacter_comp]

end RootDirection

namespace ToralModel
private local instance (priority := high) stageAction
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom] :
    SMul (rationalPoints H) (RationalLie.Space H) :=
  (RationalLie.rationalAdjoint H).toSMul

/-- The upper root coordinate gives a pole line for the diagonalized vector. -/
theorem exists_toralPoleLine (A : C.ToralModel) (r : KostantRootMaps (pin) (fun _ => 1))
    (N : KostantRootMaps.RootLift (pin) A.fixedIntegral i)
    {Q : UnramifiedStage F} (hQ : Q.Covers π) (h : C.Integral)
    {x : RationalLie.Space C.M} {Z : ToralPoint D (SeparableClosure F)}
    {g : rationalPoints (baseChanged F Q.K C.M)}
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hd : 1 ≤ LocalField.algebraicExtensionAddValuation F Ω
      (Z (D.datum.root (C.L.index i).val))) :
    ∃ χ, RationalLie.ToralPoleLine
      (T := (CommGroupScheme.baseChange (b Q.K)).obj C.P.torus)
      (A.levi.baseChangeValued Q.K) χ ((B Q.K).map C.P.inclusion)
      (g • RationalLie.extend Q.K x) (A.upperAt r N hQ.fixing_le) := by
  obtain ⟨d⟩ := C.exists_rootDirection i
  obtain ⟨χ, hχ⟩ := d.integral_lift A Q
  refine ⟨χ, ?_, ?_, A.upperAt_sub r N hQ.fixing_le, A.upperAt_pole r N h hQ,
    A.upperAt_displacement r N hQ h hg hd⟩
  · rw [hχ, Dynamic.centralizer_baseChange, RootDirection.cocharacter, d.centralizer,
      SubgroupFunctor.range_baseChangeHom]
  · rw [hχ]
    exact d.radical A r N hQ.fixing_le

end ToralModel
end LocalLevi
end Langlands.Endoscopy.Weighted
