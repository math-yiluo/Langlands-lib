import Langlands.Endoscopy.Weighted.RamifiedDiagonalization
import Langlands.Endoscopy.Weighted.RootStageSupport

/-! # The integral Lie lattice and a simple pole over a ramified field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.GaloisPointComparison GeometricLie PrimeDescent LocalGalois LocalModel
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F Ω
local notation "O" => extensionIntegers F (SeparableClosure F)
open LocalGalois.Separable UnramifiedUnitLangProof
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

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

section Lattice
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

namespace GeometricLie
omit [IsAffineHom G.X.hom] in
theorem towerPoint_ramified_integral_iff [IsAffine G.X.left] (M : IntegralModel ↥𝒪[F] F G)
    (Q : RamifiedRootStage F) (g : rationalPoints (baseChanged F Q.K G)) :
    towerPoint Ω G g ∈ modelPoints M ↔ g ∈ (M.baseChangeValued Q.K).integralPoints := by
  rw [towerPoint_val, modelPoints, M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates,
    M.mem_baseChangeValued_iff_evaluation]
  refine forall_congr' fun a => ?_
  rw [G.affinePointEvaluation_map (CommAlgCat.ofHom Q.K.val) _ (M.genericCoordinate a),
    Set.mem_range, ← Facet.integers_iff]
  suffices ∀ x : Q.K, 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (x : Ω) ↔
      x ∈ Set.range (algebraMap ↥𝒪[Q.K] Q.K) by exact this _
  intro x
  rw [Q.integral_iff]
  exact ⟨fun hz => ⟨⟨_, hz⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩


end GeometricLie

namespace RationalLie
variable [LocallyOfFiniteType G.X.hom] (B : IntegralModel ↥𝒪[F] F G)

open private RationalLie.span_extension from Langlands.Endoscopy.Weighted.UnramifiedToralLattice

/-- The geometric lattice detects and preserves stage integrality. -/
theorem towerImage_ramified_mem_iff (hB : B.IsSmooth) (Q : RamifiedRootStage F)
    (x : Space (baseChanged F Q.K G)) :
    towerImage Q.K G x ∈ geometricLattice B ↔ x ∈ lattice (B.baseChangeValued Q.K) := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation Q.K) :=
    { val_isEquiv_comap := by
        intro a b
        change ValuativeRel.valuation F a ≤ ValuativeRel.valuation F b ↔
          ValuativeRel.valuation Q.K (algebraMap F Q.K a) ≤
            ValuativeRel.valuation Q.K (algebraMap F Q.K b)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle] }
  constructor
  · intro hx
    obtain ⟨n, b, e, hb, hsymm, hspan, hl⟩ := integralBasis B hB
    obtain ⟨z, rfl⟩ := RationalLie.span_extension Q.K b hspan x
    have he : e (towerImage Q.K G (∑ i, z i • extend Q.K (b i))) = fun i => (z i : Ω) := by
      apply e.symm.injective
      rw [e.symm_apply_apply, hsymm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, towerImage_extend]
      rfl
    have hz (i : Fin n) : z i ∈ 𝒪[Q.K] := by
      have hi := (hl _).mp hx i
      rwa [he, Q.integral_iff] at hi
    let κ := (GenericLie.equiv ↥𝒪[Q.K] (baseChanged F Q.K G)).symm
    have hsum : κ (∑ i, z i • extend Q.K (b i)) =
        ∑ i, (⟨z i, hz i⟩ : ↥𝒪[Q.K]) • κ (extend Q.K (b i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, GenericLie.smul_def]
      rfl
    change κ (∑ i, z i • extend Q.K (b i)) ∈ (B.baseChangeValued Q.K).lieLattice
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (rationalExtension_mem B Q.K (hb i))
  · refine induction_baseChange B Q.K hB
      (fun y => towerImage Q.K G y ∈ geometricLattice B) ?_ ?_ x
    · intro y z hy hz
      rw [map_add]
      exact add_mem_geometricLattice B hy hz
    · intro a y hy
      change towerImage Q.K G ((a : Q.K) • extend Q.K y) ∈ _
      rw [map_smulₛₗ, towerImage_extend]
      exact smul_extend_mem_geometricLattice B ((Q.integral_iff a).mpr a.property) hy

end RationalLie
end Lattice

theorem RationalLie.ramified_order {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (Q : RamifiedRootStage F)
    (x : Space G) (g : rationalPoints (baseChanged F Q.K G))
    (hx : FML.ord F (lieDiscriminant F x) = 1) :
    FML.ord Q.K (lieDiscriminant Q.K (g • extend Q.K x)) = 2 := by
  rw [LeviDescentActual.lieDiscriminant_smul_rational,
    ← LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F Q.K G)]
  have he : Lie.kernelBaseChangeLieEquiv F Q.K G (extend Q.K x) =
      lieKernelMapLinear G (Algebra.ofId F Q.K) x := by
    apply Additive.toMul.injective
    exact (Lie.kernelBaseChangeEquiv F Q.K G Q.K).apply_symm_apply _
  rw [he, GeometricLie.discriminant_extend, Q.ord_of_one hx]

namespace LocalLevi.ToralModel
private local instance (priority := high) stageScalar
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} :
    SMul E (RationalLie.Space H) := lieKernelSMul H

open private LocalLevi.ToralModel.transport_action from Langlands.Endoscopy.Weighted.RootStageDisplacement

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)

theorem ramifiedUpper_integral_iff (h : C.Integral) {Q : RamifiedRootStage F}
    (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    (s : Q.K) :
    A.upperAt r N hQ s ∈ (A.levi.baseChangeValued Q.K).integralPoints ↔ s ∈ 𝒪[Q.K] := by
  rw [← towerPoint_ramified_integral_iff, upperAt_spec, overField_mem_modelPoints_iff,
    ← Q.integral_iff]
  exact A.upper_integral_iff N r h N.mem.1 _

theorem ramifiedUpper_pole (h : C.Integral) {Q : RamifiedRootStage F}
    (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    (s : Q.Kˣ) (hs : (Plancherel.fieldOrderUnits Q.K s).toAdd = -1) :
    A.upperAt r N hQ s ∉ (A.levi.baseChangeValued Q.K).integralPoints := by
  rw [ramifiedUpper_integral_iff _ _ _ h hQ, ← FML.ord_nonneg_iff_mem_integer,
    Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg, hs]
  decide

variable {Q : RamifiedRootStage F} (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    {x : RationalLie.Space C.M} {Z : ToralPoint D (SeparableClosure F)}
    {g : rationalPoints (baseChanged F Q.K C.M)}
local notation "τ" => RationalLie.towerImage Q.K C.M
local notation "u₊" => A.upperAt r N hQ
local notation "z₀" => g • RationalLie.extend Q.K x
local notation "κ" => Lie.kernelBaseChangeLinearEquiv F Ω C.M Ω

/-- The inverse root element adds the parameter times the root value in the
pinned root direction, after passage to the separable closure. -/
theorem ramifiedUpper_action (hg : C.Diagonalizes x Z (towerPoint Ω C.M g)) (s : Q.K) :
    τ ((u₊ s)⁻¹ • z₀) = τ z₀ + ((s : Ω) * Z (D.datum.root (C.L.index i).val)) •
      κ (N.upperVector r) := by
  obtain ⟨ξ, hξ, he⟩ := hg
  rw [← Lie.kernelBaseChangeLinearEquiv_target F Ω Ω C.P.inclusion] at he
  have hu := N.upper_action r hξ (s : Ω)
  rw [N.binary_upper, ← C.L.root, C.L.coordinates_apply] at hu
  exact LocalLevi.ToralModel.transport_action (v := toralVector C.P.toSplitPinning ξ)
    (A.upperAt_spec r N hQ s) he hu

theorem ramifiedUpper_displacement (h : C.Integral)
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hd : ((1/2 : ℝ) : WithTop ℝ) ≤ ν (Z (D.datum.root (C.L.index i).val))) :
    RationalLie.PoleDisplacement (A.levi.baseChangeValued Q.K) z₀ u₊ := by
  refine RationalLie.poleDisplacement_of_image τ (RationalLie.towerImage_injective Q.K)
    (Z (D.datum.root (C.L.index i).val)) (κ (N.upperVector r))
    (A.ramifiedUpper_action r N hQ hg) ?_
  intro y hy
  rw [← RationalLie.towerImage_ramified_mem_iff A.levi A.reductive.smooth, hy, ← (κ).map_smul,
    mem_geometricLattice_iff_baseChange A.levi O A.reductive.smooth Facet.integers_iff,
    extendedLie, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (A.upper_primitive N r h N.mem.1 _).mpr
    ((Facet.integers_iff _).mp (Q.integral_div_uniformizer hd))

end LocalLevi.ToralModel

namespace LocalLevi
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {i : C.P.toSplitPinning.rootIndex}
local notation "pin" => C.P.toSplitPinning

local notation "b" E => algebraBaseMap F E
namespace RootDirection
variable (d : C.RootDirection i)

theorem ramified_lift (A : C.ToralModel) (Q : RamifiedRootStage F) :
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
/-- The upper root coordinate gives a pole line for the diagonalized vector. -/
theorem exists_ramifiedPoleLine (A : C.ToralModel) (r : KostantRootMaps (pin) (fun _ => 1))
    (N : KostantRootMaps.RootLift (pin) A.fixedIntegral i)
    {Q : RamifiedRootStage F} (hQ : Q.K.fixingSubgroup ≤ π.proj.ker) (h : C.Integral)
    {x : RationalLie.Space C.M} {Z : ToralPoint D (SeparableClosure F)}
    {g : rationalPoints (baseChanged F Q.K C.M)}
    (hg : C.Diagonalizes x Z (towerPoint Ω C.M g))
    (hd : ((1/2 : ℝ) : WithTop ℝ) ≤ LocalField.algebraicExtensionAddValuation F Ω
      (Z (D.datum.root (C.L.index i).val))) :
    ∃ χ, RationalLie.ToralPoleLine
      (T := (CommGroupScheme.baseChange (b Q.K)).obj C.P.torus)
      (A.levi.baseChangeValued Q.K) χ ((GroupScheme.baseChange (b Q.K)).map C.P.inclusion)
      (g • RationalLie.extend Q.K x) (A.upperAt r N hQ) := by
  obtain ⟨d⟩ := C.exists_rootDirection i
  obtain ⟨χ, hχ⟩ := d.ramified_lift A Q
  refine ⟨χ, ?_, ?_, A.upperAt_sub r N hQ, A.ramifiedUpper_pole r N h hQ,
    A.ramifiedUpper_displacement r N hQ h hg hd⟩
  · rw [hχ, Dynamic.centralizer_baseChange, RootDirection.cocharacter, d.centralizer,
      SubgroupFunctor.range_baseChangeHom]
  · rw [hχ]
    exact d.radical A r N hQ

end ToralModel
end LocalLevi

local notation "B" E => GroupScheme.baseChange (algebraBaseMap F E)
namespace LocalLevi.ToralModel
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel}
    {i : C.P.toSplitPinning.rootIndex} {x : RationalLie.Space C.M}
    {Z : ToralPoint D (SeparableClosure F)}

/-- Geometric hypotheses on a diagonalized integral target for the
simple discriminant calculation, independent of the splitting stage. -/
structure RamifiedPoleTarget (A : C.ToralModel) (x : RationalLie.Space C.M)
    (Z : ToralPoint D (SeparableClosure F)) (i : C.P.toSplitPinning.rootIndex)
    (m : Points Ω C.M) : Prop where
  diagonal : C.Diagonalizes x Z m
  regular : ToralRegular Z
  integral : m • (GeometricLie.extend Ω C.M x).val ∈ LocalModel.geometricLattice A.levi
  order : FML.ord F (lieDiscriminant F x) = 1
  root : ((1/2 : ℝ) : WithTop ℝ) ≤ ν (Z (D.datum.root (C.L.index i).val))

theorem ramifiedPoleTarget_of_diagonal (A : C.ToralModel) {m : Points Ω C.M}
    (hg : C.Diagonalizes x Z m) (hr : ToralRegular Z) (hZ : ∀ χ, 0 ≤ ν (Z χ))
    (ho : FML.ord F (lieDiscriminant F x) = 1)
    (hv : ((1/2 : ℝ) : WithTop ℝ) ≤ ν (Z (D.datum.root (C.L.index i).val))) :
    A.RamifiedPoleTarget x Z i m := by
  refine ⟨hg, hr, ?_, ho, hv⟩
  obtain ⟨ξ, hξ, he⟩ := hg
  change adjoint C.M Ω m (GeometricLie.extend Ω C.M x).val ∈ _
  rw [he, ← Lie.kernelBaseChangeLinearEquiv_target F Ω Ω C.P.inclusion,
    mem_geometricLattice_iff_baseChange A.levi O A.reductive.smooth Facet.integers_iff,
    extendedLie, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact A.toral_mem hZ hξ

namespace RamifiedPoleTarget
variable {Q : RamifiedRootStage F} {g : rationalPoints (baseChanged F Q.K C.M)}
    (t : A.RamifiedPoleTarget x Z i (towerPoint (SeparableClosure F) C.M g))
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
  rw [← RationalLie.towerImage_ramified_mem_iff A.levi A.reductive.smooth, RationalLie.towerImage_smul]
  exact t.integral

theorem stage_support (h : C.Integral) (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    (hs : IsSplitTorus ((B Q.K).obj C.P.torus.toGrp))
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
    (w : rationalPoints (baseChanged F Q.K C.M)) :
    w⁻¹ • z₀ ∈ RationalLie.lattice (A.levi.baseChangeValued Q.K) ↔
      ∃ a ∈ (rationalPoints.map ((B Q.K).map C.P.inclusion)).range,
        ∃ k : LocalField.ResidueField Q.K,
        (a * A.upperAt r N hQ (poleLift k))⁻¹ * w ∈
          (A.levi.baseChangeValued Q.K).integralPoints := by
  obtain ⟨χ, p⟩ := A.exists_ramifiedPoleLine r N hQ h t.diagonal t.root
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
    (RationalLie.ramified_order Q x g t.order) w

/-- The diagonalizer of an integral source has a torus factor, a residue
parameter on the root subgroup, and a right integral factor. -/
theorem decompose (h : C.Integral) (hQ : Q.K.fixingSubgroup ≤ π.proj.ker)
    (hs : IsSplitTorus ((B Q.K).obj C.P.torus.toGrp))
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
    (hx : x ∈ RationalLie.lattice A.levi) :
    ∃ a ∈ (rationalPoints.map ((B Q.K).map C.P.inclusion)).range,
      ∃ k : LocalField.ResidueField Q.K,
      (a * A.upperAt r N hQ (poleLift k))⁻¹ * g ∈ (A.levi.baseChangeValued Q.K).integralPoints := by
  apply (t.stage_support h hQ hs r N g).mp
  rw [inv_smul_smul, ← RationalLie.towerImage_ramified_mem_iff A.levi A.reductive.smooth,
    RationalLie.towerImage_extend]
  simpa only [one_smul] using smul_extend_mem_geometricLattice A.levi
    (a := (1 : Ω)) (by rw [AddValuation.map_one]) hx

end RamifiedPoleTarget
end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
