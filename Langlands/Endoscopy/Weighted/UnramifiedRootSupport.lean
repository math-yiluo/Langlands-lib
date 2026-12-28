import Langlands.Endoscopy.Weighted.RootStageSupport
import Langlands.Endoscopy.Weighted.UnramifiedTowerSupport

/-! # Integral translates over the inertia fixed field at discriminant order two -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent ClassFieldTheory.Local RationalLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)

namespace PrimeDescent.UnramifiedStage

theorem exists_containing (s t : L) : ∃ P : UnramifiedStage F, (s : Ω) ∈ P.K ∧ (t : Ω) ∈ P.K := by
  let S : Set Ω := {(s : Ω), (t : Ω)}
  have : S.Finite := (Set.finite_singleton _).insert _
  let E := IntermediateField.adjoin F S
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun y _ => Algebra.IsSeparable.isIntegral F y
  have he : E ≤ (L) := IntermediateField.adjoin_le_iff.mpr
    (Set.insert_subset s.property (Set.singleton_subset_iff.mpr t.property))
  obtain ⟨K, hfin, hgal, h, hu⟩ := GaloisCocycle.exists_finiteDimensional_isGalois_between (L) E he
  exact ⟨⟨K, (finiteUnramifiedMaximality F K).mp hu⟩,
    h (IntermediateField.subset_adjoin F S (Set.mem_insert _ _)),
    h (IntermediateField.subset_adjoin F S (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

theorem simple_pole_iff (Q : UnramifiedStage F) (s : Q.K) :
    0 ≤ ν (s : Ω) + 1 ↔ s * LocalField.uniformizer Q.K ∈ 𝒪[Q.K] := by
  have hπ : ν (algebraMap F Ω (LocalField.uniformizer F)) = 1 := by
    simpa using LocalField.algebraicExtensionAddValuation_base_of_ord_eq F Ω
      (n := 1) (LocalField.ord_uniformizer F)
  rw [← hπ, ← AddValuation.map_mul]
  change 0 ≤ ν ((s * algebraMap F Q.K (LocalField.uniformizer F) : Q.K) : Ω) ↔ _
  rw [Q.integral_iff, ← FML.ord_nonneg_iff_mem_integer, ← FML.ord_nonneg_iff_mem_integer,
    FML.ord_mul, FML.ord_mul, Q.ord, LocalField.ord_uniformizer, LocalField.ord_uniformizer]

theorem simple_pole_lift (Q : UnramifiedStage F) (k : LocalField.ResidueField Q.K) :
    0 ≤ ν ((poleLift k : Q.K) : Ω) + 1 := by
  rw [Q.simple_pole_iff, poleLift, div_mul_cancel₀ _ (LocalField.uniformizer_ne_zero Q.K)]
  exact (residueLift k).property

end PrimeDescent.UnramifiedStage

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}

theorem unramified_fixing_le (π : UnramifiedQuotient F Γ) : (L).fixingSubgroup ≤ π.proj.ker := by
  rw [fixingSubgroup_inertiaFixedField]
  exact fun _ h => π.inertia h

namespace LocalLevi.ToralModel
variable (A : C.ToralModel) (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "U" => A.levi.baseChangeUnramified.integralPoints

/-- The chosen upper coordinate over the full inertia fixed field. -/
def unramifiedUpper (s : L) : rationalPoints M₀ := A.upperAt r N (unramified_fixing_le π) s

local notation "u₊" => A.unramifiedUpper r N

theorem unramifiedUpper_spec (s : L) : towerPoint Ω C.M (u₊ s) =
    overField Ω C.M (fieldRootPoint (N.upperMap r) (s : Ω)) :=
  A.upperAt_spec r N (unramified_fixing_le π) s

theorem unramifiedUpper_sub (s t : L) : (u₊ s)⁻¹ * u₊ t = u₊ (t - s) :=
  A.upperAt_sub r N (unramified_fixing_le π) s t

theorem unramifiedUpper_integral_iff (h : C.Integral) (s : L) :
    u₊ s ∈ U ↔ 0 ≤ ν (s : Ω) := by
  let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
  rw [← towerPoint_mem_modelPoints_iff, unramifiedUpper_spec, overField_mem_modelPoints_iff]
  exact A.upper_integral_iff N r h N.mem.1 _

private local instance affine {E : Type u} [Field E] [Algebra F E] :
    IsAffineHom (baseChanged F E C.M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F E)))
private local instance (priority := high) stageAction
    {E : Type u} [Field E] {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom] :
    SMul (rationalPoints H) (RationalLie.Space H) :=
  (RationalLie.rationalAdjoint H).toSMul

namespace PoleTarget
private theorem inv_product_mem {H V : Type*} [Group H] [MulAction H V] {K : Subgroup H}
    {Λ : Set V} (hK : ∀ k ∈ K, ∀ v ∈ Λ, k • v ∈ Λ) {a b w : H} {z : V}
    (ha : a⁻¹ • z = z) (hb : b⁻¹ • z ∈ Λ) (hw : (a * b)⁻¹ * w ∈ K) :
    w⁻¹ • z ∈ Λ := by
  have h := hK _ (K.inv_mem hw) _ hb
  rw [mul_inv_rev, inv_inv, mul_smul, mul_smul, smul_inv_smul, ← inv_smul_eq_iff.mp ha] at h
  exact h

variable {A} {x : RationalLie.Space C.M} {Z : ToralPoint D (SeparableClosure F)}
    {g : rationalPoints (baseChanged F (inertiaFixedField F) C.M)}
    (t : A.PoleTarget x Z i (towerPoint (SeparableClosure F) C.M g))
local notation "z₀" => g • RationalLie.extend (inertiaFixedField F) x
include t

theorem upper_mem (h : C.Integral) (s : L) (hs : 0 ≤ ν (s : Ω) + 1) :
    (u₊ s)⁻¹ • z₀ ∈ unramifiedLattice A.levi := by
  obtain ⟨P, hP, -⟩ := UnramifiedStage.exists_containing s s
  obtain ⟨Q, hp, hQ, -, a, -, ha, -⟩ := A.exists_pair_stage P g g
  let v : Q.K := ⟨s, hp hP⟩
  have t' : A.PoleTarget x Z i (towerPoint Ω C.M a) := ha.symm ▸ t
  obtain ⟨X, hX, he⟩ := A.upperAt_displacement r N hQ h t'.diagonal t'.root
  have hu : (A.upperAt r N hQ.fixing_le v)⁻¹ • a • RationalLie.extend Q.K x ∈
      RationalLie.lattice (A.levi.baseChangeValued Q.K) := by
    rw [he]
    let b : ↥𝒪[Q.K] := ⟨_, (Q.simple_pole_iff v).mp hs⟩
    let M := A.levi.baseChangeValued Q.K
    exact M.lieLattice.add_mem (x := (GenericLie.equiv ↥𝒪[Q.K] _).symm
      (a • RationalLie.extend Q.K x)) t'.stage_mem (M.lieLattice.smul_mem b
      (show (GenericLie.equiv ↥𝒪[Q.K] _).symm X ∈ M.lieLattice from hX))
  rw [← towerImage_mem_iff A.levi A.reductive.smooth, ← mul_smul, towerImage_smul,
    map_mul, map_inv, upperAt_spec, ha] at hu
  rw [← towerImage_unramified_iff A.levi A.reductive.smooth, ← mul_smul, towerImage_smul,
    map_mul, map_inv, unramifiedUpper_spec]
  exact hu

theorem torus_iff (a : rationalPoints M₀) :
    a ∈ (rationalPoints.map (j₀)).range ↔ a • z₀ = z₀ := by
  rw [← mem_stabilizer_iff, stabilizer_eq_elementCentralizer, ← (t.diagonal.centralizer t.regular).2]
  rw [SubgroupFunctor.mem_range, MonoidHom.mem_range]
  rfl

theorem product_mem (h : C.Integral) {a w : rationalPoints M₀}
    (ha : a ∈ (rationalPoints.map (j₀)).range) {s : L} (hs : 0 ≤ ν (s : Ω) + 1)
    (hk : (a * u₊ s)⁻¹ * w ∈ U) : w⁻¹ • z₀ ∈ unramifiedLattice A.levi := by
  have hfix := (t.torus_iff a⁻¹).mp ((rationalPoints.map (j₀)).range.inv_mem ha)
  have hu := t.upper_mem r N h s hs
  exact inv_product_mem (K := U) (Λ := unramifiedLattice A.levi)
    (fun _ hk _ hx => smul_mem_unramifiedLattice A.levi hk hx) hfix hu hk

theorem support_iff (h : C.Integral) (w : rationalPoints M₀) :
    w⁻¹ • z₀ ∈ unramifiedLattice A.levi ↔
      ∃ a ∈ (rationalPoints.map (j₀)).range, ∃ s : L, 0 ≤ ν (s : Ω) + 1 ∧
        (a * u₊ s)⁻¹ * w ∈ U := by
  constructor
  · intro hw
    let : IsAffine C.M.X.left := isAffine_of_isAffineHom C.M.X.hom
    obtain ⟨P, -⟩ := A.exists_splitting_stage
    obtain ⟨Q, -, hQ, hs, a, b, ha, hb⟩ := A.exists_pair_stage P g w
    have t' : A.PoleTarget x Z i (towerPoint Ω C.M a) := ha.symm ▸ t
    have hu : b⁻¹ • a • RationalLie.extend Q.K x ∈
        RationalLie.lattice (A.levi.baseChangeValued Q.K) := by
      rw [← towerImage_mem_iff A.levi A.reductive.smooth, ← mul_smul, towerImage_smul,
        map_mul, map_inv, ha, hb]
      rw [← towerImage_unramified_iff A.levi A.reductive.smooth, ← mul_smul, towerImage_smul,
        map_mul, map_inv] at hw
      exact hw
    obtain ⟨c, hc, k, hk⟩ := (t'.stage_support h hQ hs r N b).mp hu
    let s : L := ⟨(poleLift k : Q.K), Q.le_inertia (poleLift k : Q.K).property⟩
    refine ⟨pointAlong Q.le_inertia C.M c, ?_, s, Q.simple_pole_lift k, ?_⟩
    · obtain ⟨y, rfl⟩ := hc
      exact ⟨_, (pointAlong_map Q.le_inertia C.P.inclusion y).symm⟩
    · rw [← towerPoint_mem_modelPoints_iff, map_mul, map_inv, map_mul, towerPoint_pointAlong,
        unramifiedUpper_spec]
      rw [← towerPoint_stage_integral_iff, map_mul, map_inv, map_mul, upperAt_spec, hb] at hk
      exact hk
  · rintro ⟨a, ha, s, hs, hk⟩
    exact t.product_mem r N h ha hs hk

end PoleTarget
end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
