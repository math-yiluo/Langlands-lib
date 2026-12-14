import Langlands.Shimura.Unitary.KottwitzExtensionProduct
import Langlands.Shimura.Unitary.KottwitzProductConjugacy
import Langlands.Shimura.Unitary.KottwitzRegularChartFromCore

/-! # The regular stable fibres in common multiplier coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped WithZero

namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
private local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
private local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
private local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
private local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
private local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

attribute [local instance] liesOverPrime fibreTower
local notation "ChartPlaces" => FinitePlacesAbove K P
universe a
variable {A : Type a} [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n : ℕ} [NeZero n]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

local notation "R" => chart E n hp D
local notation "L" => D.scalarCoordinates.L
local notation "U" => D.field.Carrier
private local instance scalarTower : IsScalarTower ℚ (BaseField p) (U) :=
  IsScalarTower.of_algebraMap_eq' D.baseMap.comp_algebraMap.symm

attribute [local instance] completionModule FrobeniusExtension.upperScalarModule
  FrobeniusExtension.tensorReduced' FrobeniusExtension.tensorArtinian'

private local instance extensionTopology : TopologicalSpace (U) := D.localData.topology
private local instance extensionValuation : ValuativeRel (U) := D.localData.valuativeRel
private local instance extensionLocal : IsNonarchimedeanLocalField (U) := D.localData.localField

variable [Module.Finite ℚ A]

/-- The extension of a local point along the unramified field embedding. -/
def extendPoint : LocalPoints σ P →* σ.rationalInvolution.Points (U) :=
  σ.rationalInvolution.pointsMap D.baseMap

theorem extension_component (γ : LocalPoints σ P) (i : V) :
    (upperEquivalence c hp D (extendPoint D γ)).val i =
      ((R).relative i).baseChange ((baseEquivalence c hp D γ).val i) := by
  apply ((R).relative i).upper.matrixUnit_injective
  apply Units.ext
  apply (evaluateMatrix (n := n) hp D i).injective
  funext w
  ext j k
  rw [upperEquivalence_matrix, evaluate_upperMatrix]
  refine (extensionChart_baseChange c (U) γ.val.1.val (cmLabel ⟨i,w⟩) j k).trans ?_
  let m := entry (cmFibre i n hp) ((baseProduct c hp).matrix γ.val.1.val i) j k
  have h := upperCoefficients_tmul i n hp D m 1 w
  rw [map_one, pack_extend] at h
  exact h.symm

private theorem map_norm {G H : Type*} [Group G] [Group H] (f : G →* H) (τ : G →* G)
    (ρ : MulAut H) (h : ∀ x, f (τ x) = ρ (f x)) (d : ℕ) (x : G) :
    f (((List.range d).map fun i => τ^[i] x).prod) = orderedNorm ρ d (f x) := by
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  clear hi
  change f (τ^[i] x) = (ρ ^ i) (f x)
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', MulAut.mul_apply, Function.iterate_succ_apply', h, ih]

variable [IsScalarTower E K A] {θ : ℂ →+* PadicAlgCl p}
  (X : UnramifiedExtensionDatum.{u,v,a,t} c θ l)

local notation "D'" => X.extension
local notation "R'" => chart E n hp X.extension
local notation "e₀" => baseEquivalence c hp X.extension
local notation "eₑ" => upperEquivalence c hp X.extension

omit [IsScalarTower E K A] in
theorem norm_component (δ : X.ExtensionPoints) (i : V) :
    ((eₑ) (X.norm δ)).val i = ((R').relative i).norm (((eₑ) δ).val i) := by
  let f := (Pi.evalMonoidHom _ i).comp (((R').Jₑ .common).subtype.comp (eₑ).toMonoidHom)
  exact map_norm f X.twist ((R').relative i).action
    (fun x => congrArg (fun z : (R').Jₑ .common => z.val i)
      (upperEquivalence_twist c hp X.extension x)) l δ

theorem ordinary_fibre (γ : LocalPoints σ P) (hγ : IsRegularSemisimple X.geometric γ)
    (x : LocalPoints σ P) : IsStablyConjugate γ x ↔
      (e₀) x ∈ (R').ordinaryFibre .common ((e₀) γ) := by
  refine (geometric_conjugacy_iff X.geometric (baseEmbedding p) γ x hγ).trans
    ((baseProduct c hp).components_stable_iff ?_ γ x).symm
  exact MulEquiv.piUnits.injective.comp (Units.map_injective (baseProduct c hp).scalar.injective)

omit [IsScalarTower E K A] in
private theorem norm_component_iff (i : V) (x : ((R').relative i).base.G)
    (y : ((R').relative i).upper.G) :
    ((R').relative i).upper.IsStablyConjugate (((R').relative i).baseChange x)
      (((R').relative i).norm y) ↔ ((R').relative i).IsNormOf x y := by
  unfold SimilitudeModel.IsStablyConjugate UnramifiedSimilitudeDatum.IsNormOf
  rw [UnramifiedSimilitudeDatum.norm_multiplier]
  refine and_congr ?_ Iff.rfl
  let T := (R').relative i
  let : Nontrivial T.extension.L := Module.finrank_pos_iff.mp (T.cyclic.2.1.symm ▸ T.cyclic.pos)
  exact (Units.map_injective (f := (algebraMap (Ev i) T.extension.L).toMonoidHom)
    (algebraMap (Ev i) T.extension.L).injective).eq_iff (a := T.base.multiplier x) (b := T.scalarNorm (T.upper.multiplier y))

theorem norm_fibre (γ : LocalPoints σ P) (hγ : IsRegularSemisimple X.geometric γ)
    (δ : X.ExtensionPoints) : X.IsNormOf γ δ ↔
      (eₑ) δ ∈ (R').normFibre .common ((e₀) γ) := by
  have he : X.extensionGeometricPoints (extendPoint X.extension γ) = baseGeometricPoints γ := by
    have hb : (X.extension.embedding.restrictScalars ℚ).comp X.extension.baseMap = baseEmbedding p :=
      AlgHom.ext fun s => X.extension.embedding.commutes (baseFieldEquiv p s)
    unfold UnramifiedExtensionDatum.extensionGeometricPoints extendPoint baseGeometricPoints
    rw [← MonoidHom.comp_apply, ← AlgebraInvolution.pointsMap_comp, hb]
  unfold UnramifiedExtensionDatum.IsNormOf
  rw [← he]
  have hr := hγ
  unfold IsRegularSemisimple at hr
  rw [← he] at hr
  refine (geometric_conjugacy_iff X.geometric (X.extension.embedding.restrictScalars ℚ)
    (extendPoint X.extension γ) (X.norm δ) hr).trans ?_
  have hd : Function.Injective (upperProduct c hp X.extension).diagonal := by
    let : Nontrivial (∀ i, ((R').relative i).extension.L) := by
      obtain ⟨i⟩ : Nonempty (V) := inferInstance
      obtain ⟨j⟩ : Nonempty ((R').relative i).extension.I := inferInstance
      exact nontrivial_of_ne 1 0 (fun h => one_ne_zero (α := ((R').relative i).extension.B j)
        (congrFun (congrFun h i) j))
    exact MulEquiv.piUnits.injective.comp
      (Units.map_injective (upperProduct c hp X.extension).scalar.injective)
  refine ((upperProduct c hp X.extension).components_stable_iff hd (extendPoint X.extension γ) (X.norm δ)).symm.trans ?_
  change (∀ i, ((R').relative i).upper.IsStablyConjugate
    (((eₑ) (extendPoint X.extension γ)).val i) (((eₑ) (X.norm δ)).val i)) ↔
    ∀ i, ((R').relative i).IsNormOf (((e₀) γ).val i) (((eₑ) δ).val i)
  apply forall_congr'
  intro i
  rw [extension_component, norm_component]
  exact norm_component_iff c hp X i _ _

end Langlands.Shimura.KottwitzLocal.RelativeCM
