import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Shimura.Unitary.HarrisClozelAdelicTensorTopology
import Langlands.Shimura.Unitary.HarrisClozelUnitaryCentralizerVolumes
import Langlands.Shimura.Unitary.HarrisClozelFibreConjugation
import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.Shimura.Unitary.HarrisClozelRationalFibreClasses
import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology

/-! # Division and unitary centralizers of a regular unitary twisted norm

Let `δ` be a unit of the division algebra `A` whose twisted norm `a` is regular and equal to the
coordinates of a principal point `p` of the rational unitary group `G₀`, so that `a` is unitary.
The common twisted centralizer of the norm-one points of the twisted norm fibre of `δ` on the
division side and the centralizer of `p` in the norm-one adelic points of `G₀` both become, in
the coordinates `𝔸_E ⊗_E A`, the unitary centralizer of `1 ⊗ a`. This module builds the resulting
isomorphism of topological groups, shows that it matches the principal points on both sides, and
deduces that the two quotients by the principal points have the same volume. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Algebra Langlands.JacquetLanglands Langlands.BaseChange
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Generic

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]

/-- The restriction of an isomorphism of topological groups `G ≃ M` to a subgroup `C` of a
subgroup `N` of `G` and a subgroup `K` of `M` that it matches. -/
private def restrictSourceContinuousMulEquiv (e : G ≃ₜ* M) (N : Subgroup G) (C : Subgroup N)
    (K : Subgroup M) (hN : ∀ x : G, e x ∈ K → x ∈ N) (hC : ∀ x : N, e x ∈ K ↔ x ∈ C) :
    C ≃ₜ* K where
  toFun x := ⟨e ((x : N) : G), (hC x).2 x.property⟩
  invFun y := ⟨⟨e.symm y, hN _ (by rw [e.apply_symm_apply]; exact y.property)⟩,
    (hC _).1 (by
      show e (e.symm (y : M)) ∈ K
      rw [e.apply_symm_apply]
      exact y.property)⟩
  left_inv x := Subtype.ext (Subtype.ext (e.symm_apply_apply _))
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (_root_.map_mul e ((x : N) : G) ((y : N) : G))
  continuous_toFun :=
    (e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private theorem restrictSourceContinuousMulEquiv_apply (e : G ≃ₜ* M) (N : Subgroup G)
    (C : Subgroup N) (K : Subgroup M) (hN : ∀ x : G, e x ∈ K → x ∈ N)
    (hC : ∀ x : N, e x ∈ K ↔ x ∈ C) (x : C) :
    ((restrictSourceContinuousMulEquiv e N C K hN hC x : K) : M) = e ((x : N) : G) := rfl

/-- The restriction of an isomorphism of topological groups `G ≃ U`, with `U` a subgroup of `M`,
to a subgroup `C` of `G` and a subgroup `K` of `M` contained in `U` that it matches. -/
private def restrictTargetContinuousMulEquiv {U : Subgroup M} (e : G ≃ₜ* U) (C : Subgroup G)
    (K : Subgroup M) (hU : ∀ y : M, y ∈ K → y ∈ U) (hC : ∀ x : G, ((e x : U) : M) ∈ K ↔ x ∈ C) :
    C ≃ₜ* K where
  toFun x := ⟨e x, (hC x).2 x.property⟩
  invFun y := ⟨e.symm ⟨y, hU y y.property⟩, (hC _).1 (by
    show ((e (e.symm ⟨(y : M), hU y y.property⟩) : U) : M) ∈ K
    rw [e.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : G))
  right_inv y := Subtype.ext (by
    show ((e (e.symm ⟨(y : M), hU y y.property⟩) : U) : M) = y
    rw [e.apply_symm_apply])
  map_mul' x y := Subtype.ext (by
    show ((e ((x : G) * (y : G)) : U) : M) = ((e x : U) : M) * ((e y : U) : M)
    rw [_root_.map_mul, Subgroup.coe_mul])
  continuous_toFun :=
    ((continuous_subtype_val.comp e.continuous).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private theorem restrictTargetContinuousMulEquiv_apply {U : Subgroup M} (e : G ≃ₜ* U)
    (C : Subgroup G) (K : Subgroup M) (hU : ∀ y : M, y ∈ K → y ∈ U)
    (hC : ∀ x : G, ((e x : U) : M) ∈ K ↔ x ∈ C) (x : C) :
    ((restrictTargetContinuousMulEquiv e C K hU hC x : K) : M) = ((e x : U) : M) := rfl

end Generic

section Coordinates

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Hd" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "Γd" => rationalNormOneSubgroup F Gd
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "U₀" => (D.rationalInvolution.baseChange (Adeles ℚ)).unitary
local notation "U𝔸" => (D.involution.baseChange (Adeles E)).unitary
local notation "e₀" => rationalTensorAdelesEquiv E A

private local instance : TopologicalSpace (Adeles ℚ ⊗[ℚ] A) := moduleTopology (Adeles ℚ) _
private local instance : IsModuleTopology (Adeles ℚ) (Adeles ℚ ⊗[ℚ] A) := ⟨rfl⟩
private local instance : TopologicalSpace (Adeles E ⊗[E] A) := moduleTopology (Adeles E) _
private local instance : IsModuleTopology (Adeles E) (Adeles E ⊗[E] A) := ⟨rfl⟩
private local instance : TopologicalSpace (Adeles F ⊗[F] A) := moduleTopology (Adeles F) _
private local instance : IsModuleTopology (Adeles F) (Adeles F ⊗[F] A) := ⟨rfl⟩

/-! ### The division side -/

/-- The real-base tensor coordinates of the adelic points of the division group, as an
isomorphism of topological groups. -/
private def divisionCoordinates : Hd ≃ₜ* (Adeles E ⊗[E] A)ˣ :=
  (FiniteAlgebraUnits.affinePointsContinuousEquiv (Module.finBasis F A) (R := Adeles F)).trans
    (adelicTensorUnitsEquiv (divisionTensorAdelesEquiv E F A).toRingEquiv
      (fun x a => divisionTensorAdelesEquiv_tmul x a)).symm

private theorem divisionCoordinates_apply (x : Hd) :
    divisionCoordinates (E := E) (F := F) (A := A) x = coord x := rfl

private theorem mem_divisionAdelicTwistedCentralizer (b z : Hd) :
    z ∈ twistedCentralizer (divisionAdelicInvolutionContinuous D) b ↔
      coord z ∈ twistedCentralizer (s).inverseUnits (coord b) := by
  have he : coord (divisionAdelicInvolutionContinuous D z) = (s).inverseUnits (coord z) :=
    divisionAdelicTensorUnitsEquiv_involution D z
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  change z⁻¹ * b * divisionAdelicInvolutionContinuous D z = b ↔ _
  rw [← he, ← map_inv coord z, ← _root_.map_mul, ← _root_.map_mul, (coord).injective.eq_iff]

/-- The adelic points of the division group whose coordinates lie in the twisted centralizer of
`1 ⊗ δ` have norm one. -/
private theorem mem_normOne_of_coordinates (hG : IsConnectedReductive Gd) (δ : Aˣ) (x : Hd)
    (hx : coord x ∈ twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ)) :
    x ∈ Nd := by
  refine divisionTwistedCentralizer_le_normOne D (isDivision_of_divisionRing D) hG
    ((coord).symm (baseChangeUnit (Adeles E) δ)) ?_
  rw [mem_divisionAdelicTwistedCentralizer D, MulEquiv.apply_symm_apply]
  exact hx

omit [Algebra.IsCentral F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)] in
private theorem divisionCoordinates_mem_iff (δ : Aˣ) (x : Nd) :
    divisionCoordinates (E := E) (F := F) (A := A) (x : Hd) ∈
        twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ) ↔
      x ∈ divisionNormOneFibreCentralizer D δ :=
  Iff.rfl

/-- The common twisted centralizer of the norm-one fibre of `δ` in its coordinates. -/
private def divisionCentralizerCoordinates (hG : IsConnectedReductive Gd) (δ : Aˣ) :
    divisionNormOneFibreCentralizer D δ ≃ₜ*
      twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ) :=
  restrictSourceContinuousMulEquiv divisionCoordinates Nd (divisionNormOneFibreCentralizer D δ)
    (twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ))
    (mem_normOne_of_coordinates D hG δ) (divisionCoordinates_mem_iff D δ)

private theorem divisionCentralizerCoordinates_apply (hG : IsConnectedReductive Gd) (δ : Aˣ)
    (z : divisionNormOneFibreCentralizer D δ) :
    ((divisionCentralizerCoordinates D hG δ z : twistedCentralizer (s).inverseUnits
      (baseChangeUnit (Adeles E) δ)) : (Adeles E ⊗[E] A)ˣ) = coord ((z : Nd) : Hd) :=
  restrictSourceContinuousMulEquiv_apply _ _ _ _ _ _ z

/-- A norm-one point of the division group is principal exactly when its coordinates are
`1 ⊗ g` for a unit `g` of `A`. -/
private theorem mem_divisionRational_iff (z : Nd) :
    z ∈ Γd ↔ ∃ g : Aˣ, coord (z : Hd) = baseChangeUnit (Adeles E) g := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨_, divisionAdelicTensorUnitsEquiv_rational q⟩
  · rintro ⟨g, hg⟩
    refine ⟨(divisionRationalUnitsEquiv A).symm g, Subtype.ext ?_⟩
    apply (coord).injective
    rw [rationalNormOne_val, divisionAdelicTensorUnitsEquiv_rational, MulEquiv.apply_symm_apply,
      hg]

/-! ### The unitary side -/

/-- The comparison `𝔸_ℚ ⊗_ℚ A ≃ 𝔸_E ⊗_E A` on units, as an isomorphism of topological
groups. -/
private def rationalAdelicUnits : (Adeles ℚ ⊗[ℚ] A)ˣ ≃ₜ* (Adeles E ⊗[E] A)ˣ :=
  haveI : FiniteDimensional E A := Module.Finite.trans F A
  adelicTensorUnitsEquiv (rationalTensorAdelesEquiv E A).toRingEquiv
    (rationalTensorAdelesEquiv_tmul E A)

omit [Algebra.IsCentral F A] in
private theorem rationalAdelicUnits_mem_unitary_iff (t : (Adeles ℚ ⊗[ℚ] A)ˣ) :
    rationalAdelicUnits (F := F) t ∈ U𝔸 ↔ t ∈ U₀ := by
  rw [AlgebraInvolution.mem_unitary_iff, AlgebraInvolution.mem_unitary_iff]
  change e₀ (t : Adeles ℚ ⊗[ℚ] A) *
      D.involution.baseChange (Adeles E) (e₀ (t : Adeles ℚ ⊗[ℚ] A)) = 1 ↔ _
  rw [← rationalTensorAdelesEquiv_baseChange, ← _root_.map_mul]
  exact map_eq_one_iff _ (e₀).injective

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra.IsCentral F A] in
private theorem baseChangeUnit_adeles_injective :
    Function.Injective (baseChangeUnit (k := E) (Adeles E) : Aˣ →* (Adeles E ⊗[E] A)ˣ) :=
  Units.map_injective
    (Algebra.TensorProduct.includeRight_injective (AdeleRing.algebraMap_injective (𝓞 E) E))

variable (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

include hG₀

private theorem mem_normOne (x : H₀) : x ∈ N₀ := by
  rw [rationalUnitaryNormOneSubgroup_eq_top D (isDivision_of_divisionRing D) hG₀]
  exact Subgroup.mem_top _

/-- The norm-one points of `G₀` in the coordinates `𝔸_ℚ ⊗_ℚ A`, as an isomorphism of
topological groups onto the unitary units. -/
private def normOneCoordinates : N₀ ≃ₜ* U₀ :=
  let ψ := AlgebraInvolution.SchemeModel.unitaryAffinePointsContinuousEquiv (S := Adeles ℚ)
    D.rationalBasis D.rationalInvolution
  let u := D.rationalUnitaryAffinePointsEquiv (CommAlgCat.of ℚ (Adeles ℚ))
  { toFun := fun x => u (x : H₀)
    invFun := fun y => ⟨u.symm y, mem_normOne D hG₀ _⟩
    left_inv := fun x => Subtype.ext (u.symm_apply_apply (x : H₀))
    right_inv := fun y => u.apply_symm_apply y
    map_mul' := fun x y => map_mul u (x : H₀) (y : H₀)
    continuous_toFun := ψ.continuous.comp continuous_subtype_val
    continuous_invFun := ψ.symm.continuous.subtype_mk _ }

private theorem map_normOneCoordinates (x : N₀) :
    rationalAdelicUnits (F := F) ((normOneCoordinates D hG₀ x : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      ((unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ x : U𝔸) :
        (Adeles E ⊗[E] A)ˣ) :=
  Units.ext (unitaryAdelicEquiv_val D (x : H₀)).symm

/-- The coordinates of the norm-one points of `G₀` in `𝔸_E ⊗_E A`, as an isomorphism of
topological groups onto the unitary units. -/
private def unitaryCoordinates : N₀ ≃ₜ* U𝔸 :=
  (normOneCoordinates D hG₀).trans
    (Langlands.QuotientIntegration.subgroupContinuousMulEquiv (rationalAdelicUnits (F := F)) U₀ U𝔸
      (rationalAdelicUnits_mem_unitary_iff D))

private theorem unitaryCoordinates_apply (x : N₀) :
    unitaryCoordinates D hG₀ x = unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ x :=
  Subtype.ext (map_normOneCoordinates D hG₀ x)

/-- A norm-one point of `G₀` is principal exactly when its coordinates are `1 ⊗ g` for a unit
`g` of `A`. -/
private theorem mem_unitaryRational_iff (x : N₀) :
    x ∈ Γ₀ ↔ ∃ g : Aˣ, ((unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ x : U𝔸) :
      (Adeles E ⊗[E] A)ˣ) = baseChangeUnit (Adeles E) g := by
  constructor
  · intro hx
    exact ⟨_, unitaryNormOneEquiv_rational D (isDivision_of_divisionRing D) hG₀ ⟨x, hx⟩⟩
  · rintro ⟨g, hE⟩
    have hgu : g ∈ D.involution.unitary := by
      have h1 : baseChangeUnit (Adeles E) g ∈ U𝔸 :=
        hE ▸ (unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ x).2
      rw [← (D.involution.baseChange (Adeles E)).leftGram_eq_one_iff,
        leftGram_baseChangeUnit D.toSecondKindInvolution (Adeles E) g] at h1
      rw [← D.involution.leftGram_eq_one_iff]
      exact baseChangeUnit_adeles_injective (h1.trans (_root_.map_one _).symm)
    have hmem : (x : H₀) ∈ AdelicGroupPoints.rationalSubgroup ℚ G₀ :=
      (mem_rationalSubgroup_iff_unitaryAdelicEquiv D (x : H₀)).mpr ⟨⟨g, hgu⟩, hE⟩
    obtain ⟨q, hq⟩ := hmem
    exact ⟨q, Subtype.ext hq⟩

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

/-- If the coordinates of `p` are the twisted norm of `δ`, a norm-one point of `G₀` centralizes
`p` exactly when its coordinates lie in the twisted centralizer of `1 ⊗ δ`. -/
private theorem mem_unitaryCentralizer_iff (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (y : N₀) :
    y ∈ twistedCentralizer (MonoidHom.id N₀) (p : N₀) ↔
      ((unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ y : U𝔸) :
        (Adeles E ⊗[E] A)ˣ) ∈ twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ) := by
  have ha : D.involution.twistedNorm δ ∈ D.involution.unitary := hp ▸ (rationalNormOneEquiv D p).2
  let f : N₀ →* (Adeles E ⊗[E] A)ˣ :=
    (U𝔸).subtype.comp (unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀).toMonoidHom
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀).injective
  have hfp : f (p : N₀) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) := by
    rw [twistedNorm_baseChange (Adeles E) D.involution δ, ← hp]
    exact unitaryNormOneEquiv_rational D (isDivision_of_divisionRing D) hG₀ p
  rw [twistedCentralizer_eq_unitaryCentralizer_regularNorm_baseChange σ δ (Adeles E) ha _ rfl,
    Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, mem_twistedCentralizer]
  change (y⁻¹ * (p : N₀) * y = (p : N₀)) ↔
    f y ∈ U𝔸 ∧ f y * (s).twistedNorm (baseChangeUnit (Adeles E) δ) =
      (s).twistedNorm (baseChangeUnit (Adeles E) δ) * f y
  rw [← hfp, ← _root_.map_mul, ← _root_.map_mul, hf.eq_iff, mul_assoc, inv_mul_eq_iff_eq_mul,
    eq_comm]
  exact ⟨fun h => ⟨(unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ y).2, h⟩,
    fun h => h.2⟩

private theorem twistedNorm_mem_unitary_of_principal (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    D.involution.twistedNorm δ ∈ D.involution.unitary :=
  hp ▸ (rationalNormOneEquiv D p).2

omit hG₀ in
private theorem mem_unitary_of_mem_twistedCentralizer
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) (y : (Adeles E ⊗[E] A)ˣ)
    (hy : y ∈ twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ)) : y ∈ U𝔸 :=
  (Subgroup.mem_inf.mp
    ((twistedCentralizer_eq_unitaryCentralizer_regularNorm_baseChange σ δ (Adeles E) ha _
      rfl).le hy)).1

private theorem unitaryCoordinates_mem_iff (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (y : N₀) :
    ((unitaryCoordinates D hG₀ y : U𝔸) : (Adeles E ⊗[E] A)ˣ) ∈
        twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ) ↔
      y ∈ twistedCentralizer (MonoidHom.id N₀) (p : N₀) := by
  rw [unitaryCoordinates_apply, mem_unitaryCentralizer_iff D hG₀ δ p hp]

/-- The centralizer of `p` in its coordinates. -/
private def unitaryCentralizerCoordinates (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    twistedCentralizer (MonoidHom.id N₀) (p : N₀) ≃ₜ*
      twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ) :=
  restrictTargetContinuousMulEquiv (unitaryCoordinates D hG₀)
    (twistedCentralizer (MonoidHom.id N₀) (p : N₀))
    (twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ))
    (mem_unitary_of_mem_twistedCentralizer D δ
      (twistedNorm_mem_unitary_of_principal D hG₀ δ p hp))
    (unitaryCoordinates_mem_iff D hG₀ δ p hp)

private theorem unitaryCentralizerCoordinates_apply (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (y : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    ((unitaryCentralizerCoordinates D hG₀ δ p hp y : twistedCentralizer (s).inverseUnits
      (baseChangeUnit (Adeles E) δ)) : (Adeles E ⊗[E] A)ˣ) =
      ((unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ (y : N₀) : U𝔸) :
        (Adeles E ⊗[E] A)ˣ) :=
  (restrictTargetContinuousMulEquiv_apply _ _ _ _ _ y).trans
    (congrArg Subtype.val (unitaryCoordinates_apply D hG₀ (y : N₀)))

/-! ### The comparison -/

/-- **The division and unitary centralizers.** Let `δ` be a unit of `A` with regular twisted norm
`a`, and `p` a principal point of `G₀` with coordinates `a`. The common twisted centralizer of the
norm-one points of the twisted norm fibre of `δ` in the division group and the centralizer of `p`
in the norm-one adelic points of `G₀` are isomorphic topological groups, by the map that preserves
coordinates in `𝔸_E ⊗_E A`. -/
def divisionUnitaryCentralizerEquiv (hG : IsConnectedReductive Gd) (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ) :
    divisionNormOneFibreCentralizer D δ ≃ₜ* twistedCentralizer (MonoidHom.id N₀) (p : N₀) :=
  (divisionCentralizerCoordinates D hG δ).trans (unitaryCentralizerCoordinates D hG₀ δ p hp).symm

/-- The isomorphism `divisionUnitaryCentralizerEquiv` preserves coordinates in
`𝔸_E ⊗_E A`. -/
theorem unitaryNormOneEquiv_divisionUnitaryCentralizerEquiv (hG : IsConnectedReductive Gd)
    (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (z : divisionNormOneFibreCentralizer D δ) :
    ((unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀
      ((divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp z :
        twistedCentralizer (MonoidHom.id N₀) (p : N₀)) : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      coord ((z : Nd) : Hd) := by
  have h := unitaryCentralizerCoordinates_apply D hG₀ δ p hp
    ((unitaryCentralizerCoordinates D hG₀ δ p hp).symm (divisionCentralizerCoordinates D hG δ z))
  rw [ContinuousMulEquiv.apply_symm_apply, divisionCentralizerCoordinates_apply] at h
  exact h.symm

/-- The isomorphism `divisionUnitaryCentralizerEquiv` matches the principal points. -/
theorem divisionUnitaryCentralizerEquiv_mem_rational_iff (hG : IsConnectedReductive Gd)
    (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (z : divisionNormOneFibreCentralizer D δ) :
    ((divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp z :
      twistedCentralizer (MonoidHom.id N₀) (p : N₀)) : N₀) ∈ Γ₀ ↔ (z : Nd) ∈ Γd := by
  rw [mem_unitaryRational_iff D hG₀, mem_divisionRational_iff (E := E),
    unitaryNormOneEquiv_divisionUnitaryCentralizerEquiv]

/-- **Equal volumes.** If `νΓ` on `(Γ_d ∩ C_d) \ C_d` is compatible with a measure `μC` on the
division centralizer `C_d` and counting measure, then some `νΓ'` on `(Γ₀ ∩ C(p)) \ C(p)` is
compatible with the image of `μC` under `divisionUnitaryCentralizerEquiv` and counting measure,
and has the same total mass. -/
theorem exists_isCompatible_divisionUnitaryCentralizer (hG : IsConnectedReductive Gd) (p : Γ₀)
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    [MeasurableSpace (LeftQuotient ((Γd).subgroupOf (divisionNormOneFibreCentralizer D δ)))]
    [BorelSpace (LeftQuotient ((Γd).subgroupOf (divisionNormOneFibreCentralizer D δ)))]
    [MeasurableSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) (p : N₀))))]
    [BorelSpace (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) (p : N₀))))]
    (μC : Measure (divisionNormOneFibreCentralizer D δ))
    (νΓ : Measure (LeftQuotient ((Γd).subgroupOf (divisionNormOneFibreCentralizer D δ))))
    (hνΓ : IsCompatible ((Γd).subgroupOf (divisionNormOneFibreCentralizer D δ)) μC
      Measure.count νΓ) :
    ∃ νΓ' : Measure (LeftQuotient ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) (p : N₀)))),
      IsCompatible ((Γ₀).subgroupOf (twistedCentralizer (MonoidHom.id N₀) (p : N₀)))
        (Measure.map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) μC) Measure.count νΓ' ∧
      νΓ' Set.univ = νΓ Set.univ :=
  exists_isCompatible_count_map (divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp) _ _
    (fun z => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact divisionUnitaryCentralizerEquiv_mem_rational_iff D hG₀ δ hG p hp z)
    μC νΓ hνΓ

end Coordinates

end Langlands.Shimura.HarrisClozel
