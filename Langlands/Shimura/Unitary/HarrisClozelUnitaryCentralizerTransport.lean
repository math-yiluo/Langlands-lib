import Langlands.Shimura.Unitary.HarrisClozelUnitaryTraceGramClasses
import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.Shimura.Unitary.HarrisUnitaryPointTopology
import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # Transport of unitary centralizers along conjugation

Let `a` be a regular unitary twisted norm in a division algebra `A` with an involution of the
second kind. After any extension of scalars `R`, the units of `R ⊗_E A` commuting with `1 ⊗ a`
commute with each other. If `x⁻¹ (1 ⊗ a) x` is unitary, conjugation by `x` therefore carries the
unitary centralizer of `1 ⊗ a` isomorphically onto that of `x⁻¹ (1 ⊗ a) x`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme
open Langlands.Algebra Langlands.ClassFieldTheory.Global
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Algebra

universe u

variable {E F A : Type u} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]
  (R : Type u) [CommRing R] [Algebra E R]

set_option hygiene false in
local notation "s" => σ.involution
set_option hygiene false in
local notation "a" => (s).twistedNorm δ
set_option hygiene false in
local notation "C" => (s).normCentralizer δ
set_option hygiene false in
local notation "sR" => (s).baseChange R
set_option hygiene false in
local notation "aR" => baseChangeUnit (k := E) R ((s).twistedNorm δ)

private local instance : Field C := regularNormCentralizerField σ δ hreg.out

private theorem tensor_mul_comm (z w : R ⊗[E] C) : z * w = w * z := by
  induction z using TensorProduct.inductionOn with
  | tmul r c =>
    induction w using TensorProduct.inductionOn with
    | tmul r' c' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm r r',
        mul_comm c c']
    | add w w' h h' => rw [mul_add, add_mul, h, h']
  | add z z' h h' => rw [add_mul, mul_add, h, h']

private theorem mem_centralizer_of_commute {X : R ⊗[E] A} (hX : Commute X ((aR : (R ⊗[E] A)ˣ) : R ⊗[E] A)) :
    X ∈ Subalgebra.centralizer R {(1 : R) ⊗ₜ[E] (a : A)} := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro g rfl
  exact hX.eq.symm

/-- **The extended centralizer is commutative.** Two elements of `R ⊗_E A` that commute with
`1 ⊗ a` commute with each other. -/
theorem commute_of_commute_baseChangeUnit {X Y : R ⊗[E] A} (hX : Commute X ((aR : (R ⊗[E] A)ˣ) : R ⊗[E] A))
    (hY : Commute Y ((aR : (R ⊗[E] A)ˣ) : R ⊗[E] A)) : Commute X Y := by
  let e := Langlands.CentralSimple.baseChangeElementCentralizer (F := E) R (a : A)
  obtain ⟨z, hz⟩ := e.surjective ⟨X, mem_centralizer_of_commute σ δ R hX⟩
  obtain ⟨w, hw⟩ := e.surjective ⟨Y, mem_centralizer_of_commute σ δ R hY⟩
  have h := congrArg (fun t => (e t).val) (tensor_mul_comm σ δ R z w)
  simp only [_root_.map_mul, hz, hw, Subalgebra.coe_mul] at h
  exact h

/-- The units of `R ⊗_E A` commuting with a conjugate `x⁻¹ (1 ⊗ a) x` commute with each
other. -/
theorem units_commute_of_commute_conj (x : (R ⊗[E] A)ˣ) {X Y : (R ⊗[E] A)ˣ}
    (hX : Commute X (x⁻¹ * aR * x)) (hY : Commute Y (x⁻¹ * aR * x)) : Commute X Y := by
  have key : ∀ {Z : (R ⊗[E] A)ˣ}, Commute Z (x⁻¹ * aR * x) →
      Commute ((x * Z * x⁻¹ : (R ⊗[E] A)ˣ) : R ⊗[E] A) ((aR : (R ⊗[E] A)ˣ) : R ⊗[E] A) := by
    intro Z hZ
    apply Commute.units_val
    have h := hZ.eq
    show x * Z * x⁻¹ * aR = aR * (x * Z * x⁻¹)
    calc x * Z * x⁻¹ * aR = x * (Z * (x⁻¹ * aR * x)) * x⁻¹ := by group
      _ = x * ((x⁻¹ * aR * x) * Z) * x⁻¹ := by rw [h]
      _ = aR * (x * Z * x⁻¹) := by group
  have hc := Commute.units_of_val (commute_of_commute_baseChangeUnit σ δ R (key hX) (key hY))
  have h := hc.eq
  show X * Y = Y * X
  calc X * Y = x⁻¹ * ((x * X * x⁻¹) * (x * Y * x⁻¹)) * x := by group
    _ = x⁻¹ * ((x * Y * x⁻¹) * (x * X * x⁻¹)) * x := by rw [h]
    _ = Y * X := by group

/-- If `x⁻¹ (1 ⊗ a) x` is unitary, conjugation by `x` carries a unitary unit commuting with
`1 ⊗ a` to a unitary unit. -/
theorem conj_mem_unitary_of_commute (ha : σ.involution.twistedNorm δ ∈ σ.involution.unitary)
    {x t : (R ⊗[E] A)ˣ}
    (hx : x⁻¹ * aR * x ∈ (sR).unitary) (ht : t ∈ (sR).unitary) (htc : Commute t aR) :
    x⁻¹ * t * x ∈ (sR).unitary := by
  have haR : aR ∈ (sR).unitary := baseChangeUnit_mem_unitary σ R ha
  have hg : Commute ((sR).leftGram x) aR :=
    ((sR).conj_mem_unitary_iff_leftGram_commute haR x).mp hx
  have hgt : Commute ((sR).leftGram x) t := by
    have h := Commute.units_of_val (commute_of_commute_baseChangeUnit σ δ R
      (Commute.units_val hg) (Commute.units_val htc))
    exact h
  exact ((sR).conj_mem_unitary_iff_leftGram_commute ht x).mpr hgt

/-- If `x⁻¹ (1 ⊗ a) x` is unitary, conjugation by `x⁻¹` carries a unitary unit commuting with
`x⁻¹ (1 ⊗ a) x` to a unitary unit. -/
theorem conj_inv_mem_unitary_of_commute (ha : σ.involution.twistedNorm δ ∈ σ.involution.unitary)
    {x t : (R ⊗[E] A)ˣ} (hx : x⁻¹ * aR * x ∈ (sR).unitary) (ht : t ∈ (sR).unitary)
    (htc : Commute t (x⁻¹ * aR * x)) : x * t * x⁻¹ ∈ (sR).unitary := by
  have haR : aR ∈ (sR).unitary := baseChangeUnit_mem_unitary σ R ha
  have h1 : x⁻¹⁻¹ * (x⁻¹ * aR * x) * x⁻¹ ∈ (sR).unitary := by
    rw [show x⁻¹⁻¹ * (x⁻¹ * aR * x) * x⁻¹ = aR by group]
    exact haR
  have hg : Commute ((sR).leftGram x⁻¹) (x⁻¹ * aR * x) :=
    ((sR).conj_mem_unitary_iff_leftGram_commute hx x⁻¹).mp h1
  have hgt : Commute ((sR).leftGram x⁻¹) t := units_commute_of_commute_conj σ δ R x hg htc
  have h := ((sR).conj_mem_unitary_iff_leftGram_commute ht x⁻¹).mpr hgt
  rwa [inv_inv] at h

end Algebra

section Generic

variable {M : Type*} [Group M] [TopologicalSpace M] [ContinuousMul M] (U : Subgroup M)

private theorem mem_centralizer_subgroup_iff (p t : U) :
    t ∈ twistedCentralizer (MonoidHom.id U) p ↔ (t : M) * p = p * t := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff, Subtype.ext_iff]
  rfl

private theorem conj_mem_centralizer (c : M) {p p' : U} (hp : (p' : M) = c⁻¹ * p * c) (t : U)
    (ht : t ∈ twistedCentralizer (MonoidHom.id U) p) (hc : c⁻¹ * (t : M) * c ∈ U) :
    (⟨c⁻¹ * (t : M) * c, hc⟩ : U) ∈ twistedCentralizer (MonoidHom.id U) p' := by
  rw [mem_centralizer_subgroup_iff]
  have h := (mem_centralizer_subgroup_iff U p t).mp ht
  change c⁻¹ * (t : M) * c * p' = p' * (c⁻¹ * (t : M) * c)
  rw [hp]
  calc c⁻¹ * (t : M) * c * (c⁻¹ * p * c) = c⁻¹ * ((t : M) * p) * c := by group
    _ = c⁻¹ * (p * (t : M)) * c := by rw [h]
    _ = c⁻¹ * p * c * (c⁻¹ * (t : M) * c) := by group

private theorem conj_inv_mem_centralizer (c : M) {p p' : U} (hp : (p' : M) = c⁻¹ * p * c)
    (t : U) (ht : t ∈ twistedCentralizer (MonoidHom.id U) p') (hc : c * (t : M) * c⁻¹ ∈ U) :
    (⟨c * (t : M) * c⁻¹, hc⟩ : U) ∈ twistedCentralizer (MonoidHom.id U) p := by
  rw [mem_centralizer_subgroup_iff]
  have h := (mem_centralizer_subgroup_iff U p' t).mp ht
  have hp2 : (p : M) = c * p' * c⁻¹ := by rw [hp]; group
  change c * (t : M) * c⁻¹ * p = p * (c * (t : M) * c⁻¹)
  rw [hp2]
  calc c * (t : M) * c⁻¹ * (c * p' * c⁻¹) = c * ((t : M) * p') * c⁻¹ := by group
    _ = c * (p' * (t : M)) * c⁻¹ := by rw [h]
    _ = c * p' * c⁻¹ * (c * (t : M) * c⁻¹) := by group

/-- **Conjugation of centralizers by an element outside the subgroup.** Let `U` be a subgroup
of a topological group `M`, `c ∈ M` and `p, p' ∈ U` with `p' = c⁻¹ p c`. If conjugation by `c`
keeps in `U` the elements of `U` commuting with `p`, and conjugation by `c⁻¹` keeps in `U` the
elements of `U` commuting with `p'`, then `t ↦ c⁻¹ t c` is an isomorphism of topological groups
from the centralizer of `p` in `U` onto the centralizer of `p'` in `U`. -/
def subgroupCentralizerConj (c : M) {p p' : U} (hp : (p' : M) = c⁻¹ * p * c)
    (hfwd : ∀ t : U, (t : M) * p = p * t → c⁻¹ * (t : M) * c ∈ U)
    (hbwd : ∀ t : U, (t : M) * p' = p' * t → c * (t : M) * c⁻¹ ∈ U) :
    twistedCentralizer (MonoidHom.id U) p ≃ₜ* twistedCentralizer (MonoidHom.id U) p' :=
  let φ : twistedCentralizer (MonoidHom.id U) p ≃* twistedCentralizer (MonoidHom.id U) p' :=
    { toFun := fun t => ⟨⟨c⁻¹ * ((t : U) : M) * c,
          hfwd t ((mem_centralizer_subgroup_iff U p t).mp t.2)⟩,
        conj_mem_centralizer U c hp t t.2 _⟩
      invFun := fun t => ⟨⟨c * ((t : U) : M) * c⁻¹,
          hbwd t ((mem_centralizer_subgroup_iff U p' t).mp t.2)⟩,
        conj_inv_mem_centralizer U c hp t t.2 _⟩
      left_inv := fun t => Subtype.ext (Subtype.ext (by
        change c * (c⁻¹ * ((t : U) : M) * c) * c⁻¹ = ((t : U) : M)
        group))
      right_inv := fun t => Subtype.ext (Subtype.ext (by
        change c⁻¹ * (c * ((t : U) : M) * c⁻¹) * c = ((t : U) : M)
        group))
      map_mul' := fun t t' => Subtype.ext (Subtype.ext (by
        change c⁻¹ * (((t : U) : M) * ((t' : U) : M)) * c =
          c⁻¹ * ((t : U) : M) * c * (c⁻¹ * ((t' : U) : M) * c)
        group)) }
  { toMulEquiv := φ
    continuous_toFun :=
      (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const).subtype_mk _).subtype_mk _
    continuous_invFun :=
      (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
        continuous_const).subtype_mk _).subtype_mk _ }

@[simp] theorem subgroupCentralizerConj_apply_coe (c : M) {p p' : U}
    (hp : (p' : M) = c⁻¹ * p * c)
    (hfwd : ∀ t : U, (t : M) * p = p * t → c⁻¹ * (t : M) * c ∈ U)
    (hbwd : ∀ t : U, (t : M) * p' = p' * t → c * (t : M) * c⁻¹ ∈ U)
    (t : twistedCentralizer (MonoidHom.id U) p) :
    (((subgroupCentralizerConj U c hp hfwd hbwd t : twistedCentralizer (MonoidHom.id U) p') :
      U) : M) = c⁻¹ * ((t : U) : M) * c := rfl

end Generic

section Adelic

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "U₀" => (D.rationalInvolution.baseChange (Adeles ℚ)).unitary
local notation "U𝔸" => (D.involution.baseChange (Adeles E)).unitary
local notation "e₀" => rationalTensorAdelesEquiv E A
local notation "m₀" => Units.map (rationalTensorAdelesEquiv E A).toMonoidHom

private local instance : TopologicalSpace (Adeles ℚ ⊗[ℚ] A) := moduleTopology (Adeles ℚ) _
private local instance : IsModuleTopology (Adeles ℚ) (Adeles ℚ ⊗[ℚ] A) := ⟨rfl⟩
private theorem isTopologicalRing_tensor (K : Type) [Field K] [NumberField K] [Algebra K A]
    [FiniteDimensional K A] [IsScalarTower ℚ K A] : IsTopologicalRing (Adeles ℚ ⊗[ℚ] A) := by
  have : Module.Finite ℚ A := Module.Finite.trans K A
  exact IsModuleTopology.isTopologicalRing (Adeles ℚ) _

include hG₀ in
private theorem mem_normOne (x : H₀) : x ∈ N₀ := by
  rw [rationalUnitaryNormOneSubgroup_eq_top D (isDivision_of_divisionRing D) hG₀]
  exact Subgroup.mem_top _

/-- The norm-one points of `G₀` in the coordinates `𝔸_ℚ ⊗_ℚ A`, as an isomorphism of
topological groups onto the unitary units, which carry the subspace topology of the module
topology. -/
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
    m₀ ((normOneCoordinates D hG₀ x : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      ((unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀ x : U𝔸) :
        (Adeles E ⊗[E] A)ˣ) :=
  Units.ext (unitaryAdelicEquiv_val D (x : H₀)).symm

private theorem map_mem_unitary_iff (t : (Adeles ℚ ⊗[ℚ] A)ˣ) : m₀ t ∈ U𝔸 ↔ t ∈ U₀ := by
  rw [AlgebraInvolution.mem_unitary_iff, AlgebraInvolution.mem_unitary_iff]
  change e₀ (t : Adeles ℚ ⊗[ℚ] A) *
      D.involution.baseChange (Adeles E) (e₀ (t : Adeles ℚ ⊗[ℚ] A)) = 1 ↔ _
  rw [← rationalTensorAdelesEquiv_baseChange, ← _root_.map_mul]
  exact map_eq_one_iff _ (e₀).injective

private theorem map_baseChangeUnit (y : Aˣ) :
    Units.map (rationalTensorAdelesEquiv E A).toMonoidHom (baseChangeUnit (k := ℚ) (Adeles ℚ) y) =
      baseChangeUnit (Adeles E) y := by
  apply Units.ext
  change e₀ ((1 : Adeles ℚ) ⊗ₜ[ℚ] (y : A)) = (1 : Adeles E) ⊗ₜ[E] (y : A)
  rw [rationalTensorAdelesEquiv_tmul, _root_.map_one]

private theorem baseChangeUnit_adeles_injective :
    Function.Injective (baseChangeUnit (k := E) (Adeles E) : Aˣ →* (Adeles E ⊗[E] A)ˣ) :=
  Units.map_injective
    (Algebra.TensorProduct.includeRight_injective (AdeleRing.algebraMap_injective (𝓞 E) E))

private theorem normOneCoordinates_rational (p : Γ₀) :
    ((normOneCoordinates D hG₀ p : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      baseChangeUnit (Adeles ℚ) ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) := by
  apply Units.map_injective (f := (rationalTensorAdelesEquiv E A).toMonoidHom) (e₀).injective
  rw [map_normOneCoordinates, map_baseChangeUnit]
  exact unitaryNormOneEquiv_rational D (isDivision_of_divisionRing D) hG₀ p

private theorem mem_rational_iff (x : N₀) :
    x ∈ Γ₀ ↔ ∃ g : Aˣ, ((normOneCoordinates D hG₀ x : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      baseChangeUnit (Adeles ℚ) g := by
  constructor
  · intro hx
    exact ⟨_, normOneCoordinates_rational D hG₀ ⟨x, hx⟩⟩
  · rintro ⟨g, hg⟩
    have hE := congrArg m₀ hg
    rw [map_normOneCoordinates, map_baseChangeUnit] at hE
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

private theorem coordinates_conj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) :
    ((normOneCoordinates D hG₀ p' : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      (baseChangeUnit (Adeles ℚ) y)⁻¹ * ((normOneCoordinates D hG₀ p : U₀) :
        (Adeles ℚ ⊗[ℚ] A)ˣ) * baseChangeUnit (Adeles ℚ) y := by
  rw [normOneCoordinates_rational, normOneCoordinates_rational, hp, hp', _root_.map_mul,
    _root_.map_mul, _root_.map_inv]

private theorem conj_mem_of_commute (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) (t : U₀)
    (ht : (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (normOneCoordinates D hG₀ p : U₀) =
      (normOneCoordinates D hG₀ p : U₀) * t) :
    (baseChangeUnit (Adeles ℚ) y)⁻¹ * (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * baseChangeUnit (Adeles ℚ) y ∈
      U₀ := by
  have ha : D.involution.twistedNorm δ ∈ D.involution.unitary :=
    hp ▸ (rationalNormOneEquiv D p).2
  rw [← map_mem_unitary_iff D, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    map_baseChangeUnit]
  have hpE : m₀ ((normOneCoordinates D hG₀ p : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      baseChangeUnit (Adeles E) (D.involution.twistedNorm δ) := by
    rw [normOneCoordinates_rational, hp, map_baseChangeUnit]
  have htc : Commute (m₀ (t : (Adeles ℚ ⊗[ℚ] A)ˣ))
      (baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)) := by
    have h := congrArg m₀ ht
    rw [_root_.map_mul, _root_.map_mul, hpE] at h
    exact h
  have hx : (baseChangeUnit (Adeles E) y)⁻¹ *
      baseChangeUnit (Adeles E) (D.involution.twistedNorm δ) * baseChangeUnit (Adeles E) y ∈
        U𝔸 := by
    rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, ← hp']
    exact baseChangeUnit_mem_unitary D.toSecondKindInvolution (Adeles E)
      (rationalNormOneEquiv D p').2
  exact conj_mem_unitary_of_commute D.toSecondKindInvolution δ (Adeles E) ha hx
    ((map_mem_unitary_iff D t).mpr t.2) htc

private theorem conj_inv_mem_of_commute (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) (t : U₀)
    (ht : (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (normOneCoordinates D hG₀ p' : U₀) =
      (normOneCoordinates D hG₀ p' : U₀) * t) :
    baseChangeUnit (Adeles ℚ) y * (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (baseChangeUnit (Adeles ℚ) y)⁻¹ ∈
      U₀ := by
  have ha : D.involution.twistedNorm δ ∈ D.involution.unitary :=
    hp ▸ (rationalNormOneEquiv D p).2
  rw [← map_mem_unitary_iff D, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    map_baseChangeUnit]
  have hpE : m₀ ((normOneCoordinates D hG₀ p' : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      (baseChangeUnit (Adeles E) y)⁻¹ * baseChangeUnit (Adeles E) (D.involution.twistedNorm δ) *
        baseChangeUnit (Adeles E) y := by
    rw [normOneCoordinates_rational, hp', map_baseChangeUnit, _root_.map_mul, _root_.map_mul,
      _root_.map_inv]
  have htc : Commute (m₀ (t : (Adeles ℚ ⊗[ℚ] A)ˣ))
      ((baseChangeUnit (Adeles E) y)⁻¹ * baseChangeUnit (Adeles E) (D.involution.twistedNorm δ) *
        baseChangeUnit (Adeles E) y) := by
    have h := congrArg m₀ ht
    rw [_root_.map_mul, _root_.map_mul, hpE] at h
    exact h
  have hx : (baseChangeUnit (Adeles E) y)⁻¹ *
      baseChangeUnit (Adeles E) (D.involution.twistedNorm δ) * baseChangeUnit (Adeles E) y ∈
        U𝔸 := by
    rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, ← hp']
    exact baseChangeUnit_mem_unitary D.toSecondKindInvolution (Adeles E)
      (rationalNormOneEquiv D p').2
  exact conj_inv_mem_unitary_of_commute D.toSecondKindInvolution δ (Adeles E) ha hx
    ((map_mem_unitary_iff D t).mpr t.2) htc

/-- **Transport of centralizers along rational conjugation.** Let `p` and `p'` be principal
points of the unitary group `G₀` of a division datum whose coordinates in `A` are a regular
twisted norm `a` and its conjugate `y⁻¹ a y` by a unit `y` of `A`. Conjugation by `1 ⊗ y`
in `𝔸_ℚ ⊗_ℚ A` induces an isomorphism of topological groups from the centralizer of `p` in
the adelic points of `G₀` onto the centralizer of `p'`. -/
def unitaryCentralizerConj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) :
    twistedCentralizer (MonoidHom.id N₀) (p : N₀) ≃ₜ*
      twistedCentralizer (MonoidHom.id N₀) (p' : N₀) :=
  letI : IsTopologicalRing (Adeles ℚ ⊗[ℚ] A) := isTopologicalRing_tensor F
  (Langlands.BaseChange.twistedCentralizerEquiv (normOneCoordinates D hG₀) (MonoidHom.id N₀)
      (MonoidHom.id U₀) (fun _ => rfl) (p : N₀)).trans
    ((subgroupCentralizerConj U₀ (baseChangeUnit (Adeles ℚ) y)
        (coordinates_conj D hG₀ δ y hp hp') (conj_mem_of_commute D hG₀ δ y hp hp')
        (conj_inv_mem_of_commute D hG₀ δ y hp hp')).trans
      (Langlands.BaseChange.twistedCentralizerEquiv (normOneCoordinates D hG₀)
        (MonoidHom.id N₀) (MonoidHom.id U₀) (fun _ => rfl) (p' : N₀)).symm)

private theorem coordinates_unitaryCentralizerConj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    ((normOneCoordinates D hG₀ (unitaryCentralizerConj D hG₀ δ y hp hp' t : N₀) : U₀) :
      (Adeles ℚ ⊗[ℚ] A)ˣ) = (baseChangeUnit (Adeles ℚ) y)⁻¹ *
        ((normOneCoordinates D hG₀ (t : N₀) : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) *
          baseChangeUnit (Adeles ℚ) y := by
  have key : ∀ s : twistedCentralizer (MonoidHom.id U₀) (normOneCoordinates D hG₀ (p' : N₀)),
      normOneCoordinates D hG₀ (((Langlands.BaseChange.twistedCentralizerEquiv
        (normOneCoordinates D hG₀) (MonoidHom.id N₀) (MonoidHom.id U₀) (fun _ => rfl)
          (p' : N₀)).symm s : twistedCentralizer (MonoidHom.id N₀) (p' : N₀)) : N₀) =
        (s : U₀) := fun s => by
    rw [← Langlands.BaseChange.twistedCentralizerEquiv_apply_coe (normOneCoordinates D hG₀)
      (MonoidHom.id N₀) (MonoidHom.id U₀) (fun _ => rfl), ContinuousMulEquiv.apply_symm_apply]
  simp only [unitaryCentralizerConj, ContinuousMulEquiv.trans_apply]
  rw [key]
  rfl

/-- **Principal points correspond.** The isomorphism `unitaryCentralizerConj` carries the
principal points of the centralizer of `p` exactly onto the principal points of the
centralizer of `p'`. -/
theorem mem_rational_unitaryCentralizerConj_iff (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    ((unitaryCentralizerConj D hG₀ δ y hp hp' t : twistedCentralizer (MonoidHom.id N₀) (p' : N₀)) :
      N₀) ∈ Γ₀ ↔ (t : N₀) ∈ Γ₀ := by
  rw [mem_rational_iff D hG₀, mem_rational_iff D hG₀, coordinates_unitaryCentralizerConj]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨y * g * y⁻¹, ?_⟩
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, ← hg]
    group
  · rintro ⟨g, hg⟩
    refine ⟨y⁻¹ * g * y, ?_⟩
    rw [hg, _root_.map_mul, _root_.map_mul, _root_.map_inv]

end Adelic


end Langlands.Shimura.HarrisClozel
