import Langlands.Shimura.Unitary.HarrisClozelUnitaryCentralizerTransport
import Langlands.BaseChange.TwistedOrbitalConjugation

/-! # Conjugation of unitary centralizers by adelic units

Let `p` be a principal point of the rational unitary group `G₀` of a division datum whose
coordinates are a regular twisted norm `a`, and let `x` be a unit of `𝔸_E ⊗_E A` such that
`x⁻¹ (1 ⊗ a) x` is the coordinate of a norm-one adelic point `x'`. Conjugation by `x` is an
isomorphism of topological groups from the centralizer of `p` onto that of `x'`. It depends only
on `x'`, for `x = 1 ⊗ y` with `y ∈ Aˣ` it is `unitaryCentralizerConj`, and replacing `x` by `x g`
for `g ∈ N₀` composes it with the conjugation by `g` onto the centralizer of `g⁻¹ x' g`. -/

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
local notation "ι₀" => unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀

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

/-- The norm-one points of `G₀` in the coordinates `𝔸_ℚ ⊗_ℚ A`. -/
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
    m₀ ((normOneCoordinates D hG₀ x : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) = ((ι₀ x : U𝔸) :
      (Adeles E ⊗[E] A)ˣ) :=
  Units.ext (unitaryAdelicEquiv_val D (x : H₀)).symm

private theorem map_mem_unitary_iff (t : (Adeles ℚ ⊗[ℚ] A)ˣ) : m₀ t ∈ U𝔸 ↔ t ∈ U₀ := by
  rw [AlgebraInvolution.mem_unitary_iff, AlgebraInvolution.mem_unitary_iff]
  change e₀ (t : Adeles ℚ ⊗[ℚ] A) *
      D.involution.baseChange (Adeles E) (e₀ (t : Adeles ℚ ⊗[ℚ] A)) = 1 ↔ _
  rw [← rationalTensorAdelesEquiv_baseChange, ← _root_.map_mul]
  exact map_eq_one_iff _ (e₀).injective

/-- A unit of `𝔸_E ⊗_E A` in the coordinates `𝔸_ℚ ⊗_ℚ A`. -/
private def toRational (x : (Adeles E ⊗[E] A)ˣ) : (Adeles ℚ ⊗[ℚ] A)ˣ :=
  Units.map (rationalTensorAdelesEquiv E A).symm.toMonoidHom x

private theorem map_toRational (x : (Adeles E ⊗[E] A)ˣ) : m₀ (toRational x) = x := by
  apply Units.ext
  change e₀ ((e₀).symm (x : Adeles E ⊗[E] A)) = x
  exact (e₀).apply_symm_apply _

private theorem m₀_injective :
    Function.Injective (m₀ : (Adeles ℚ ⊗[ℚ] A)ˣ → (Adeles E ⊗[E] A)ˣ) :=
  Units.map_injective (f := (rationalTensorAdelesEquiv E A).toMonoidHom) (e₀).injective

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "aE" => baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)

private theorem coords_conj (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) :
    ((normOneCoordinates D hG₀ x' : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) =
      (toRational x)⁻¹ * ((normOneCoordinates D hG₀ p : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) *
        toRational x := by
  apply m₀_injective (E := E)
  rw [map_normOneCoordinates, _root_.map_mul, _root_.map_mul, _root_.map_inv, map_toRational,
    map_normOneCoordinates, hx', unitaryNormOneEquiv_rational, hp]

private theorem rational_commute {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (t : U₀) (ht : (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (normOneCoordinates D hG₀ p : U₀) =
      (normOneCoordinates D hG₀ p : U₀) * t) :
    Commute (m₀ (t : (Adeles ℚ ⊗[ℚ] A)ˣ)) aE := by
  have h := congrArg m₀ ht
  rw [_root_.map_mul, _root_.map_mul, map_normOneCoordinates, unitaryNormOneEquiv_rational,
    hp] at h
  exact h

private theorem conj_mem_of_commute (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) (t : U₀)
    (ht : (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (normOneCoordinates D hG₀ p : U₀) =
      (normOneCoordinates D hG₀ p : U₀) * t) :
    (toRational x)⁻¹ * (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * toRational x ∈ U₀ := by
  have ha : D.involution.twistedNorm δ ∈ D.involution.unitary :=
    hp ▸ (rationalNormOneEquiv D p).2
  rw [← map_mem_unitary_iff D, _root_.map_mul, _root_.map_mul, _root_.map_inv, map_toRational]
  have hx : x⁻¹ * aE * x ∈ U𝔸 := hx' ▸ (ι₀ x').2
  exact conj_mem_unitary_of_commute D.toSecondKindInvolution δ (Adeles E) ha hx
    ((map_mem_unitary_iff D t).mpr t.2) (rational_commute D hG₀ δ hp t ht)

private theorem conj_inv_mem_of_commute (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) (t : U₀)
    (ht : (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (normOneCoordinates D hG₀ x' : U₀) =
      (normOneCoordinates D hG₀ x' : U₀) * t) :
    toRational x * (t : (Adeles ℚ ⊗[ℚ] A)ˣ) * (toRational x)⁻¹ ∈ U₀ := by
  have ha : D.involution.twistedNorm δ ∈ D.involution.unitary :=
    hp ▸ (rationalNormOneEquiv D p).2
  rw [← map_mem_unitary_iff D, _root_.map_mul, _root_.map_mul, _root_.map_inv, map_toRational]
  have hx : x⁻¹ * aE * x ∈ U𝔸 := hx' ▸ (ι₀ x').2
  have htc : Commute (m₀ (t : (Adeles ℚ ⊗[ℚ] A)ˣ)) (x⁻¹ * aE * x) := by
    have h := congrArg m₀ ht
    rw [_root_.map_mul, _root_.map_mul, map_normOneCoordinates, hx'] at h
    exact h
  exact conj_inv_mem_unitary_of_commute D.toSecondKindInvolution δ (Adeles E) ha hx
    ((map_mem_unitary_iff D t).mpr t.2) htc

/-- **Conjugation of centralizers by an adelic unit.** Let `p ∈ Γ₀` have coordinates a regular
twisted norm `a` (`hp`), and let `x` be a unit of `𝔸_E ⊗_E A` and `x'` a norm-one adelic point
of `G₀` whose coordinates are `x⁻¹ (1 ⊗ a) x` (`hx'`). Conjugation by `x` induces an
isomorphism of topological groups from the centralizer of `p` in `N₀` onto the centralizer of
`x'`. -/
def unitaryCentralizerAdelicConj (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) :
    twistedCentralizer (MonoidHom.id N₀) (p : N₀) ≃ₜ* twistedCentralizer (MonoidHom.id N₀) x' :=
  letI : IsTopologicalRing (Adeles ℚ ⊗[ℚ] A) := isTopologicalRing_tensor F
  (Langlands.BaseChange.twistedCentralizerEquiv (normOneCoordinates D hG₀) (MonoidHom.id N₀)
      (MonoidHom.id U₀) (fun _ => rfl) (p : N₀)).trans
    ((subgroupCentralizerConj U₀ (toRational x) (coords_conj D hG₀ δ x hp hx')
        (conj_mem_of_commute D hG₀ δ x hp hx') (conj_inv_mem_of_commute D hG₀ δ x hp hx')).trans
      (Langlands.BaseChange.twistedCentralizerEquiv (normOneCoordinates D hG₀)
        (MonoidHom.id N₀) (MonoidHom.id U₀) (fun _ => rfl) x').symm)

/-- The `unitaryNormOneEquiv` coordinates of an element obtained by transporting a centralizer
element to `U₀` along an identification `e` compatible with `unitaryNormOneEquiv`, conjugating by
`c`, and transporting back. -/
private theorem unitaryNormOneEquiv_composite
    [IsTopologicalRing (Adeles ℚ ⊗[ℚ] A)] (e : N₀ ≃ₜ* U₀)
    (he : ∀ z : N₀, m₀ ((e z : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) = ((ι₀ z : U𝔸) : (Adeles E ⊗[E] A)ˣ))
    (c : (Adeles ℚ ⊗[ℚ] A)ˣ) {q q' : N₀}
    (hq : ((e q' : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) = c⁻¹ * ((e q : U₀) : (Adeles ℚ ⊗[ℚ] A)ˣ) * c)
    (hfwd : ∀ s : U₀, (s : (Adeles ℚ ⊗[ℚ] A)ˣ) * (e q : U₀) = (e q : U₀) * s →
      c⁻¹ * (s : (Adeles ℚ ⊗[ℚ] A)ˣ) * c ∈ U₀)
    (hbwd : ∀ s : U₀, (s : (Adeles ℚ ⊗[ℚ] A)ˣ) * (e q' : U₀) = (e q' : U₀) * s →
      c * (s : (Adeles ℚ ⊗[ℚ] A)ˣ) * c⁻¹ ∈ U₀)
    (t : twistedCentralizer (MonoidHom.id N₀) q) :
    ((ι₀ (((Langlands.BaseChange.twistedCentralizerEquiv e (MonoidHom.id N₀) (MonoidHom.id U₀)
      (fun _ => rfl) q).trans ((subgroupCentralizerConj U₀ c hq hfwd hbwd).trans
        (Langlands.BaseChange.twistedCentralizerEquiv e (MonoidHom.id N₀) (MonoidHom.id U₀)
          (fun _ => rfl) q').symm)) t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      (m₀ c)⁻¹ * ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) * m₀ c := by
  have key : ∀ s : twistedCentralizer (MonoidHom.id U₀) (e q'),
      e (((Langlands.BaseChange.twistedCentralizerEquiv e (MonoidHom.id N₀) (MonoidHom.id U₀)
        (fun _ => rfl) q').symm s : twistedCentralizer (MonoidHom.id N₀) q') : N₀) =
        (s : U₀) := fun s => by
    rw [← Langlands.BaseChange.twistedCentralizerEquiv_apply_coe e (MonoidHom.id N₀)
      (MonoidHom.id U₀) (fun _ => rfl), ContinuousMulEquiv.apply_symm_apply]
  rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply, ← he, key,
    subgroupCentralizerConj_apply_coe, Langlands.BaseChange.twistedCentralizerEquiv_apply_coe,
    _root_.map_mul, _root_.map_mul, _root_.map_inv, he]

/-- In the coordinates `unitaryNormOneEquiv`, the isomorphism `unitaryCentralizerAdelicConj` is
conjugation by `x`. -/
theorem unitaryNormOneEquiv_unitaryCentralizerAdelicConj (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀}
    {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    ((ι₀ (unitaryCentralizerAdelicConj D hG₀ δ x hp hx' t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      x⁻¹ * ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) * x := by
  have : IsTopologicalRing (Adeles ℚ ⊗[ℚ] A) := isTopologicalRing_tensor F
  have h := unitaryNormOneEquiv_composite D hG₀ (normOneCoordinates D hG₀)
    (map_normOneCoordinates D hG₀) (toRational x) (coords_conj D hG₀ δ x hp hx')
    (conj_mem_of_commute D hG₀ δ x hp hx') (conj_inv_mem_of_commute D hG₀ δ x hp hx') t
  rw [map_toRational] at h
  exact h

private theorem map_baseChangeUnit (y : Aˣ) :
    m₀ (baseChangeUnit (k := ℚ) (Adeles ℚ) y) = baseChangeUnit (Adeles E) y := by
  apply Units.ext
  change e₀ ((1 : Adeles ℚ) ⊗ₜ[ℚ] (y : A)) = (1 : Adeles E) ⊗ₜ[E] (y : A)
  rw [rationalTensorAdelesEquiv_tmul, _root_.map_one]

/-- In the coordinates `unitaryNormOneEquiv`, the isomorphism `unitaryCentralizerConj` is
conjugation by `1 ⊗ y`. -/
theorem unitaryNormOneEquiv_unitaryCentralizerConj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y)
    (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    ((ι₀ (unitaryCentralizerConj D hG₀ δ y hp hp' t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      (baseChangeUnit (Adeles E) y)⁻¹ * ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) *
        baseChangeUnit (Adeles E) y := by
  have : IsTopologicalRing (Adeles ℚ ⊗[ℚ] A) := isTopologicalRing_tensor F
  rw [← map_baseChangeUnit y]
  refine unitaryNormOneEquiv_composite D hG₀ _ ?_ _ _ _ _ t
  exact fun z => Units.ext (unitaryAdelicEquiv_val D (z : H₀)).symm

/-- The coordinates of a rational point `p'` whose coordinates in `Aˣ` are `y⁻¹ a y` are
`(1 ⊗ y)⁻¹ (1 ⊗ a) (1 ⊗ y)`. -/
theorem unitaryNormOneEquiv_of_rational_conj (y : Aˣ) {p' : Γ₀}
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y) :
    ((ι₀ (p' : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      (baseChangeUnit (Adeles E) y)⁻¹ * aE * baseChangeUnit (Adeles E) y := by
  rw [unitaryNormOneEquiv_rational, hp', _root_.map_mul, _root_.map_mul, _root_.map_inv]

/-- For `x = 1 ⊗ y` with `y ∈ Aˣ`, the isomorphism `unitaryCentralizerAdelicConj` is
`unitaryCentralizerConj`. -/
theorem unitaryCentralizerConj_eq_unitaryCentralizerAdelicConj (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y)
    (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    unitaryCentralizerConj D hG₀ δ y hp hp' t = unitaryCentralizerAdelicConj D hG₀ δ
      (baseChangeUnit (Adeles E) y) hp (unitaryNormOneEquiv_of_rational_conj D hG₀ δ y hp') t := by
  apply Subtype.ext
  apply (ι₀).injective
  apply Subtype.ext
  rw [unitaryNormOneEquiv_unitaryCentralizerConj, unitaryNormOneEquiv_unitaryCentralizerAdelicConj]

/-- An element of the centralizer of `p` has coordinates commuting with `1 ⊗ a`. -/
private theorem commute_twistedNorm {p : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    Commute ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) aE := by
  have h : (t : N₀)⁻¹ * (p : N₀) * (t : N₀) = p := t.2
  have h' : (t : N₀) * p = p * t := by
    calc (t : N₀) * p = t * ((t : N₀)⁻¹ * p * t) := by rw [h]
      _ = p * t := by group
  have h2 := congrArg (fun z : N₀ => ((ι₀ z : U𝔸) : (Adeles E ⊗[E] A)ˣ)) h'
  simp only [_root_.map_mul, Subgroup.coe_mul, unitaryNormOneEquiv_rational, hp] at h2
  exact h2

/-- The isomorphism `unitaryCentralizerAdelicConj` depends only on the target point `x'`, not on
the conjugating unit `x`. -/
theorem unitaryCentralizerAdelicConj_apply_eq (x₁ x₂ : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx₁ : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₁⁻¹ * aE * x₁)
    (hx₂ : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₂⁻¹ * aE * x₂)
    (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    unitaryCentralizerAdelicConj D hG₀ δ x₁ hp hx₁ t =
      unitaryCentralizerAdelicConj D hG₀ δ x₂ hp hx₂ t := by
  apply Subtype.ext
  apply (ι₀).injective
  apply Subtype.ext
  rw [unitaryNormOneEquiv_unitaryCentralizerAdelicConj,
    unitaryNormOneEquiv_unitaryCentralizerAdelicConj]
  have hT := commute_twistedNorm D hG₀ δ hp t
  have h : x₁⁻¹ * aE * x₁ = x₂⁻¹ * aE * x₂ := hx₁.symm.trans hx₂
  have hd : Commute (x₂ * x₁⁻¹) aE := by
    change x₂ * x₁⁻¹ * aE = aE * (x₂ * x₁⁻¹)
    calc x₂ * x₁⁻¹ * aE = x₂ * (x₁⁻¹ * aE * x₁) * x₁⁻¹ := by group
      _ = x₂ * (x₂⁻¹ * aE * x₂) * x₁⁻¹ := by rw [h]
      _ = aE * (x₂ * x₁⁻¹) := by group
  have hTd : Commute ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) (x₂ * x₁⁻¹) :=
    Commute.units_of_val (commute_of_commute_baseChangeUnit D.toSecondKindInvolution δ
      (Adeles E) hT.units_val hd.units_val)
  calc x₁⁻¹ * ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) * x₁ =
        x₂⁻¹ * ((x₂ * x₁⁻¹) * ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ)) * x₁ := by group
    _ = x₂⁻¹ * (((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) * (x₂ * x₁⁻¹)) * x₁ := by
        rw [← hTd.eq]
    _ = x₂⁻¹ * ((ι₀ (t : N₀) : U𝔸) : (Adeles E ⊗[E] A)ˣ) * x₂ := by group

/-- If the coordinates of `x'` are `x⁻¹ (1 ⊗ a) x`, then those of `g⁻¹ x' g` are
`(x g)⁻¹ (1 ⊗ a) (x g)`, with `g` read in its coordinates. -/
theorem unitaryNormOneEquiv_twistedConj (x : (Adeles E ⊗[E] A)ˣ) {x' : N₀}
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) (g : N₀) :
    ((ι₀ (twistedConj (MonoidHom.id N₀) g x') : U𝔸) : (Adeles E ⊗[E] A)ˣ) =
      (x * ((ι₀ g : U𝔸) : (Adeles E ⊗[E] A)ˣ))⁻¹ * aE *
        (x * ((ι₀ g : U𝔸) : (Adeles E ⊗[E] A)ˣ)) := by
  rw [twistedConj_apply, MonoidHom.id_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hx']
  group

/-- Replacing `x` by `x g` for `g ∈ N₀` composes `unitaryCentralizerAdelicConj` with the
conjugation `twistedCentralizerConj` by `g` from the centralizer of `x'` onto that of
`g⁻¹ x' g`. -/
theorem unitaryCentralizerAdelicConj_mul (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) (g : N₀)
    (t : twistedCentralizer (MonoidHom.id N₀) (p : N₀)) :
    unitaryCentralizerAdelicConj D hG₀ δ (x * ((ι₀ g : U𝔸) : (Adeles E ⊗[E] A)ˣ)) hp
        (unitaryNormOneEquiv_twistedConj D hG₀ δ x hx' g) t =
      Langlands.BaseChange.twistedCentralizerConj (MonoidHom.id N₀) x' g
        (unitaryCentralizerAdelicConj D hG₀ δ x hp hx' t) := by
  apply Subtype.ext
  apply (ι₀).injective
  apply Subtype.ext
  rw [unitaryNormOneEquiv_unitaryCentralizerAdelicConj,
    Langlands.BaseChange.twistedCentralizerConj_apply_coe, _root_.map_mul, _root_.map_mul,
    _root_.map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    unitaryNormOneEquiv_unitaryCentralizerAdelicConj]
  group

end Langlands.Shimura.HarrisClozel
