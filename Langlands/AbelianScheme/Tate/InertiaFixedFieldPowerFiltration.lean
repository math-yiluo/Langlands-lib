import Langlands.AbelianScheme.Tate.InertiaFixedFieldFiltration
import Langlands.AbelianScheme.Tate.SemiabelianPowerWeights
import Langlands.Galois.Local.AbsoluteProof

/-! # The uniform Tate filtration for lifts of residue powers -/
noncomputable section


open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.AbelianScheme.NeronBaseChange

open Tate.PrimeAdic
open GroupScheme.Tate.PrimeAdic (arithmeticFrobeniusTest modelTateAction)
open private absoluteGenericPoint_eq from Langlands.AbelianScheme.Tate.InertiaFixedFieldSpecialization
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]

local notation "V" => 𝒪[K]
local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "b" => Spec.algebraMap K E
local notation "t" => Spec.algebraMap E Ω
local notation "s" => t ≫ b
private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : HenselianLocalRing W := (inertiaFixedFieldStrictTrait K Ω).2.1
private local instance : IsSepClosed (ResidueField W) := by
  let : IsAlgClosed (ResidueField W) := (inertiaFixedFieldStrictTrait K Ω).2.2.1.isAlgClosed
  infer_instance
private local instance : IsScalarTower V W E := IsScalarTower.of_algebraMap_eq' rfl

variable {A : AbelianScheme (Spec (.of K))} (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of (absoluteInertiaFixedField K Ω)), ⊤)))

local notation "F" => ResidueField V
local notation "k" => AlgebraicClosure (ResidueField W)
local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N
local notation "ρ" => rationalMonodromyRepresentation s (geometricFiberFinite s)
  torsionFiniteEtale A ℓ hu
local notation "R[" τ "]" => (LinearEquiv.toLinearMap (ρ (inertiaGenericPointAction K Ω τ)) - 1)
local notation "G[" σ "]" => LinearEquiv.toLinearMap (ρ (fieldPointGaloisActionAt (𝟙 _)
  (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ))
local notation "S" => inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu
local notation "aug" => actionAugmentationSubmodule (MonoidHom.comp ρ (inertiaGenericPointAction K Ω))
local notation "ι[" P "]" => GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
  (SplitSemiabelianPresentation.toricHom P)
open private exists_simultaneous_inertia filtration_of_equiv from
  Langlands.AbelianScheme.Tate.InertiaFixedFieldFiltration

/-- The arithmetic residue power of degree `m`, tested on the full residue closure. -/
def IsArithmeticResiduePower (σ : Gal(Ω/K)) (m : ℕ) : Prop :=
  ∀ z, (SepClosed.absoluteResidueHom K Ω σ).toRingHom z = z ^ (Nat.card F ^ m)

private theorem exists_arithmetic_lift :
    ∃ gamma : Gal(Ω/K), ∀ z, (SepClosed.absoluteResidueHom K Ω gamma).toRingHom z = z ^ Nat.card F := by
  let := Fintype.ofFinite F
  obtain ⟨gamma, hgamma⟩ := SepClosed.absoluteResidueHom_surjective K Ω
    (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F))
  refine ⟨gamma, fun z => ?_⟩
  rw [hgamma, Nat.card_eq_fintype_card]
  rfl

set_option maxHeartbeats 65000 in
private theorem arithmetic_lift_pow (gamma : Gal(Ω/K))
    (hgamma : ∀ z, (SepClosed.absoluteResidueHom K Ω gamma).toRingHom z = z ^ Nat.card F) (m : ℕ) :
    IsArithmeticResiduePower K Ω (gamma ^ m) m := by
  induction m with
  | zero => intro z; simp; rfl
  | succ m ih =>
    intro z
    rw [pow_succ' gamma, _root_.map_mul, pow_succ (Nat.card F), pow_mul]
    exact (hgamma _).trans (congrArg (fun y => y ^ Nat.card F) (ih z))

private theorem restriction_apply {X : Scheme.{0}} (j : Spec (.of K) ⟶ X)
    {u : Spec (.of Ω) ⟶ X} (h : Spec.algebraMap K Ω ≫ j = u)
    (f : ∀ Y : Cover X, Finite (Fiber u Y)) (τ : absoluteInertia K Ω) :
    inertiaFieldPointAction K Ω j h f τ = fieldPointGaloisActionAt j h f τ.val :=
  MonoidHom.comp_apply _ _ _

set_option maxHeartbeats 45000 in
private theorem inertia_hom_eq : inertiaGenericPointAction K Ω =
    inertiaFieldPointAction K Ω (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) := by
  unfold inertiaGenericPointAction
  rfl

set_option maxHeartbeats 45000 in
private theorem inertia_action_eq (τ : absoluteInertia K Ω) :
    inertiaGenericPointAction K Ω τ = fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω)
      (geometricFiberFinite s) τ.val := by
  rw [inertia_hom_eq]
  exact restriction_apply K Ω (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) τ

private theorem action_eq_of_fixed {G P M X : Type*} [Group G] [Group P] [Field M]
    [AddCommGroup X] [Module M X] (r : G →* P) (a : P →* (X ≃ₗ[M] X))
    (g h : G) (x : X) (I : Subgroup G) (res : I →* P) (hb : ∀ τ, res τ = r τ.val)
    (hi : h⁻¹ * g ∈ I) (hf : ∀ τ, a (res τ) x = x) :
    (a (r g)).toLinearMap x = (a (r h)).toLinearMap x := by
  have hx : a (r (h⁻¹ * g)) x = x := by
    rw [← show res ⟨_, hi⟩ = r (h⁻¹ * g) from hb _]
    exact hf _
  rw [_root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_inv, LinearEquiv.mul_apply] at hx
  exact (a (r h)).symm_apply_eq.mp hx

set_option maxHeartbeats 55000 in
private theorem arithmetic_action_eq (σ gamma : Gal(Ω/K)) {m : ℕ}
    (hσ : IsArithmeticResiduePower K Ω σ m) (hgamma : IsArithmeticResiduePower K Ω gamma m)
    (x : S) : (G[σ]) x.val = (G[gamma]) x.val := by
  have he : SepClosed.absoluteResidueHom K Ω σ = SepClosed.absoluteResidueHom K Ω gamma :=
    AlgEquiv.ext fun z => (hσ z).trans (hgamma z).symm
  have hin : gamma⁻¹ * σ ∈ absoluteInertia K Ω := by
    rw [← SepClosed.absoluteResidueHom_ker, MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, he, inv_mul_cancel]
  exact action_eq_of_fixed (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω)
    (geometricFiberFinite s)) (ρ) σ gamma x.val (absoluteInertia K Ω)
    (inertiaGenericPointAction K Ω) (inertia_action_eq K Ω) hin
    ((mem_inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu _).mp x.property)

set_option maxHeartbeats 65000 in
private theorem arithmetic_action_pow (gamma : Gal(Ω/K)) (m : ℕ) (x : Rational A (Over.mk s) ℓ) :
    (G[gamma ^ m]) x = ((G[gamma]) ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' gamma, _root_.map_mul, _root_.map_mul, pow_succ', Module.End.mul_apply, ← ih]
    rfl

private theorem powerWeights_mul {M Y D : Type} [Field M] [AddCommGroup Y] [Module M Y]
    [AddCommGroup D] [Module M D] {q m n : ℕ} {U : Module.End M Y} {i : D →ₗ[M] Y}
    (h : HasSemiabelianPowerWeights (q ^ n) (U ^ n) i) (hm : 0 < m) :
    HasSemiabelianPowerWeights ((q ^ m) ^ n) ((U ^ m) ^ n) i := by
  intro r hr alg
  have hw := h (m * r) (Nat.mul_pos hm hr)
  rw [← pow_mul q, ← pow_mul U, mul_comm m n, pow_mul q, pow_mul U]
  rw [pow_mul (q ^ n), pow_mul (U ^ n)] at hw
  exact hw

include hu' in
set_option maxHeartbeats 950000 in
/-- For a semistable abelian variety one inertia element gives a uniform
filtration for every lift of every positive arithmetic residue power. -/
theorem exists_uniformTateFiltration (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W))
    (hp : (ringChar F).Coprime ℓ) (hN : N.HasGeometricSemiabelianReduction) :
    ∃ τ : absoluteInertia K Ω, ∀ (σ : Gal(Ω/K)) (m : ℕ), 0 < m →
      IsArithmeticResiduePower K Ω σ m →
      Tate.HasUniformTateFiltration (G[σ]) (G[τ.val]) (Nat.card F ^ m) := by
  obtain ⟨J, i, hi, ⟨P⟩⟩ :=
    NeronModel.hasGeometricSemiabelianReduction_inertiaFixedFieldBaseChange K Ω N hN
  obtain ⟨τ, hk, hr, hs⟩ := exists_simultaneous_inertia K Ω ℓ hu hu' N hℓ hp i hi P
  obtain ⟨H, j, hj, hj'⟩ := hasInertiaFixedFieldModelFrobenius K Ω ℓ hu hu' N hℓ i hi P
  have hkℓ : (ℓ : k) ≠ 0 := by
    simpa using (hℓ.map ((algebraMap (ResidueField W) k).comp (residue W))).ne_zero
  obtain ⟨n, hn, hw⟩ := P.exists_hasSemiabelianPowerWeights j ℓ hkℓ hj
  let T := modelTateAction j ℓ (arithmeticFrobeniusTest F k).asHom
  obtain ⟨gamma, hgamma⟩ := exists_arithmetic_lift K Ω
  have hf : HasSquareZeroFiltration (G[gamma]) (R[τ]) T
      (strictComponentTateEmbedding K Ω ℓ hu hu' N hℓ i hi) (ι[P]) :=
    filtration_of_equiv (inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi)
      (ι[P]) hk hs (fun y => by
        rw [hr]
        exact inertiaFixedFieldComponentInvariantsEquiv_mem_augmentation K Ω ℓ hu hu' N hℓ i hi P y)
      (hj' gamma hgamma)
  refine ⟨τ, fun σ m hm hσ => ?_⟩
  have hf' : HasSquareZeroFiltration (G[σ]) (R[τ]) (T ^ m)
      (strictComponentTateEmbedding K Ω ℓ hu hu' N hℓ i hi) (ι[P]) := by
    refine ⟨hf.1, hf.2.1, hf.2.2.1, LinearMap.ext fun x => ?_⟩
    let y := inertiaFixedFieldComponentInvariantsEquiv K Ω ℓ hu hu' N hℓ i hi x
    exact (arithmetic_action_eq K Ω ℓ hu σ (gamma ^ m) hσ (arithmetic_lift_pow K Ω gamma hgamma m) y).trans
      ((arithmetic_action_pow K Ω ℓ hu gamma m y.val).trans (DFunLike.congr_fun (hf.pow m).2.2.2 x))
  rw [inertia_action_eq] at hf'
  exact ⟨_, _, _, _, _, _, n, _, _, _, hn, hf'.pow n, powerWeights_mul hw hm⟩

end Langlands.AbelianScheme.NeronBaseChange
