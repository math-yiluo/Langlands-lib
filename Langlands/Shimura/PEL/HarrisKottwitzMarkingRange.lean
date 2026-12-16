import Langlands.Shimura.PEL.HarrisKottwitzMarkingRotation
import Langlands.Shimura.PEL.HarrisKottwitzMarkingAway

/-! # The image of a spanning crystalline comparison -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt.Comparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {J L V S A : Type} [Field J] [Field L] [Algebra J L]
    [AddCommGroup V] [Module J V] [AddCommGroup S] [Module L S]
    {r : ℕ} {T : Comparison J L V S A r}

/-- Coordinates which span the full space and respect one Frobenius step. -/
structure SpanningFrame (T : Comparison J L V S A r) where
  η : T.space
  injective : Function.Injective η.val
  span : Submodule.span L (Set.range η.val) = ⊤
  frobenius : ∀ x z, η.val (T.Φ x) (T.F z) = T.σ (η.val x z)

namespace SpanningFrame

variable (q : SpanningFrame T)

/-- Periodicity tested directly on rational vectors. -/
theorem period_eval (x : V) (z : S) :
    q.η.val x (T.F^[r] z) = ((T.σ : RingAut L) ^ r) (q.η.val x (T.π z)) := by
  have h (m : ℕ) (y : V) (s : S) :
      q.η.val (T.Φ^[m] y) (T.F^[m] s) = T.σ^[m] (q.η.val y s) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', q.frobenius, ih]
  rw [RingAut.coe_pow]
  have he := h r x (T.π z)
  rw [T.commπ.iterate_left r z, q.η.property.2] at he
  exact he

variable [FiniteDimensional L S]
    (hfix : ∀ a, T.σ^[r] a = a → a ∈ (algebraMap J L).range)

include hfix in
/-- The image over the smaller field consists of all functionals obeying
this equation. Extract a basis from the image and descend each coordinate. -/
theorem mem_range (f : Module.Dual L S) :
    f ∈ LinearMap.range q.η.val ↔
    ∀ z, f (T.F^[r] z) = ((T.σ : RingAut L) ^ r) (f (T.π z)) := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    exact q.period_eval x
  intro hf
  obtain ⟨I, sub, sp, li⟩ := exists_linearIndependent L (Set.range q.η.val)
  let b := Module.Basis.mk li (by rw [Subtype.range_coe, sp, q.span])
  let := @Fintype.ofFinite I (Module.Finite.finite_basis b)
  have mem (i : I) : b i ∈ LinearMap.range q.η.val := by simpa [b] using sub i.property
  have per (i : I) (z : S) : b i (T.F^[r] z) = ((T.σ : RingAut L) ^ r) (b i (T.π z)) := by
    obtain ⟨y, hy⟩ := mem i
    rw [← hy, q.period_eval]
  have he : ∑ i, ((T.σ : RingAut L) ^ r) (b.repr f i) • b i = f := by
    ext z
    obtain ⟨z, rfl⟩ := T.ontoF.iterate r z
    rw [hf]
    conv_rhs => rw [← b.sum_repr f]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, per, map_sum, map_mul]
  suffices f ∈ Submodule.span J (Set.range b) from
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem) :
      Submodule.span J (Set.range b) ≤ LinearMap.range q.η.val) this
  rw [b.mem_span_iff_repr_mem J]
  intro i
  apply hfix
  have hh := congrArg (fun y => b.repr y i) he
  simpa only [b.repr_sum_self, RingAut.coe_pow] using hh

variable (q' : SpanningFrame T)

include hfix in
theorem range_eq : LinearMap.range q.η.val = LinearMap.range q'.η.val := by
  ext f
  rw [q.mem_range hfix, q'.mem_range hfix]

/-- Change of coordinates in the period space. -/
def transition : V ≃ₗ[J] V :=
  ((LinearEquiv.ofInjective q.η.val q.injective).trans
    (LinearEquiv.ofEq _ _ (q.range_eq hfix q'))).trans
    (LinearEquiv.ofInjective q'.η.val q'.injective).symm

theorem transition_apply (x : V) :
    q'.η.val (q.transition hfix q' x) = q.η.val x := by
  let e := LinearEquiv.ofInjective q'.η.val q'.injective
  let y := LinearEquiv.ofEq _ _ (q.range_eq hfix q')
    (LinearEquiv.ofInjective q.η.val q.injective x)
  exact congrArg Subtype.val (e.apply_symm_apply y)

theorem transition_left (a : A) (x : V) :
    q.transition hfix q' (T.left a x) = T.left a (q.transition hfix q' x) := by
  apply q'.injective
  ext z
  rw [transition_apply, q.η.property.1, q'.η.property.1, transition_apply]

theorem transition_frobenius (x : V) :
    q.transition hfix q' (T.Φ x) = T.Φ (q.transition hfix q' x) := by
  apply q'.injective
  ext z
  obtain ⟨z, rfl⟩ := T.ontoF z
  rw [transition_apply, q.frobenius, q'.frobenius, transition_apply]

end SpanningFrame
end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt.Comparison
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
namespace VirtualDatum
variable {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "W" => WittVector p k
local notation "QW" => FractionRing W

open VirtualWitt
namespace PairedFrame

variable [CharP k p] [PerfectRing k p] [IsAlgClosed k]
    {δ : D.rationalInvolution.Points U.field.Carrier} {action : A →ₐ[ℚ] End0 B}
    {π : End0 B} {μ μ' : Hom0 B (Y.dual P)}
    (q : PairedFrame C U Y Δ δ action π μ)
    (q' : PairedFrame C U Y Δ δ action π μ')
local notation "e" => unramified U k
local notation "T" => operators U δ Δ action π

/-- Read the coordinates as a linear comparison when the coefficient
embedding has been chosen to be the unramified embedding. -/
def spanningFrame (hi : q.ι = (e).embedding) :
    letI := (e).embedding.toAlgebra
    (T).SpanningFrame := by
  let := (e).embedding.toAlgebra
  let η : V →ₗ[J] Module.Dual QW (Δ.realization.obj (B.pDivisibleGroup p)).RationalSpace :=
    { q.η with
      map_smul' := by
        intro a x
        change q.η (a • x) = _
        rw [q.scalar, hi]
        exact IsScalarTower.algebraMap_smul QW a _ }
  exact ⟨⟨η, q.left, q.period⟩, q.injective, q.span, q.frobenius⟩

/-- Two paired frames with the chosen embedding differ by a right
multiplier commuting with the twisted Frobenius, even for different forms. -/
theorem exists_transition_unit (hi : q.ι = (e).embedding) (hi' : q'.ι = (e).embedding) :
    ∃ u : (V)ˣ, (∀ x, q'.η (x * u.val) = q.η x) ∧
      ∀ x, virtualPhi U δ (x * u.val) = virtualPhi U δ x * u.val := by
  let := (e).embedding.toAlgebra
  have hf (a : QW) (ha : (T).σ^[r] a = a) : a ∈ (algebraMap J QW).range :=
    ((e).periodic a).mpr ha
  let f := q.spanningFrame hi
  let g := q'.spanningFrame hi'
  obtain ⟨u, hu⟩ := VirtualForms.exists_right_unit (f.transition hf g) (f.transition_left hf g)
  refine ⟨u, fun x => ?_, fun x => ?_⟩
  · rw [← hu]
    exact f.transition_apply hf g x
  · rw [← hu, ← hu]
    exact (f.transition_frobenius hf g x).symm

end PairedFrame
end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
