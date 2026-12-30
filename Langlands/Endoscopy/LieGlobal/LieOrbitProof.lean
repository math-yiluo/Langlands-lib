import Langlands.Endoscopy.LieGlobal.LieOrbit
import Langlands.Endoscopy.LieGlobal.LieThetaProof
import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding
import Langlands.Global.RankinSelberg.EqualAnalyticTheta
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Absolute convergence and unfolding by rational Lie orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Pointwise

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme Global.RankinSelbergGlobal
  Global.RankinSelbergGlobal.EqualAnalytic Automorphic.CuspidalWhittaker
  Global.EisensteinConstantTerm

universe u v

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {n : ℕ} {f : Additive (lieKernel G (Adeles k)) → ℂ}

local notation "H" => normOneSubgroup k G
local notation "Γ" => rationalNormOneSubgroup k G
local notation "V" => Additive (lieKernel G k)
local notation "orbitalTerm" => fun (X : V) (g : H) => conjugateValue (Subtype.val g)⁻¹ f X

private theorem principal_translate (a : RationalGroupPoints k G) (X : V) (g : H) :
    conjugateValue (rationalNormOne k G a * g).val⁻¹ f X =
      conjugateValue g.val⁻¹ f (adjoint G k a⁻¹ X) := by
  rw [Subgroup.coe_mul, rationalNormOne_val, mul_inv_rev, ← map_inv]
  unfold conjugateValue
  rw [adjoint_naturality, map_mul]
  rfl

private theorem continuous_conjugate (c : Lie.FiniteCoordinates G n)
    (hf : IsLieSchwartz c f) (X : V) : Continuous ((orbitalTerm) X) := by
  let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
  let Ψ := fun y => f ((lieRow c (.of k (Adeles k))).symm y)
  obtain ⟨hcont, _, _⟩ := schwartzBruhat_properties k n (Φ := Ψ) hf
  have had : Continuous fun g : H => adjointRowMatrix c g.val⁻¹ :=
    (continuous_adjointRowMatrix c).comp continuous_subtype_val.inv
  apply ((continuous_rowMul_term k n hcont (lieRow c (.of k k) X)).comp had).congr
  intro g
  change Ψ (ratRow k n (lieRow c (.of k k) X) * (adjointRowMatrix c g.val⁻¹).val) = _
  rw [← lieRow_adjoint]
  exact congrArg f ((lieRow c (.of k (Adeles k))).symm_apply_apply _)

variable [LocallyOfFiniteType G.X.hom]

local notation "D" => LeftCosetSpace.fundamentalDomain (Γ) (isDiscrete_rationalNormOneSubgroup k G)
local notation "dg" => (Measure.haar : Measure (H))

omit [LocallyOfFiniteType G.X.hom] in
private theorem orbit_transversal {B : Type v} (π : V → B) (b : B) (X : V)
    (horb : ∀ Y, π Y = b ↔ ∃ a : RationalGroupPoints k G, adjoint G k a X = Y) :
    ∃ ρ : (π ⁻¹' {b}) → H, (∀ i, ρ i ∈ (Γ)) ∧
      (∀ a₀ ∈ (Γ), ∃! i, a₀ * (ρ i)⁻¹ ∈ principalLieStabilizer X) ∧
      ∀ (i : π ⁻¹' {b}) (g : H),
        conjugateValue (ρ i * g).val⁻¹ f X = conjugateValue g.val⁻¹ f i.val := by
  classical
  have hex (i : π ⁻¹' {b}) : ∃ a : RationalGroupPoints k G, adjoint G k a X = i.val :=
    (horb i.val).mp i.property
  choose a ha using hex
  let ρ := fun i => rationalNormOne k G (a i)⁻¹
  refine ⟨ρ, fun i => ⟨_, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨a₀, rfl⟩
    have hi (i : π ⁻¹' {b}) : rationalNormOne k G a₀ * (ρ i)⁻¹ ∈ principalLieStabilizer X ↔
        i.val = adjoint G k a₀⁻¹ X := by
      unfold ρ principalLieStabilizer
      rw [← map_inv, inv_inv, ← map_mul, Subgroup.mem_map_iff_mem (rationalNormOne_injective k G)]
      change adjoint G k (a₀ * a i) X = X ↔ _
      rw [map_mul, Module.End.mul_apply, ha]
      constructor
      · intro h
        exact (show adjoint G k a₀⁻¹ (adjoint G k a₀ i.val) = i.val by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl).symm.trans
          (congrArg (adjoint G k a₀⁻¹) h)
      · intro h
        rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
    let j : π ⁻¹' {b} := ⟨_, (horb _).mpr ⟨a₀⁻¹, rfl⟩⟩
    exact ⟨j, (hi j).mpr rfl, fun i h => Subtype.ext ((hi i).mp h)⟩
  · intro i g
    unfold ρ
    rw [principal_translate, inv_inv, ha]

set_option maxHeartbeats 1400000 in
private theorem unfold_orbit [Countable (V)] (hm : ∀ X, Measurable ((orbitalTerm) X))
    (hfin : ∫⁻ g in (D), ∑' Y, ‖(orbitalTerm) Y g‖ₑ ∂dg ≠ ∞)
    {B : Type v} (π : V → B) (b : B) (X : V)
    (horb : ∀ Y, π Y = b ↔ ∃ a : RationalGroupPoints k G, adjoint G k a X = Y) :
    Integrable (fun q : LeftCosetSpace (principalLieStabilizer X) => (orbitalTerm) X q.out)
      (lieOrbitMeasure X) ∧
      (∫ q, (orbitalTerm) X q.out ∂lieOrbitMeasure X) =
        ∑' i : π ⁻¹' {b}, ∫ g in (D), (orbitalTerm) i.val g ∂dg := by
  obtain ⟨ρ, hρΓ, hρ, htr⟩ := orbit_transversal (f := f) π b X horb
  let Λ := principalLieStabilizer X
  have hle : Λ ≤ (Γ) := (rationalLieStabilizer X).map_le_range (rationalNormOne k G)
  have hΛ : IsDiscrete (Λ : Set (H)) := (isDiscrete_rationalNormOneSubgroup k G).mono hle
  have htm := LeftCosetSpace.measurableSet_fundamentalDomain (Γ)
    (isDiscrete_rationalNormOneSubgroup k G)
  have ht := LeftCosetSpace.fundamentalDomain_unique (Γ) (isDiscrete_rationalNormOneSubgroup k G)
  have hinv (l : Λ) (g : H) : (orbitalTerm) X (l.val * g) = (orbitalTerm) X g := by
    obtain ⟨a, ha, he⟩ := l.property
    change conjugateValue (l.val * g).val⁻¹ f X = conjugateValue g.val⁻¹ f X
    rw [← he, principal_translate]
    exact congrArg (conjugateValue g.val⁻¹ f) (show adjoint G k a⁻¹ X = X from
      (rationalLieStabilizer X).inv_mem ha)
  have hsub : ∫⁻ g in (D), ∑' i : π ⁻¹' {b}, ‖(orbitalTerm) i.val g‖ₑ ∂dg ≠ ∞ := by
    refine (lt_of_le_of_lt (lintegral_mono ?_) hfin.lt_top).ne
    intro g
    exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun Y => ‖(orbitalTerm) Y g‖ₑ)
  have htrans : ∫⁻ g in (D), ∑' i, ‖(orbitalTerm) X (ρ i * g)‖ₑ ∂dg ≠ ∞ := by
    simpa only [htr] using hsub
  have hdom := isFundamentalDomain_iUnion_smul hle htm ht ρ hρΓ hρ (dg)
  have hν : lieOrbitMeasure X = LeftCosetSpace.quotientMeasure Λ (dg) (⋃ i, ρ i • (D)) :=
    LeftCosetSpace.discreteQuotientMeasure_eq Λ hΛ (dg) hdom
  obtain ⟨hi, _, he⟩ := integral_unfold (dg) htm ht ρ hρΓ hρ (hm X) hinv htrans
  rw [hν]
  refine ⟨hi, he.trans ?_⟩
  rw [lintegral_tsum (f := fun (i : π ⁻¹' {b}) g => ‖(orbitalTerm) i.val g‖ₑ)
    (fun i => (hm i.val).enorm.aemeasurable)] at hsub
  simp_rw [htr]
  exact integral_tsum (f := fun i : π ⁻¹' {b} => (orbitalTerm) i.val)
    (fun i => (hm i.val).aestronglyMeasurable) hsub

set_option maxHeartbeats 1600000 in
theorem lieOrbit : LieOrbitStatement.{u,v} := by
  intro k _ _ G _ _ n c f hf hint B π r horb
  let : Countable (Additive (lieKernel G k)) :=
    (lieRow c (.of k k)).injective.countable
  let T := fun (X : Additive (lieKernel G k)) (g : normOneSubgroup k G) =>
    conjugateValue g.val⁻¹ f X
  let Γ₀ := rationalNormOneSubgroup k G
  let t := LeftCosetSpace.fundamentalDomain Γ₀ (isDiscrete_rationalNormOneSubgroup k G)
  let μ₀ := (Measure.haar : Measure (normOneSubgroup k G))
  let q := LeftCosetSpace.mk Γ₀
  have hm := fun X => (continuous_conjugate c hf X).measurable
  obtain ⟨hc, _, hs⟩ := lieThetaDescent c hf
  have habs (g : normOneSubgroup k G) : ∑' X, ‖T X g‖ = lieThetaAbs f (q g) :=
    (hs g).2.tsum_eq
  have ht : Integrable (fun g => ∑' X, ‖T X g‖) (μ₀.restrict t) := by
    simp_rw [habs]
    exact (LeftCosetSpace.integrable_quotientMeasure_iff Γ₀ μ₀ t _ hint.1).mp hint
  have hfin : ∫⁻ g in t, ∑' X, ‖T X g‖ₑ ∂μ₀ ≠ ∞ := by
    have he (g : normOneSubgroup k G) : ∑' X, ‖T X g‖ₑ = ‖∑' X, ‖T X g‖‖ₑ := by
      rw [Real.enorm_eq_ofReal (tsum_nonneg fun _ => norm_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hs g).2.summable]
      simp [T]
    simp_rw [he]
    exact ht.2.ne
  have hpiece (b : B) := unfold_orbit hm hfin π b (r b) (fun Y => horb Y b)
  refine ⟨fun b => (hpiece b).1, ?_⟩
  have htotal : HasSum (fun X => ∫ g in t, T X g ∂μ₀)
      (∫ g in t, lieTheta f (q g) ∂μ₀) :=
    hasSum_integral_of_dominated_convergence (F := T) (fun X g => ‖T X g‖)
      (fun X => (hm X).aestronglyMeasurable) (fun _ => Filter.Eventually.of_forall fun _ => le_rfl)
      (Filter.Eventually.of_forall fun g => (hs g).2.summable) ht
      (Filter.Eventually.of_forall fun g => (hs g).1)
  have hq : (∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G) =
      ∫ g in t, lieTheta f (q g) ∂μ₀ :=
    LeftCosetSpace.integral_quotientMeasure Γ₀ μ₀ t _ hc.aestronglyMeasurable
  rw [hq]
  have he : (fun b : B => ∫ q, conjugateValue q.out.val⁻¹ f (r b) ∂lieOrbitMeasure (r b)) =
      fun b => ∑' i : π ⁻¹' {b}, ∫ g in t, T i.val g ∂μ₀ := funext fun b => (hpiece b).2
  rw [he]
  exact htotal.tsum_fiberwise π

end Langlands.Endoscopy.LieGlobal
