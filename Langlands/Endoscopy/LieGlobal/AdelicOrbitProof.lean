import Langlands.Endoscopy.LieGlobal.AdelicOrbit
import Langlands.Endoscopy.LieGlobal.ConjugateDescentProof
import Langlands.Endoscopy.LieGlobal.LieOrbitalProof
import Langlands.Global.LeftCosetUnfoldingBound

/-! # Translation of the rational stabilizer quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

section Translation

open LeftCosetSpace

variable {H : Type*} [Group H] {D E : Subgroup H} {g : H}

private theorem inv_conj_mem (h : ∀ a, a ∈ D ↔ g * a * g⁻¹ ∈ E) (a : H) :
    a ∈ E ↔ g⁻¹ * a * (g⁻¹)⁻¹ ∈ D := by
  rw [h]
  simp only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

variable [MeasurableSpace H] [MeasurableMul H]

private theorem quotient_left (h : ∀ a, a ∈ D ↔ g * a * g⁻¹ ∈ E) :
    ∃ F : LeftCosetSpace D → LeftCosetSpace E, Measurable F ∧
      ∀ x, F (mk D x) = mk E (g * x) := by
  have hinv (a : D) (x : H) : mk E (g * (a.val * x)) = mk E (g * x) := by
    have he := mk_subgroup_mul E ⟨_, (h _).mp a.property⟩ (g * x)
    simpa only [mul_assoc, inv_mul_cancel_left] using he
  refine ⟨lift D (fun x => mk E (g * x)) hinv, ?_, fun _ => rfl⟩
  intro s hs
  exact ((measurable_mk E).comp (measurable_const_mul g)) hs

private theorem quotient_equiv (h : ∀ a, a ∈ D ↔ g * a * g⁻¹ ∈ E) :
    ∃ e : LeftCosetSpace D ≃ᵐ LeftCosetSpace E, ∀ x, e (mk D x) = mk E (g * x) := by
  obtain ⟨F, hm, hf⟩ := quotient_left h
  obtain ⟨F', hm', hf'⟩ := quotient_left (inv_conj_mem h)
  have hl : Function.LeftInverse F' F := by
    intro q
    obtain ⟨x, rfl⟩ := mk_surjective D q
    rw [hf, hf', inv_mul_cancel_left]
  have hr : Function.RightInverse F' F := by
    intro q
    obtain ⟨x, rfl⟩ := mk_surjective E q
    rw [hf', hf, mul_inv_cancel_left]
  exact ⟨⟨⟨F, F', hl, hr⟩, hm, hm'⟩, hf⟩

private theorem domain_preimage (h : ∀ a, a ∈ D ↔ g * a * g⁻¹ ∈ E)
    {T : Set H} (ht : MeasurableSet T) (hu : ∀ x, ∃! b : E, b.val * x ∈ T) (ν : Measure H) :
    IsFundamentalDomain D ((fun x => g * x) ⁻¹' T) ν := by
  apply IsFundamentalDomain.mk' ((measurable_const_mul g ht).nullMeasurableSet)
  intro x
  obtain ⟨b, hb, hb'⟩ := hu (g * x)
  refine ⟨⟨_, (inv_conj_mem h _).mp b.property⟩, ?_, ?_⟩
  · change g * (g⁻¹ * b.val * (g⁻¹)⁻¹ * x) ∈ T
    simpa only [inv_inv, mul_assoc, mul_inv_cancel_left] using hb
  · intro a ha
    change g * (a.val * x) ∈ T at ha
    have he : g * a.val * g⁻¹ = b.val := congrArg Subtype.val
      (hb' ⟨_, (h _).mp a.property⟩ (by
        change g * a.val * g⁻¹ * (g * x) ∈ T
        simpa only [mul_assoc, inv_mul_cancel_left] using ha))
    apply Subtype.ext
    change a.val = g⁻¹ * b.val * (g⁻¹)⁻¹
    rw [← he, inv_inv, mul_assoc (g⁻¹), inv_mul_cancel_right, inv_mul_cancel_left]

omit [MeasurableMul H] in
private theorem translate_discrete [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [BorelSpace H]
    (hD : IsDiscrete (D : Set H)) (hE : IsDiscrete (E : Set H))
    (h : ∀ a, a ∈ D ↔ g * a * g⁻¹ ∈ E)
    (ν : Measure H) [ν.IsMulLeftInvariant] :
    ∃ e : LeftCosetSpace D ≃ᵐ LeftCosetSpace E,
      MeasurePreserving e (discreteQuotientMeasure D hD ν) (discreteQuotientMeasure E hE ν) ∧
      ∀ x, e (mk D x) = mk E (g * x) := by
  obtain ⟨e, he⟩ := quotient_equiv h
  refine ⟨e, ⟨e.measurable, ?_⟩, he⟩
  let T := fundamentalDomain E hE
  have hd := domain_preimage h (measurableSet_fundamentalDomain E hE)
    (fundamentalDomain_unique E hE) ν
  rw [discreteQuotientMeasure_eq D hD ν hd, discreteQuotientMeasure]
  ext A hA
  rw [Measure.map_apply e.measurable hA, quotientMeasure_apply _ _ _ (e.measurable hA),
    quotientMeasure_apply _ _ _ hA]
  have eq : mk D ⁻¹' (e ⁻¹' A) ∩ ((fun x => g * x) ⁻¹' T) =
      (fun x => g * x) ⁻¹' (mk E ⁻¹' A ∩ T) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, he]
  rw [eq, measure_preimage_mul]

end Translation

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  {X Y : Additive (lieKernel G k)}

local notation "H" => normOneSubgroup k G
local notation "ι" => lieKernelMapLinear G (Algebra.ofId k (Adeles k))

private theorem maps_principal (hX : HasToralCentralizer X) (g : H)
    (hg : adjoint G (Adeles k) g.val ((ι) X) = (ι) Y) {a : H}
    (ha : a ∈ principalLieStabilizer X) : g * a * g⁻¹ ∈ principalLieStabilizer Y := by
  obtain ⟨z, hz, rfl⟩ := ha
  let : Nontrivial (Adeles k) :=
    ⟨⟨_, _, (RankinSelbergGlobal.EqualAnalytic.algebraMap_adeles_injective k).ne zero_ne_one⟩⟩
  obtain ⟨w, ⟨hw, he⟩, _⟩ := conjugateDescent hX (Adeles k) g.val hg z hz
  exact ⟨w, hw, Subtype.ext (he (Adeles k) g.val hg)⟩

private theorem orbit_out {n : ℕ} (c : Lie.FiniteCoordinates G n) (Z : Additive (lieKernel G k))
    (f : Additive (lieKernel G (Adeles k)) → ℂ) (x : H) :
    conjugateValue (LeftCosetSpace.mk (principalLieStabilizer Z) x).out.val⁻¹ f Z =
      conjugateValue x.val⁻¹ f Z := by
  apply LeftCosetSpace.apply_out_mk _ (f := fun y : H => conjugateValue y.val⁻¹ f Z) _ x
  intro a ha
  rw [principalLieStabilizer_eq_inf c] at ha
  exact conjugateValue_mul_stabilizer Z f ⟨a, ha.2⟩

set_option maxHeartbeats 900000 in
theorem adelicOrbit : AdelicOrbitStatement.{u} := by
  intro k _ _ G _ _ hG n c X Y hX hY g hg
  have hgi : adjoint G (Adeles k) (g⁻¹).val
      (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) Y) =
        lieKernelMapLinear G (Algebra.ofId k (Adeles k)) X := by
    rw [← hg, Subgroup.coe_inv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have h (a : normOneSubgroup k G) :
      a ∈ principalLieStabilizer X ↔ g * a * g⁻¹ ∈ principalLieStabilizer Y := by
    refine ⟨maps_principal hX g hg, fun ha => ?_⟩
    have ht := maps_principal hY g⁻¹ hgi ha
    simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using ht
  have hd (Z : Additive (lieKernel G k)) :
      IsDiscrete (principalLieStabilizer Z : Set (normOneSubgroup k G)) :=
    (isDiscrete_rationalNormOneSubgroup k G).mono
      ((rationalLieStabilizer Z).map_le_range (rationalNormOne k G))
  obtain ⟨e, hp, he⟩ := translate_discrete (hd X) (hd Y) h Measure.haar
  refine ⟨h, ⟨e, hp, he⟩, ?_⟩
  intro M N f hf hi
  let F := fun q : LeftCosetSpace (principalLieStabilizer X) => conjugateValue q.out.val⁻¹ f X
  let F' := fun q : LeftCosetSpace (principalLieStabilizer Y) => conjugateValue q.out.val⁻¹ f Y
  have eq : F' ∘ e = F := by
    funext q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ q
    simp only [Function.comp_apply, F', F, he, orbit_out c X f, orbit_out c Y f]
    rw [Subgroup.coe_inv] at hgi
    rw [Subgroup.coe_mul, mul_inv_rev, conjugateValue, map_mul, Module.End.mul_apply, hgi]
    rfl
  have hj : Integrable F' (lieOrbitMeasure Y) := by
    apply (hp.integrable_comp_emb e.measurableEmbedding).mp
    rw [eq]
    exact hi
  refine ⟨hj, ?_⟩
  rw [← (lieOrbital hG c X).2.2.2 M f hf hi |>.2.2,
      ← (lieOrbital hG c Y).2.2.2 N f hf hj |>.2.2]
  change (∫ q, F q ∂lieOrbitMeasure X) = ∫ q, F' q ∂lieOrbitMeasure Y
  rw [← eq]
  exact hp.integral_comp' F'

end Langlands.Endoscopy.LieGlobal
