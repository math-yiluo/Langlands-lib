import Langlands.Endoscopy.Classification.OrderedOrbital

/-! # Comparing the ordered orbital equations with raw rational matching -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
open MeasureTheory HarmonicAnalysis SimultaneousTransfer QuotientIntegration
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation
universe g b

private theorem integral_transport {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {μ : Measure I} {ν : Measure J} (e : I ≃ᵐ J) (he : MeasurePreserving e μ ν)
    {c d : ℂ} {f : I → ℂ} {h : J → ℂ} (hf : ∀ q, c * f q = d * h (e q)) :
    c * (∫ q, f q ∂μ) = d * ∫ q, h q ∂ν := by
  rw [← he.integral_comp' h, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hf)

variable {L A B : LocalGroup.{g}}

private theorem tensor_integral
    (a : Tempered.OrbitTerm (Cut.measure A A.identity) A.X)
    (b : Tempered.OrbitTerm (Cut.measure B B.identity) B.X)
    (k : SchwartzBruhat (A.X × B.X)) :
    letI := a.space
    letI := b.space
    SFinite a.ν → SFinite b.ν →
    Distribution.tensor a.integral b.integral k =
      ∫ q, k (ActionOrbital.orbitFunction A.identity.toSubgroup a.x id q.1,
        ActionOrbital.orbitFunction B.identity.toSubgroup b.x id q.2) ∂a.ν.prod b.ν := by
  intro ha hb
  let := a.space
  let := b.space
  obtain ⟨n, f, h, hk⟩ := Distribution.TensorProductProof.exists_eq_sum_tensor k
  rw [hk, map_sum]
  have eqn (q : LeftQuotient (MulAction.stabilizer A.identity.toSubgroup a.x) ×
          LeftQuotient (MulAction.stabilizer B.identity.toSubgroup b.x)) :
      (∑ i, SchwartzBruhat.tensor (f i) (h i))
        (ActionOrbital.orbitFunction A.identity.toSubgroup a.x id q.1,
         ActionOrbital.orbitFunction B.identity.toSubgroup b.x id q.2) =
        ∑ i, ActionOrbital.orbitFunction A.identity.toSubgroup a.x (f i) q.1 *
          ActionOrbital.orbitFunction B.identity.toSubgroup b.x (h i) q.2 := by
    rcases q with ⟨r, s⟩
    induction r using Quotient.inductionOn with
    | h r =>
      induction s using Quotient.inductionOn with
      | h s =>
        rw [Submodule.coe_sum, Finset.sum_apply]
        rfl
  simp_rw [eqn]
  rw [integral_finsetSum _ fun i _ => (a.integrable (f i)).mul_prod (b.integrable (h i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Distribution.tensor_apply_tensor, integral_prod_mul]
  rfl

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
    {O : OrderedOrbits L A B} {m : LocalMatching X Y}
    (C : O.Classes m)

private theorem source_eq {f : SchwartzBruhat L.X} {u : X.tests.Test}
    (hf : C.SourceTest f u) (δ : m.N.rows Y.E) :
    L.orbital (O.source (C.row δ)) f = (C.scale δ : ℂ) *
      Transfer.transferSum X.D (Transfer.rawFactor m.A) δ.val (m.reps δ) u := by
  unfold LocalGroup.orbital Tempered.OrbitRow.value Transfer.transferSum
  rw [LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_attach (m.reps δ).reps]
  apply Fintype.sum_equiv (C.source δ)
  intro j
  let := ((O.source (C.row δ)).term j).space
  obtain ⟨e, he, h⟩ := hf δ j
  rw [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  exact integral_transport e he h

private theorem target_eq {k : SchwartzBruhat (A.X × B.X)} {v : Y.tests.Test}
    (hk : C.TargetTest k v) (δ : m.N.rows Y.E) :
    O.target (C.row δ) k = (C.scale δ : ℂ) *
      Transfer.stableOrbitalIntegral Y.S δ.val (Y.S.representatives δ.val) v := by
  unfold target LocalGroup.orbital Tempered.OrbitRow.value Transfer.stableOrbitalIntegral
  simp only [← Distribution.tensorBilinear_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type',
    ← Finset.sum_attach (Y.S.representatives δ.val).reps]
  apply Fintype.sum_equiv (C.target δ)
  intro j
  let := ((O.pos (C.row δ)).term j.1).space
  let := ((O.neg (C.row δ)).term j.2).space
  obtain ⟨ha, hb, e, he, h⟩ := hk δ j
  rw [mul_left_comm, ← mul_assoc, Distribution.tensorBilinear_apply, tensor_integral _ _ k ha hb]
  exact integral_transport e he h

/-- Compare the source and target rows in rational coordinates. The converse
uses the equivalence between raw matching and the normalized equations. -/
theorem orderedOrbital : OrderedOrbitalStatement.{g,b} := by
  intro F _ _ _ _ _ X Y L A B O m C f u k v hf hk
  have hs := source_eq C hf
  have ht := target_eq C hk
  have forward : Transfer.Matches m.A u v → O.Matches f k := by
    intro h γ
    obtain ⟨δ, rfl⟩ := C.covers γ
    rw [hs δ, ht δ, (h.2 δ).2 (m.reps δ) (Y.S.representatives δ.val)]
  refine ⟨fun δ => ⟨hs δ, ht δ⟩, forward, fun hm => ⟨?_, forward⟩⟩
  intro h
  have eqv := (hm X.G Y.H Y.J X.α Y.θ Y.φ m.N X.D Y.E Y.S m.A m.measures).2.2
    X.d Y.s m.reps
  apply (eqv.2.1 u v).mpr
  intro δ
  obtain ⟨h₁, h₂⟩ := eqv.1 δ (m.reps δ) (Y.S.representatives δ.val) u v
  rw [h₁, h₂]
  congr 1
  apply mul_left_cancel₀ (C.scale δ).ne_zero
  rw [← ht δ, ← hs δ]
  exact (h (C.row δ)).symm

end Langlands.Endoscopy.Classification.LocalGroup.OrderedOrbits
