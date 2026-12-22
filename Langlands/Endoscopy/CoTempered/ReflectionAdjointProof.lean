import Langlands.Endoscopy.CoTempered.ReflectionAdjoint
import Langlands.Endoscopy.CoTempered.AdjointContinuationProof
import Langlands.Endoscopy.CoTempered.WeylAdjointProof
import Langlands.Endoscopy.CoTempered.ArthurAdjointProof

/-! # The normalized Weyl adjoint law on the punctured imaginary axis -/

namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open Filter _root_.Topology MeasureTheory GenericIntertwining MaximalReflection
open scoped ComplexConjugate TensorProduct

universe u g v x y

private theorem LeviTensor.invariant {M : Type g} [Group M]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {N : ℕ}
    {π : Representation ℂ M V} {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (L : LeviTensor.{u,g,v,x,y} N π b) (hgl : L.UnitaryGL) (hcl : L.UnitaryBelow)
    (m : M) (v v' : V) : b (π m v) (π m v') = b v v' := by
  have hlt : L.n < N := by
    have := L.degree
    have := L.positive
    omega
  obtain ⟨z, rfl⟩ := L.carrier.surjective v
  obtain ⟨z', rfl⟩ := L.carrier.surjective v'
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul a c =>
    induction z' using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul a' c' =>
      rw [L.equivariant, L.equivariant, L.product, L.product, hgl.2, (hcl hlt).2]

private theorem line_dual {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {D : Parabolic G}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : ℂ → Representation ℂ D.M V} {b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {a : D.M → ℝ}
    (hπ : IsLine π a) (hi : ∀ m v v', b (π 0 m v) (π 0 m v') = b v v')
    (s : ℂ) (m : D.M) (v v' : V) : b (π s m v) (π (-conj s) m v') = b v v' := by
  rw [hπ s m, hπ (-conj s) m, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smulₛₗ b, LinearMap.smul_apply, map_smul, smul_smul, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, ← Complex.exp_add, neg_mul, add_neg_cancel,
    Complex.exp_zero, one_smul, hi]

/-- The mixed adjunction of the raw integrals gives the compact adjoint law
for the actual normalized Weyl families after the scalar comparison. This
version applies before assigning the continued values at zero. -/
theorem reflectionAdjointOfIntegrals :
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ν : Measure G) [ν.IsHaarMeasure]
    (ls ε : G) (hw : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M)
    [MeasurableSpace D.M] [BorelSpace D.M] [MeasurableSpace D.N] [BorelSpace D.N]
    [MeasurableSpace (titsLift D ls ε hw).domain]
    [MeasurableSpace (reverseDomain (titsLift D ls ε hw))]
    (dm : Measure D.M) [dm.IsHaarMeasure] [SFinite dm] (dn : Measure D.N) [dn.IsHaarMeasure]
    (μ : Measure (titsLift D ls ε hw).domain) (μ' : Measure (reverseDomain (titsLift D ls ε hw)))
    (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (N : ℕ) (L : LeviTensor.{u,g,v,x,y} N (π 0) b)
    (r r' e : ℂ → ℂ) (S A : Set ℂ)
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind ((titsLift D ls ε hw).act (π s))))
    (R' : ∀ s, (D.ind ((titsLift D ls ε hw).act (π s))).IntertwiningMap (D.ind (π s))),
    Geometry K (titsLift D ls ε hw) dm dn μ μ' →
    IsLine π a → Continuous a → (∀ m m' : D.M, a (m * m') = a m + a m') →
    (∀ s, IsSmooth (π s)) → IsInner b → L.UnitaryGL → L.UnitaryBelow →
    (∀ (z : ℂ) (f₁ : D.sections (π z)), ∃ f, Flat D K π f ∧ f z = f₁) →
    (∀ (z : ℂ) (g₁ : D.sections ((titsLift D ls ε hw).act (π z))),
      ∃ g, Flat D K (fun s => (titsLift D ls ε hw).act (π s)) g ∧ g z = g₁) →
    IsOpen S → IsPreconnected S → (0 : ℂ) ∈ S → A ⊆ S → IsOpen A → A.Nonempty →
    (∀ s ∈ A, ∃ J : (D.ind (π s)).IntertwiningMap (D.ind ((titsLift D ls ε hw).act (π s))),
      (titsLift D ls ε hw).Realizes (π s) μ J ∧ ∀ f, R s f = (r s)⁻¹ • J f) →
    (∀ f, Flat D K π f → ∀ x ω, MeromorphicOn (coeff R f x ω) S) →
    (∀ t ∈ (fun s : ℂ => -conj s) '' A,
      ∃ J' : (D.ind ((titsLift D ls ε hw).act (π t))).IntertwiningMap (D.ind (π t)),
        ReverseIntegral (titsLift D ls ε hw) (π t) μ' J' ∧ ∀ g, R' t g = (r' t)⁻¹ • J' g) →
    (∀ g, Flat D K (fun s => (titsLift D ls ε hw).act (π s)) g → ∀ x ω,
      ∀ s ∈ S, MeromorphicAt (coeff R' g x ω) (-conj s)) →
    MeromorphicOn e S → AnalyticAt ℂ e 0 → e 0 ≠ 0 →
    AdjointScalars.{u,g} (titsLift D ls ε hw) r r' e A →
    (∀ᶠ s in imaginaryAxis,
      (∀ f, Flat D K π f → ∀ x ω, AnalyticAt ℂ (coeff R f x ω) s) ∧
      (∀ g, Flat D K (fun z => (titsLift D ls ε hw).act (π z)) g →
        ∀ x ω, AnalyticAt ℂ (coeff R' g x ω) s)) →
    ∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K ν b _ (e s • R s f) g = pairing K ν b _ f (R' s g) := by
  intro G _ _ _ _ _ _ _ V _ _ D K ν _ ls ε hw _ _ _ _ _ _ dm _ _ dn _ μ μ'
    π a b N L r r' e S A R R' H hπ _ _ hs hb hgl hcl hf hg hSo hSc hSz hAS hAo hAn hJr hRm hJr' hRm'
    hem hea _ hsc hreg
  let w := titsLift D ls ε hw
  refine adjointContinuation D K ν π (fun s => w.act (π s)) b e S A R R'
    H.compact H.isOpen H.iwasawa hb hf hg hSo hSc hSz hAS hAo hAn
    hem hea hRm hRm' hreg ?_
  intro s hsA f g
  obtain ⟨J, hJ, hr⟩ := hJr s hsA
  obtain ⟨J', hJ', hr'⟩ := hJr' (-conj s) ⟨s, hsA, rfl⟩
  have hraw := weylAdjoint D K ν w dm dn μ μ' (π s) (π (-conj s)) b J J' H
    (hs s) (hs (-conj s)) hb (line_dual hπ (L.invariant hgl hcl) s) hJ hJ' f g
  have hscalar := (arthurAdjoint.{u,g} w r r' e A).2 hsc s hsA
  rw [hr, hr', smul_smul, ← cross_conj ν b hb g, cross_smul_right, map_mul,
    cross_conj ν b hb, cross_smul_right, hscalar, hraw]

/-- Adjointness on the punctured imaginary axis for the continued families. -/
theorem reflectionAdjoint : ReflectionAdjointStatement.{u,g,v,x,y} := by
  intro G _ _ _ _ _ _ _ V _ _ D K ν _ ls ε hw _ _ _ _ _ _ dm _ _ dn _ μ μ'
    π a b N L r r' e S A R R' H hπ ha ha' hs hb hgl hcl hf hg hR hR'
  exact reflectionAdjointOfIntegrals D K ν ls ε hw dm dn μ μ' π a b N L r r' e S A R R'
    H hπ ha ha' hs hb hgl hcl hf hg hR.openSet hR.connected hR.zero hR.region hR.openRegion
    hR.nonempty hR.integral hR.meromorphicOn hR'.integral hR'.meromorphicOn

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
