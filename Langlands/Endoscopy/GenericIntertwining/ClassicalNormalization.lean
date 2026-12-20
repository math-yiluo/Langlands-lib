import Langlands.Endoscopy.GenericIntertwining.ArthurLine
import Langlands.Endoscopy.GenericIntertwining.ExceptionalApplication

/-! # The classical comparison with the unexpanded Arthur normalization -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalTable

open Filter InversionProduct
open scoped _root_.Topology

universe u v k

variable {m : ℕ} {κ : Type k} {T : ClassicalTable m} {d : Direction m} {l : List (Root m)}
    {σ : SignedPermutation m} {A : ArthurLine κ} {lam : κ → ℂˣ}

/-- The root and factor decomposition of a single dual adjoint action, with
maximal factors compared to the signed spectral table. -/
structure ArthurReduction (T : ClassicalTable m) (d : Direction m) (l : List (Root m))
    (A : ArthurLine κ) (lam : κ → ℂˣ) where
  factor : Root m → ArthurLine κ
  correction : Root m → ℂˣ
  decompose : A.Decomposes l factor
  match_step : ∀ i ∈ l, (factor i).Matches lam (T.step d i) (correction i)

namespace ArthurReduction

variable (h : ArthurReduction T d l A lam)

include h

theorem scalar : A.scalar lam =ᶠ[𝓝[≠] 0] T.normalizer d l := by
  rw [← T.normalizer_eq]
  exact h.decompose.normalizer h.match_step

theorem scalar_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), A.scalar lam z ≠ 0 := by
  filter_upwards [h.decompose.normalizer h.match_step, (T.product d l).normalizer_ne]
    with z hz hn
  exact hz.symm ▸ hn

/-- The coefficient times the original scalar has a holomorphic extension
with value one along the line. -/
theorem extends_one (ht : T.Stable σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) :
    LocalFactor.ExtendsAtZero ((fun z => (T.coefficients d l z).prod) * A.scalar lam) 1 := by
  obtain ⟨hp, hs⟩ := SignedPermutation.stable ht.pairs ht.dual ht.residual
  have h0 := (T.product d l).extendsAtZero (h.decompose.normalizer h.match_step)
  rwa [T.ratio_product d σ l hl he, hp, hs, mul_one, Units.val_one, T.coefficient_eq] at h0

/-- Convert the defining inverse scalar normalization on the punctured
line to the product form, without dividing by the value at zero. -/
theorem rescale {X : ℂ → Type*} {Y : ℂ → Type*} [∀ z, AddCommGroup (Y z)]
    [∀ z, Module ℂ (Y z)] {J R : ∀ z, X z → Y z}
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, R z f = (A.scalar lam z)⁻¹ • J z f) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, J z f = T.normalizer d l z • R z f := by
  filter_upwards [h.scalar, h.scalar_ne, hn] with z eq hz he f
  rw [he, ← eq, smul_inv_smul₀ hz]

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E F : Parabolic G}
    {π : ℂ → Representation ℂ D.M V}

/-- Ordinary comparison for an operator normalized by the single Arthur scalar. -/
theorem whittaker {w : Lift D E}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    (ht : T.Stable σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (x : w.LineEvaluations π J R) {s : ℂ} (hs : s ∈ x.S)
    (hr : ∀ᶠ z in 𝓝[≠] s, w.HasReduction (π z) (J z) (x.Ω z) (x.Ωw z)
      (T.coefficients d l z))
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), R z f = (A.scalar lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (x.Ω 0) (x.Ωw 0) :=
  T.whittaker d ht hl he x hs hr (h.rescale (J := fun z f => J z f) (R := fun z f => R z f) hn)

/-- Translation to the other component with a separate input scalar on
the original parameter. Its identification only requires the root fields
and the three evaluations used by Arthur's factor. -/
theorem exceptional (ε : Conjugator D F) (w : Lift D D) (π : ℂ → Representation ℂ D.M V)
    {J R : ∀ z, (F.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (ht : T.Stable σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (x : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ x.K) {s : ℂ} (hs : s ∈ x.S)
    (hr : ∀ᶠ z in 𝓝[≠] s, (ε.residual w).HasReduction (ε.toLift.act (π z)) (J z)
      (x.Ω z) (x.Ωw z) (T.coefficients d l z))
    {B : ArthurLine κ} (hb : B.roots.Perm A.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : F.sections (ε.toLift.act (π z)),
      R z f = (B.scalar lam z)⁻¹ • J z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (x.Ω 0)
      (ε.target w (π 0) (x.Ωw 0)) := by
  apply T.exceptional ε w d π ht hl he x hε hs hr
  apply h.rescale (J := fun z f => J z f) (R := fun z f => R z f)
  filter_upwards [ArthurLine.scalar_congr lam hb h₀ h₁ h₂, hn] with z eq hz
  rwa [← eq]

end ArthurReduction
end Langlands.Endoscopy.GenericIntertwining.ClassicalTable
