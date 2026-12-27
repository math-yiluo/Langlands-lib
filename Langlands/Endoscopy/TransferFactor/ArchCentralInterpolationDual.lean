import Langlands.Endoscopy.TransferFactor.ArchCentralProductInterpolation
import Langlands.Endoscopy.TransferFactor.ArchCentralDistribution
import Langlands.Endoscopy.Transfer.ArchimedeanMatchingProof

/-! # Interpolation and linear forms on the stable quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Interpolates
variable {X R V : Type*} [AddCommGroup V] [Module ℂ V] {E : X → R → ℂ} {d : X → ℂ}

/-- It suffices to have a separating subfamily of rows on the common space. -/
theorem of_separating {J : Type*} (p : X → V) (L : J → V →ₗ[ℂ] ℂ) (r : J → R)
    (he : ∀ j x, L j (p x) = E x (r j)) (hs : ∀ v, (∀ j, L j v = 0) → v = 0)
    (D : V →ₗ[ℂ] ℂ) (hd : ∀ x, D (p x) = d x) : Interpolates E d := by
  apply iff_relations.mpr
  intro s a ha
  have hz : ∑ x : s, a x • p x.val = 0 := by
    apply hs
    intro j
    rw [map_sum]
    simpa only [map_smul, he, smul_eq_mul] using ha (r j)
  simpa only [map_sum, map_smul, hd, smul_eq_mul, map_zero] using congrArg D hz

/-- When the parameters sample every vector and all rows are linear on that
space, simultaneous interpolation gives a unique algebraic linear form. -/
theorem existsUnique_linear (h : Interpolates E d) (p : X → V)
    (hp : Function.Surjective p) (L : R → V →ₗ[ℂ] ℂ) (he : ∀ r x, L r (p x) = E x r) :
    ∃! D : V →ₗ[ℂ] ℂ, ∀ x, D (p x) = d x := by
  classical
  choose f hf using hp
  have local_form (s : Finset V) : ∃ D : V →ₗ[ℂ] ℂ, ∀ v ∈ s, D v = d (f v) := by
    obtain ⟨c, hc⟩ := h (s.image f)
    refine ⟨∑ r ∈ c.support, c r • L r, fun v hv => ?_⟩
    rw [← hc (f v) (Finset.mem_image_of_mem f hv)]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
      LinearMap.smul_apply, ← he, hf]
  let D : V →ₗ[ℂ] ℂ := {
    toFun := fun v => d (f v)
    map_add' := by
      intro a b
      obtain ⟨D, hD⟩ := local_form {a, b, a+b}
      rw [← hD _ (by simp : a + b ∈ ({a, b, a+b} : Finset V)),
        ← hD a (by simp), ← hD b (by simp), map_add]
    map_smul' := by
      intro c a
      obtain ⟨D, hD⟩ := local_form {a, c • a}
      rw [← hD (c • a) (by simp), ← hD a (by simp), map_smul]
      rfl }
  have hD (x : X) : D (p x) = d x := by
    apply h.eq (x := f (p x))
    funext r
    rw [← he, ← he, hf]
  refine ⟨D, hD, fun D' hD' => LinearMap.ext fun v => ?_⟩
  rw [← hf v, hD', hD]

end Interpolates

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u v
attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl

namespace Local.Model
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] {L : Local Z K} (B : L.Model)

/-- The source transfers to the stable quotient, and the target enters it
with the twist determinant required by the raw convention. -/
def sampleClass : L.Sample → B.Space :=
  Sum.elim (fun f => B.transfer ((invariant L.C.D B.M L.C.V B.h).proj f))
    (fun g => (stableSpace L.C.S L.C.W B.k B.T).proj
      (twistDet L.C.N • (⟨g.val, (aux_eq L.C.S L.C.W).symm ▸ g.property⟩ :
        (aux L.C.S L.C.W).tests)))

theorem sampleClass_surjective : Function.Surjective B.sampleClass := by
  intro x
  obtain ⟨g, hg⟩ := (stableSpace L.C.S L.C.W B.k B.T).proj_surjective x
  refine ⟨.inr (toAux L.C.S L.C.W ((twistDet L.C.N)⁻¹ • g)), ?_⟩
  change (stableSpace L.C.S L.C.W B.k B.T).proj
    (twistDet L.C.N • ((twistDet L.C.N)⁻¹ • g)) = x
  rwa [smul_inv_smul₀ (twistDet_ne_zero L.C.N)]

def chosen (δ : L.C.N.rows L.C.E) : L.Row := ⟨δ, B.R δ, B.T δ.val⟩

theorem raw_chosen (δ : L.C.N.rows L.C.E) (x : L.Sample) :
    B.raw (B.chosen δ) (B.sampleClass x) = L.regular x (B.chosen δ) := by
  have hn := mul_ne_zero (twistDet_ne_zero L.C.N)
    (Complex.ofReal_ne_zero.mpr (target_pos L.C.E δ.val).ne')
  rw [raw, LinearMap.smul_apply, smul_eq_mul]
  apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
  rw [mul_assoc]
  cases x with
  | inl f =>
    exact (B.law f δ).trans
      (row_transferSum L.C.N L.C.D B.M L.C.S L.C.V L.C.W B.h B.k B.R B.T L.C.b δ f)
  | inr g =>
    let g' : (aux L.C.S L.C.W).tests := ⟨g.val, (aux_eq L.C.S L.C.W).symm ▸ g.property⟩
    change stable L.C.S L.C.W B.k B.T δ.val (twistDet L.C.N • g') = _
    rw [map_smul, smul_eq_mul, stable_apply L.C.S L.C.W B.k B.T δ.val g' (B.roots δ)]
    rfl

theorem raw_separates (x : B.Space) (h : ∀ δ, B.raw (B.chosen δ) x = 0) : x = 0 := by
  apply B.determines.eq_of_eval_eq
  intro δ
  change B.eval δ x = B.eval δ 0
  rw [map_zero]
  have hn := mul_ne_zero (twistDet_ne_zero L.C.N)
    (Complex.ofReal_ne_zero.mpr (target_pos L.C.E δ.val).ne')
  exact (mul_eq_zero.mp (show (twistDet L.C.N * (targetRoot δ.val : ℂ))⁻¹ * B.eval δ x = 0
    from h δ)).resolve_left (inv_ne_zero hn)

theorem interpolates {d : L.Sample → ℂ} (D : B.Space →ₗ[ℂ] ℂ)
    (hd : ∀ x, D (B.sampleClass x) = d x) : Interpolates L.regular d :=
  Interpolates.of_separating B.sampleClass (fun δ => B.raw (B.chosen δ)) B.chosen
    B.raw_chosen B.raw_separates D hd

variable [FiniteDimensional ℝ L.C.V] [FiniteDimensional ℝ L.C.W]

theorem raw_sampleClass (hb : FactorLaw L.C.N L.C.D L.C.S L.C.b) (r : L.Row)
    (x : L.Sample) : B.raw r (B.sampleClass x) = L.regular x r := by
  have ind := (Transfer.Archimedean.matching L.C.G L.C.H L.C.J L.C.V L.C.W L.C.α
    L.C.β L.C.φ L.C.N L.C.D L.C.E L.C.S).2.2.2.2 L.C.b hb L.C.matchesAtOne.1
  refine (B.raw_chosen r.δ x).trans ?_
  cases x with
  | inl f => exact ((ind f L.C.g).1 r.δ (B.R r.δ) r.R (B.T r.δ.val) r.T).1
  | inr g => exact ((ind L.C.f g).1 r.δ (B.R r.δ) r.R (B.T r.δ.val) r.T).2

theorem interpolates_iff (hb : FactorLaw L.C.N L.C.D L.C.S L.C.b) (d : L.Sample → ℂ) :
    Interpolates L.regular d ↔ ∃! D : B.Space →ₗ[ℂ] ℂ, ∀ x, D (B.sampleClass x) = d x := by
  refine ⟨fun h => h.existsUnique_linear B.sampleClass B.sampleClass_surjective B.raw
    (B.raw_sampleClass hb), ?_⟩
  rintro ⟨D, hd, _⟩
  exact B.interpolates D hd

end Local.Model
end Langlands.Endoscopy.TransferFactor.ArchCentral
