import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral

/-! # Normalized parabolic descent of twisted orbital integrals

Proof of `ParabolicOrbitStatement`: the ambient quotient measure is pushed from
`A\M × U × K`, the inner integral over `U × K` is computed by the commutator change of
variables, and the discriminant relation cancels the scalars.
-/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration HarmonicAnalysis Topology
open scoped NNReal ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

namespace ParabolicChart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} [TopologicalSpace X]
  {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : ParabolicChart B C)

omit [IsTopologicalGroup G] [BorelSpace G] [IsTopologicalGroup M] in
/-- Conjugation by a Levi element commutes with the twisted Levi inclusion. -/
theorem conj_i (m : M) (y : Y) : B.conj (P.i m) (P.j y) = P.j (C.conj m y) := by
  simp only [TwistedSpace.conj, P.right, P.left, map_inv]

omit [IsTopologicalGroup G] [BorelSpace G] [IsTopologicalGroup M] in
/-- Conjugating `j(y)` by `u ∈ U` multiplies it on the right by the commutator coordinate. -/
theorem conj_U (y : Y) (u : P.U) :
    B.conj u.val (P.j y) = B.right (P.j y) (P.commutator y u).val := by
  have hw : B.ad (P.j y) ((P.adU y).symm u⁻¹).val = u.val⁻¹ := by
    rw [← P.restrict, ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_inv]
  have hr : B.right (P.j y) ((P.adU y).symm u⁻¹).val =
      B.left (B.ad (P.j y) ((P.adU y).symm u⁻¹).val) (P.j y) :=
    ((B.chart (P.j y)).apply_symm_apply (B.right (P.j y) ((P.adU y).symm u⁻¹).val)).symm
  simp only [commutator, Subgroup.coe_mul, B.right_mul, TwistedSpace.conj]
  rw [hr, hw]

omit [IsTopologicalGroup G] [BorelSpace G] [IsTopologicalGroup M] in
/-- Conjugation of `j(p)` by `i(m) u k`, in the coordinates of the test integral. -/
theorem conj_iuk (p : Y) (m : M) (u : P.U) (k : P.K) :
    B.conj (P.i m * (u.val * k.val)) (P.j p) =
      B.conj k.val (B.right (P.j (C.conj m p)) (P.commutator (C.conj m p) u).val) := by
  rw [B.conj_mul, B.conj_mul, P.conj_i, P.conj_U]

end ParabolicChart

/-- Normalized parabolic descent: `d_M` times the Levi orbital integral of the normalized
constant term equals `d_G` times the ambient orbital integral. -/
theorem parabolicOrbit : ParabolicOrbitStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P dg _ dm _ hI p A H l r e he hp
    hl hr a dG dM hJ hd ω hω hU f hf
  classical
  by_cases hH : H ≤ ω.ker
  swap
  · have hA : ¬ A ≤ (ω.comp P.i.toMonoidHom).ker := by
      intro hA
      apply hH
      intro h hh
      obtain ⟨x, hx⟩ := e.surjective ⟨h, hh⟩
      have h1 : ω (P.i x.val) = 1 := hA x.property
      rw [← he x, hx] at h1
      exact h1
    simp only [orbital, weightedOrbit, hH, hA, ↓reduceDIte, Pi.zero_apply, integral_zero,
      mul_zero]
  have hA : A ≤ (ω.comp P.i.toMonoidHom).ker := by
    intro x hx
    have h1 : (e ⟨x, hx⟩).val ∈ H := (e ⟨x, hx⟩).property
    rw [he] at h1
    exact hH h1
  let : SecondCountableTopology P.U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology P.K := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace P.U := P.closed.locallyCompactSpace
  let : CompactSpace P.K := isCompact_iff_compactSpace.mp P.compact
  let : SecondCountableTopology (LeftQuotient A) :=
    (leftQuotient_isOpenQuotientMap A).secondCountableTopology
  let : LocallyCompactSpace (LeftQuotient A) := leftQuotient_locallyCompactSpace A
  let : l.ν.Regular := l.compat.regular
  have hν := P.quotientMeasure dg dm hI A H l r e he hp
  have hc : Continuous P.uk := by unfold ParabolicChart.uk; fun_prop
  have hqm : Measurable (quotientProductMap A H P.i P.uk (fun a => he a ▸ (e a).property)) :=
    (continuous_quotientProductMap A H P.i P.uk hc _).measurable
  set F := weightedOrbit B (P.j p) hr ω f with hF
  set q := quotientProductMap A H P.i P.uk (fun a => he a ▸ (e a).property) with hq
  have hFm : AEStronglyMeasurable F r.ν := hf.aestronglyMeasurable
  rw [hν] at hf hFm
  have hfi : Integrable (F ∘ q) (l.ν.prod (P.du.prod P.dk)) :=
    (integrable_map_measure hFm hqm.aemeasurable).mp hf
  have hamb : orbital B (P.j p) hr r ω f =
      ∫ x, ∫ z, F (q (x, z)) ∂(P.du.prod P.dk) ∂l.ν := by
    change ∫ x, F x ∂r.ν = _
    rw [hν, integral_map hqm.aemeasurable hFm]
    exact integral_prod (F ∘ q) hfi
  have hconj : Continuous (fun z : G × X => B.conj z.1 z.2) := by
    unfold TwistedSpace.conj
    exact P.ambient.continuous_right.comp
      ((P.ambient.continuous_left.comp ((continuous_inv.comp continuous_fst).prodMk
        continuous_snd)).prodMk continuous_fst)
  have key : ∀ x : LeftQuotient A, ∫ z, F (q (x, z)) ∂(P.du.prod P.dk) =
      ((a : ℂ) * (P.root p : ℂ))⁻¹ *
        weightedOrbit C p hl (ω.comp P.i.toMonoidHom) (P.constant ω f) x := by
    intro x
    induction x using Quotient.inductionOn with
    | h m =>
      let g : P.U × P.K → ℂ := fun z =>
        (ω z.2.val : ℂ) * f (B.conj z.2.val (B.right (P.j (C.conj m p)) z.1.val))
      have hg : Continuous g :=
        (hω.comp (continuous_subtype_val.comp continuous_snd)).mul
          (f.continuous.comp (hconj.comp ((continuous_subtype_val.comp continuous_snd).prodMk
            (P.ambient.continuous_right.comp (continuous_const.prodMk
              (continuous_subtype_val.comp continuous_fst))))))
      have hcm : Measurable (P.commutator (C.conj m p)) :=
        (((P.adU (C.conj m p)).symm.continuous.comp continuous_inv).mul continuous_id).measurable
      have h1 : ∀ z : P.U × P.K, F (q (Quotient.mk _ m, z)) =
          (ω (P.i m) : ℂ) * g (Prod.map (P.commutator (C.conj m p)) id z) := by
        intro z
        have h0 : F (q (Quotient.mk _ m, z)) =
            (ω (P.i m * (z.1.val * z.2.val)) : ℂ) *
              f (B.conj (P.i m * (z.1.val * z.2.val)) (P.j p)) := by
          simp only [F, weightedOrbit, hH, ↓reduceDIte]
          rfl
        have hu : ω z.1.val = 1 := hU z.1.property
        rw [h0, P.conj_iuk, map_mul, map_mul, hu, one_mul, Units.val_mul]
        simp only [g, Prod.map_fst, Prod.map_snd, id]
        ring
      have h2 : ∫ z, g (Prod.map (P.commutator (C.conj m p)) id z) ∂(P.du.prod P.dk) =
          ((a : ℝ) : ℂ)⁻¹ * ∫ z, g z ∂(P.du.prod P.dk) := by
        rw [← integral_map (hcm.prodMap measurable_id).aemeasurable hg.aestronglyMeasurable,
          ← Measure.map_prod_map _ _ hcm measurable_id, (hJ.2 m).1, Measure.map_id,
          Measure.prod_smul_left, integral_smul_measure]
        simp [ENNReal.toReal_inv, Complex.real_smul]
      simp_rw [h1]
      rw [integral_const_mul, h2]
      have h3 : weightedOrbit C p hl (ω.comp P.i.toMonoidHom) (P.constant ω f)
          (Quotient.mk _ m) = (ω (P.i m) : ℂ) *
            ((P.root (C.conj m p) : ℂ) * ∫ z, g z ∂(P.du.prod P.dk)) := by
        simp only [weightedOrbit, hA, ↓reduceDIte]
        rfl
      rw [h3, (hJ.2 m).2]
      have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
      have hroot : (P.root p : ℂ) ≠ 0 := by exact_mod_cast (P.positive p).ne'
      field_simp
  rw [hamb]
  simp_rw [key]
  rw [integral_const_mul, hd]
  change dM * ∫ x, weightedOrbit C p hl (ω.comp P.i.toMonoidHom) (P.constant ω f) x ∂l.ν = _
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast hJ.1.ne'
  have hroot : (P.root p : ℂ) ≠ 0 := by exact_mod_cast (P.positive p).ne'
  field_simp


end Langlands.Endoscopy.SimultaneousTransfer
