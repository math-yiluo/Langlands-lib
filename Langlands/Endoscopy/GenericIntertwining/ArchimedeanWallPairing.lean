import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallAverage
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallAdjoint

/-! # The initial pairing on opposite wall radicals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate _root_.InnerProductSpace Pointwise

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν ν' : P.ComplexDual}
  {𝔹 : Type d} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹] {L : Type e} [Group L]
  [TopologicalSpace L] [IsTopologicalGroup L] {S : RealReductiveGroup 𝔹 L}
  {T : ParabolicPair S} {H : P.splitPart}

/-- A parabolic in the wall Levi, oriented so its radical gives representatives
in the target radical. The split coordinate of the common Levi slice is on the
wall line, where the two half sums of roots cancel. -/
structure OppositeChart (w : WeylLift P Q) (H : P.splitPart) (T : ParabolicPair S) where
  ι : L →ₜ* G
  compact : ∀ k : S.maximalCompact, ι k.val ∈ R.maximalCompact
  forward : ∀ n : T.nilradicalSubgroup, ι n.val ∈ radical Q
  backward : ∀ n : T.nilradicalSubgroup, ι (S.cartan n.val) ∈ radical P
  levi : ∀ h : T.leviSlice, ∃ (m : Q.coverM (MonoidHom.id G)) (X : Q.splitPart),
    ι h.val.val = m.val * Q.coverA (MonoidHom.id G) X ∧
    w.split X ∈ ℝ ∙ H ∧ P.rho (w.split X) + Q.rho X = 0

private theorem inner_embed (F D : P.normalizedInductionSmooth σ ν) :
    ⟪P.normalizedInductionEmbed σ ν F, P.normalizedInductionEmbed σ ν D⟫_ℂ =
    ∫ k : R.maximalCompact, ⟪F.val k, D.val k⟫_ℂ ∂R.maximalCompactHaar := by
  change ⟪(P.normalizedInductionEmbed σ ν F : Lp σ.Space 2 R.maximalCompactHaar),
    (P.normalizedInductionEmbed σ ν D : Lp σ.Space 2 R.maximalCompactHaar)⟫_ℂ = _
  rw [P.coe_normalizedInductionEmbed, P.coe_normalizedInductionEmbed, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.coeFn_normalizedInductionRestrict σ ν F,
    P.coeFn_normalizedInductionRestrict σ ν D] with k hF hD
  rw [hF, hD]

private theorem cancel_exponents {z z' : ℂ} {a b : ℝ} (hz : z' = -conj z) (hr : a + b = 0) :
    conj (Complex.exp (-(z + a))) * Complex.exp (-(z' + b)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_neg, map_add, Complex.conj_ofReal,
    hz, show b = -a by linarith, Complex.ofReal_neg]
  ring_nf
  exact Complex.exp_zero

namespace OppositeChart

variable (c : OppositeChart w H T)

private theorem mixed (hw : w.rep = 1) (hσ : σ.IsUnitary) (hz : ν' H = -conj (ν H))
    (F : P.normalizedInductionSmooth σ ν)
    (D : Q.normalizedInductionSmooth (w.act σ) (w.parameter ν'))
    (h : T.leviSlice) (g : G) :
    ⟪F.val (g * c.ι h.val.val), D.val (g * c.ι h.val.val)⟫_ℂ = ⟪F.val g, D.val g⟫_ℂ := by
  obtain ⟨m, X, he, hx, hr⟩ := c.levi h
  let m' : P.coverM (MonoidHom.id G) := ⟨w.levi (Q.coverMIdHom m), (w.levi (Q.coverMIdHom m)).property⟩
  have hm : m'.val = m.val := by
    have e : m'.val = w.rep⁻¹ * m.val * w.rep := w.conjM (Q.coverMIdHom m)
    simpa only [hw, inv_one, one_mul, mul_one] using e
  have ha : P.coverA (MonoidHom.id G) (w.split X) = Q.coverA (MonoidHom.id G) X := by
    simpa only [hw, inv_one, one_mul, mul_one] using w.conjA X
  have hp := F.property.2 g m' (w.split X) 1
  have hq := D.property.2 g m X 1
  rw [Subgroup.coe_one, mul_one, hm, ha] at hp
  rw [Subgroup.coe_one, mul_one] at hq
  have hν : w.parameter ν' X = -conj (ν (w.split X)) := by
    change ν' (w.split X) = _
    obtain ⟨r, er⟩ := Submodule.mem_span_singleton.mp hx
    rw [← er, map_smul, map_smul, hz, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal, mul_neg]
  rw [he, ← mul_assoc, hp, hq, inner_smul_left, inner_smul_right, ← mul_assoc,
    cancel_exponents hν hr, one_mul]
  change ⟪σ.action (w.levi (Q.coverMIdHom m))⁻¹ (F.val g),
    σ.action (w.levi (Q.coverMIdHom m⁻¹)) (D.val g)⟫_ℂ = _
  rw [map_inv Q.coverMIdHom, map_inv w.levi]
  exact hσ _ _ _

variable [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  (μ : Measure T.nilradicalSubgroup) [IsHaarMeasure μ]

set_option maxHeartbeats 800000 in
theorem paired (hw : w.rep = 1) (hσ : σ.IsUnitary) (hz : ν' H = -conj (ν H))
    {A : w.Operator σ ν}
    {B : (Ind Q (w.act σ) (w.parameter ν')).IntertwiningMap (Ind P σ ν')}
    (hA : ∀ F : P.normalizedInductionSmooth σ ν,
      RadicalIntegral R μ (fun n => c.ι n.val) F.val (A F).val)
    (hB : ∀ D : Q.normalizedInductionSmooth (w.act σ) (w.parameter ν'),
      RadicalIntegral R μ (fun n => c.ι (S.cartan n.val)) D.val (B D).val)
    (x : P.ComplexDual) (y : Q.ComplexDual) :
    Paired (P.normalizedInductionEmbed σ x) (Q.normalizedInductionEmbed (w.act σ) y)
      (inPicture x y A) (inPicture y x B) := by
  let := S.secondCountableTopology
  let := S.locallyCompactSpace
  let := S.t2Space
  have : SecondCountableTopology T.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (T.nilradicalSubgroup : Set L)
  have hN : IsClosed (T.nilradicalSubgroup : Set L) := by
    convert T.isClosed_contractUnits.preimage S.isEmbedding.continuous using 1
    ext n
    exact T.toUnits_mem_contractUnits_iff.symm
  have : LocallyCompactSpace T.nilradicalSubgroup := hN.locallyCompactSpace
  intro F₀ D₀
  let F := flatTransport σ x ν F₀
  let D := flatTransport (w.act σ) y (w.parameter ν') D₀
  have hF := ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property
  have hD := ParabolicPair.continuous_of_mem_normalizedInductionSmooth D.property
  have ha := (hA F).pair_left (c.ι.continuous.comp continuous_subtype_val) hF hD
    (fun g n => radical_invariant D g ⟨_, (radical Q).inv_mem (c.forward n)⟩)
  have hb := (hB D).pair_right
    (c.ι.continuous.comp (S.continuous_cartan.comp continuous_subtype_val)) hD hF
    (fun g n => radical_invariant F g ⟨_, (radical P).inv_mem (c.backward n)⟩)
  have he := integral_cartan_radical T μ
    (Φ := fun g => average R F.val D.val (c.ι g))
    ((continuous_average R hF hD).comp c.ι.continuous)
    (by
      intro b g
      rw [map_mul]
      apply average_mul_left
      intro t
      rw [← map_inv]
      exact c.mixed hw hσ hz F D b⁻¹ t)
    (by
      intro g k
      rw [map_mul]
      exact average_mul_compact (R := R) hF hD _ ⟨_, c.compact k⟩)
  rw [inner_embed, inner_embed]
  refine Eq.trans ?_ (ha.trans (he.symm.trans (hb.symm.trans ?_)))
  · apply integral_congr_ae
    filter_upwards with k
    simp only [inPicture_apply, flatTransport_compact, F, D]
  · apply integral_congr_ae
    filter_upwards with k
    simp only [inPicture_apply, flatTransport_compact, F, D]

end OppositeChart

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
