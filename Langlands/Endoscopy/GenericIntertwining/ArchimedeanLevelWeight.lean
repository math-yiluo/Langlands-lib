import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelComparison

/-! # The convergence weight and normalized comparison of a Levi refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Set
open Langlands.Analysis.Meromorphic
open scoped Manifold

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi} {w : WeylLift Q S}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}

/-- Pull the inner multiplier back to the ambient split parameter. -/
def refinementMultiplier (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
    (c : Q.ComplexDual → ℂ) (z : (P.refinement Q).ComplexDual) : ℂ :=
  c ((refinementExponents P Q).symm z).1

theorem refinementMultiplier_apply (c : Q.ComplexDual → ℂ) (x : Q.ComplexDual) (y : P.ComplexDual) :
    refinementMultiplier P Q c (P.parabolicRefinementParameter Q x y) = c x := by
  change c ((refinementExponents P Q).symm (refinementExponents P Q (x, y))).1 = c x
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem meromorphic_refinementMultiplier {c : Q.ComplexDual → ℂ} {D : Set Q.ComplexDual}
    (h : IsMeromorphicOn 𝓘(ℂ, Q.ComplexDual) c D) :
    IsMeromorphicOn 𝓘(ℂ, (P.refinement Q).ComplexDual) (refinementMultiplier P Q c)
      {z | ((refinementExponents P Q).symm z).1 ∈ D} :=
  (h.pullback_fst P.ComplexDual).pullback_equiv (refinementExponents P Q).symm

/-- On the outer zero Levi the outer coordinate of the refined height vanishes. -/
theorem refinement_height (Q : ParabolicPair P.zeroLevi) (g : P.zeroLeviSubgroup) :
    (P.refinement Q).iwasawaHeight g = P.refinementSplitEquiv Q (Q.iwasawaHeight g, 0) := by
  obtain ⟨k, s, rfl⟩ := Q.exists_compact_mul_inducing g
  have hk : ((k : P.zeroLeviSubgroup) : G) ∈ R.maximalCompact := by
    change (k : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
    rw [← P.zeroLevi_maximalCompact]
    exact k.property
  obtain ⟨z, hz, n, hn, he⟩ := Q.exists_eq_mul_of_mem_inducingSubgroup s.property
  let Z : Q.leviSubgroup := ⟨z, hz⟩
  have hZ : Q.inducingLevi s = Z := Subtype.ext (Q.inducingLevi_eq hz hn he)
  let X := P.refinementSplitEquiv Q (Q.splitCoord Z, 0)
  have hm := P.coe_mem_refinement_zeroLeviSubgroup Q (Q.zeroLeviPart Z).property
  let m : (P.refinement Q).leviSubgroup := ⟨_, hm.1⟩
  let l := m * (P.refinement Q).splitPartExp X
  have hl : (l : G) = z := by
    change ((Q.zeroLeviPart Z : P.zeroLeviSubgroup) : G) *
      ((P.refinement Q).splitPartExp (P.refinementSplitEquiv Q (Q.splitCoord Z, 0)) : G) = z
    rw [ParabolicPair.coe_splitPartExp, ← ParabolicPair.coverA_id,
      ← P.coe_coverA_id_refinement_left, Q.coverA_id, ← Q.coe_splitPartExp,
      ← Subgroup.coe_mul, Q.zeroLeviPart_mul_splitPartExp]
  have hn' : (n : G) ∈ (P.refinement Q).nilradicalSubgroup :=
    P.map_nilradicalSubgroup_le_refinement Q ⟨n, hn, rfl⟩
  have hs : (l : G) * (n : G) = ((s : P.zeroLeviSubgroup) : G) := by
    rw [hl, ← Subgroup.coe_mul, he]
  let t : (P.refinement Q).inducingSubgroup := ⟨((s : P.zeroLeviSubgroup) : G), by
    rw [← hs]
    exact (P.refinement Q).inducingSubgroup.mul_mem
      ((P.refinement Q).leviSubgroup_le_inducingSubgroup l.property)
      ((P.refinement Q).nilradicalSubgroup_le_inducingSubgroup hn')⟩
  have ht : (P.refinement Q).inducingLevi t = l :=
    Subtype.ext ((P.refinement Q).inducingLevi_eq l.property hn' hs)
  rw [Q.iwasawaHeight_eq (k := k) (s := s) rfl, hZ]
  refine ((P.refinement Q).iwasawaHeight_eq (k := ⟨_, hk⟩) (s := t) rfl).trans ?_
  rw [ht]
  exact (P.refinement Q).splitCoord_mul_splitPartExp (m := m) hm X

theorem height_quotientEquiv (w : WeylLift Q S) (z : w.domain) :
    w.ambient.height (w.quotientEquiv z) = P.refinementSplitEquiv Q (w.height z, 0) := by
  induction z using Quotient.inductionOn with
  | _ n => exact refinement_height Q ((n : P.zeroLeviSubgroup)⁻¹ * w.rep)

theorem weight_quotientEquiv (w : WeylLift Q S) (x : Q.ComplexDual) (y : P.ComplexDual)
    (z : w.domain) :
    w.ambient.weight (P.parabolicRefinementParameter Q x y) (w.quotientEquiv z) = w.weight x z := by
  rw [weight, weight, height_quotientEquiv, P.parabolicRefinementParameter_apply, P.rho_refinement,
    map_zero, map_zero, add_zero, add_zero]

variable [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
  [BorelSpace w.ambient.domain] {μ : Measure w.domain} {ξ : Measure w.ambient.domain}

/-- The ambient weight is integrable precisely for the inner convergence region,
with the outer exponent free. -/
theorem integrable_ambient_iff (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (x : Q.ComplexDual) (y : P.ComplexDual) :
    Integrable (w.ambient.weight (P.parabolicRefinementParameter Q x y)) ξ ↔
      Integrable (w.weight x) μ := by
  rw [← hm.map_eq, integrable_map_measure (w.ambient.continuous_weight _).aestronglyMeasurable
    hm.measurable.aemeasurable]
  simp only [Function.comp_def, weight_quotientEquiv]

theorem ambient_initial (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hx : x ∈ interior {z | Integrable (w.weight z) μ}) (y : P.ComplexDual) :
    P.parabolicRefinementParameter Q x y ∈ interior {z | Integrable (w.ambient.weight z) ξ} := by
  let e := refinementExponents P Q
  let W := (Prod.fst : Q.ComplexDual × P.ComplexDual → Q.ComplexDual) ⁻¹'
    interior {z | Integrable (w.weight z) μ}
  have hsub : e '' W ⊆ {z | Integrable (w.ambient.weight z) ξ} := by
    rintro _ ⟨t, ht, rfl⟩
    have hi : t.1 ∈ {z | Integrable (w.weight z) μ} := interior_subset ht
    exact (integrable_ambient_iff hm t.1 t.2).mpr hi
  exact interior_maximal hsub
    (e.toHomeomorph.isOpenMap _ (isOpen_interior.preimage continuous_fst)) ⟨(x, y), hx, rfl⟩

variable [BorelSpace w.domain] [IsFiniteMeasureOnCompacts μ]
  {A : w.MeromorphicFamily σ x}
  {N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)}
  {c : Q.ComplexDual → ℂ} {d : (P.refinement Q).ComplexDual → ℂ}
  {W : Set (Q.ComplexDual × P.ComplexDual)}

/-- Derive the relation on compact translates from the inner measure law,
quotient compatibility and scalar matching on a nonempty open set. -/
theorem OnLevels.of_byIntegral
    (ha : Langlands.Archimedean.IsAdmissible (w.ambient.act (P.refinementCoefficient Q σ)).action
      (P.refinement S).zeroLevi.maximalCompact)
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hA : A.ByIntegral μ c) (hN : N.ByIntegral ξ d) (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W, d (P.parabolicRefinementParameter Q t.1 t.2) = c t.1) :
    OnLevels A N := by
  obtain ⟨_, _, J, hJ, hj⟩ := hA
  obtain ⟨_, _, T, hT, ht⟩ := hN
  obtain ⟨r, hr⟩ := w.exists_integrable_inversionCone hμ hw
  obtain ⟨z, hz⟩ := Q.nonempty_positiveConeTranslate r
  have h : OnLevels J T := by
    apply of_integrals ha hm hJ hT ((w.isOpen_inversionCone r).preimage
      (continuous_fst (Y := P.ComplexDual))) ⟨(z, 0), w.mem_inversionCone le_rfl hz⟩
    exact fun t hu => ⟨hr hu, ambient_initial hm (hr hu) t.2⟩
  exact h.normalize ha hj.agrees ht.agrees ho hne he

theorem OnLevels.of_refinementMultiplier
    (ha : Langlands.Archimedean.IsAdmissible (w.ambient.act (P.refinementCoefficient Q σ)).action
      (P.refinement S).zeroLevi.maximalCompact)
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hA : A.ByIntegral μ c) (hN : N.ByIntegral ξ (refinementMultiplier P Q c)) :
    OnLevels A N :=
  of_byIntegral ha hμ hw hm hA hN isOpen_univ univ_nonempty
    (fun t _ => refinementMultiplier_apply c t.1 t.2)

/-- Induction in stages for the regular, normalized operators at imaginary parameters. -/
theorem comparison_of_level_integrals [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
    {a : JacquetCell U} [SFinite a.μ] {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ}
    {L : Whittaker.functionals V ψ (Ind Q σ x)}
    {L' : Whittaker.functionals V ψ (Ind S (w.act σ) (w.parameter x))}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)}
    {Ω' : ∀ z, Whittaker.functionals U χ (Ind (P.refinement S) (P.refinementCoefficient S (w.act σ)) z)}
    (hσ : σ.IsUnitary) (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (ha : Langlands.Archimedean.IsAdmissible (w.ambient.act (P.refinementCoefficient Q σ)).action
      (P.refinement S).zeroLevi.maximalCompact)
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives)
    (hm : MeasurePreserving w.quotientEquiv μ ξ)
    (hA : A.ByIntegral μ c) (hN : N.ByIntegral ξ d) (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W, d (P.parabolicRefinementParameter Q t.1 t.2) = c t.1)
    {r : ℂ} (hJ : A.ComparisonAt x r L L') (h₁ : JacquetStages a χ σ x L.val Ω)
    (h₂ : JacquetStages a χ (w.act σ) (w.parameter x) L'.val Ω') :
    N.ComparisonAt (P.parabolicRefinementParameter Q x y) r
      (Ω (P.parabolicRefinementParameter Q x y))
      (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))) := by
  have hz : ∀ Z, (P.parabolicRefinementParameter Q x y Z).re = 0 := by
    intro Z
    obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv Q).surjective Z
    rw [P.parabolicRefinementParameter_apply, Complex.add_re, hx, hy, zero_add]
  have h := OnLevels.of_byIntegral ha hμ hw hm hA hN ho hne he
  exact h.comparison_of_stages hσ (hA.regular.mem x hx) (hN.regular.mem _ hz)
    (hN.regular.at_imaginary hz) hJ h₁ h₂

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
