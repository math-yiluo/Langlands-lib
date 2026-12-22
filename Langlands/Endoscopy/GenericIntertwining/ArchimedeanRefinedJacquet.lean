import Langlands.Endoscopy.GenericIntertwining.ArchimedeanStep
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntire
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFinite
import Langlands.Representation.RealReductive.SmoothInductionHilbertEquiv

/-! # Restriction of a continued Jacquet functional through the inducing representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory _root_.Topology

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {α : A.ComplexDual}
  {x y : P.ComplexDual} {p : ℂ → P.ComplexDual}

theorem ParameterLine.refine (h : ParameterLine p) (α : A.ComplexDual) :
    ParameterLine (fun z => P.parabolicRefinementParameter A α (p z)) := by
  obtain ⟨x, d, rfl⟩ := h
  refine ⟨P.parabolicRefinementParameter A α x, P.parabolicRefinementParameter A 0 d, ?_⟩
  funext z
  apply LinearMap.ext
  intro X
  obtain ⟨⟨a, b⟩, rfl⟩ := (P.refinementSplitEquiv A).surjective X
  change P.parabolicRefinementParameter A α (x + z • d) _ =
    P.parabolicRefinementParameter A α x _ + z * P.parabolicRefinementParameter A 0 d _
  simp only [ParabolicPair.parabolicRefinementParameter_apply]
  change α a + (x b + z * d b) = α a + x b + z * (0 + d b)
  rw [zero_add, add_assoc]

private theorem level_compact (H : WeylLift.refinedSource τ α x) (y : P.ComplexDual)
    (k : R.maximalCompact) :
    ParabolicPair.levelSection τ α y k
      (flatTransport (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x)
        (P.parabolicRefinementParameter A α y) H) = ParabolicPair.levelSection τ α x k H := by
  refine ext_compact τ α ?_
  intro j
  have hj : ((j : P.zeroLeviSubgroup) : G) ∈ R.maximalCompact := by
    change (j : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
    rw [← P.zeroLevi_maximalCompact]
    exact j.property
  rw [ParabolicPair.levelSection_apply, ParabolicPair.levelSection_apply]
  exact flatTransport_compact (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x)
    (P.parabolicRefinementParameter A α y) H ⟨_, R.maximalCompact.mul_mem k.property hj⟩

private theorem stages_transport (H : WeylLift.refinedSource τ α x) (y : P.ComplexDual) :
    ParabolicPair.stagesSection τ α y
        (flatTransport (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x)
          (P.parabolicRefinementParameter A α y) H) =
      flatTransport (A.normalizedInduction τ α) x y (ParabolicPair.stagesSection τ α x H) := by
  refine ext_compact (A.normalizedInduction τ α) y ?_
  intro k
  refine (ParabolicPair.stagesSection_apply τ α y _ k).trans ?_
  refine (congrArg (A.normalizedInductionEmbed τ α) (level_compact H y k)).trans ?_
  exact (ParabolicPair.stagesSection_apply τ α x H k).symm.trans
    (flatTransport_compact (A.normalizedInduction τ α) x y (ParabolicPair.stagesSection τ α x H) k).symm

set_option maxHeartbeats 700000 in
/-- Varying the outer exponent multiplies the entire inner section by a single scalar. -/
theorem level_transport (H : WeylLift.refinedSource τ α x) (y : P.ComplexDual) (g : G) :
    ParabolicPair.levelSection τ α y g
        (flatTransport (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x)
          (P.parabolicRefinementParameter A α y) H) =
      Complex.exp ((x - y) (P.iwasawaHeight g)) • ParabolicPair.levelSection τ α x g H := by
  apply A.injective_normalizedInductionEmbed τ α
  refine (ParabolicPair.stagesSection_apply τ α y _ g).symm.trans ?_
  rw [stages_transport, flatTransport_apply, ParabolicPair.stagesSection_apply, map_smul]
  rfl

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {c : JacquetCell U}
  {ω : Module.Dual ℂ σ.Space} {Λ : Module.Dual ℂ (A.normalizedInductionSmooth τ α)}
  {Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x)}
  {Ψ : ∀ x : P.ComplexDual, Whittaker.functionals U χ
    (Ind (P.refinement A) (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x))}

/-- Continue with the inner exponent fixed. Only the outer integral must converge
in an outer chamber, even if the inner exponent is far from convergence. -/
structure RefinedJacquet (c : JacquetCell U) (χ : U →* ℂˣ)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup) (α : A.ComplexDual)
    (Λ : Module.Dual ℂ (A.normalizedInductionSmooth τ α))
    (Ψ : ∀ x : P.ComplexDual, Whittaker.functionals U χ
      (Ind (P.refinement A) (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x))) : Prop where
  chamber : ∃ t : ℝ, ∀ x ∈ P.positiveConeTranslate t,
    OuterJacquet c χ (fun g => ParabolicPair.levelSection τ α x g) Λ (Ψ x).val
  analytic : ∀ p : ℂ → P.ComplexDual, ParameterLine p →
    ∀ f : ∀ z, WeylLift.refinedSource τ α (p z),
      Flat (P.refinementCoefficient A τ) (fun z => P.parabolicRefinementParameter A α (p z)) f →
      AnalyticOnNhd ℂ (fun z => (Ψ (p z)).val (f z)) Set.univ

theorem RefinedJacquet.of_heredity [SFinite c.μ] {d : JacquetCell U}
    {ℓ : Module.Dual ℂ (P.refinementCoefficient A τ).Space}
    {Φ : ∀ y, Whittaker.functionals U χ (Ind (P.refinement A) (P.refinementCoefficient A τ) y)}
    (hd : EntireJacquet d χ (P.refinementCoefficient A τ) ℓ Φ)
    (t : ℝ) (h : ∀ x ∈ P.positiveConeTranslate t,
      Nonempty (HeredityData c χ τ α x Λ (Φ (P.parabolicRefinementParameter A α x)).val)) :
    RefinedJacquet c χ τ α Λ (fun x => Φ (P.parabolicRefinementParameter A α x)) :=
  ⟨⟨t, fun x hx => (h x hx).some.outer⟩, fun _ hp => hd.analytic _ (hp.refine α)⟩

/-- For each pair of sections the comparison on the Levi suffices at every
translate. The outer exponent need not lie in either convergence chamber. -/
theorem RefinedJacquet.compare (h : RefinedJacquet c χ τ α Λ Ψ)
    (hΩ : EntireJacquet c χ σ ω Ω) (F : P.normalizedInductionSmooth σ x)
    (H : WeylLift.refinedSource τ α x)
    (hF : ∀ g, Λ (ParabolicPair.levelSection τ α x g H) = ω (F.val g)) :
    (Ψ x).val H = (Ω x).val F := by
  obtain ⟨t, ht⟩ := h.chamber
  obtain ⟨u, hu⟩ := hΩ.chamber
  obtain ⟨y, hy⟩ := P.nonempty_positiveConeTranslate (max t u)
  let p := fun z : ℂ => x + z • (y - x)
  have hp : ParameterLine p := ⟨_, _, rfl⟩
  let q := fun z => P.parabolicRefinementParameter A α (p z)
  let f := fun z => flatTransport σ x (p z) F
  let a := fun z => flatTransport (P.refinementCoefficient A τ)
    (P.parabolicRefinementParameter A α x) (q z) H
  have hf : Flat σ p f := fun z k hk => (flatTransport_compact σ _ _ F ⟨k, hk⟩).trans
    (flatTransport_compact σ _ _ F ⟨k, hk⟩).symm
  have ha : Flat (P.refinementCoefficient A τ) q a := fun z k hk =>
    (flatTransport_compact _ _ _ H ⟨k, hk⟩).trans (flatTransport_compact _ _ _ H ⟨k, hk⟩).symm
  have e : (Ψ (p 0)).val (a 0) = (Ω (p 0)).val (f 0) := by
    apply (h.analytic p hp a ha).eqOn_of_preconnected_of_eventuallyEq (hΩ.analytic p hp f hf)
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) _ (Set.mem_univ 0)
    have hy' : p 1 ∈ P.positiveConeTranslate (max t u) := by
      simpa only [p, one_smul, add_sub_cancel] using hy
    filter_upwards [((P.isOpen_positiveConeTranslate (max t u)).preimage hp.continuous).mem_nhds
      (show (1 : ℂ) ∈ p ⁻¹' P.positiveConeTranslate (max t u) from hy')] with z hz
    have h₁ := ht (p z) (fun i hi X hX => lt_of_le_of_lt (le_max_left t u) (hz i hi X hX))
    have h₂ := hu (p z) (fun i hi X hX => lt_of_le_of_lt (le_max_right t u) (hz i hi X hX))
    rw [← (h₁ (a z)).2, ← (h₂ (f z)).2]
    apply integral_congr_ae
    filter_upwards with n
    dsimp only [integrand, a, f, q]
    rw [level_transport, map_smul, hF, flatTransport_apply, map_smul]
  have hp₀ : p 0 = x := by simp [p]
  let l (y : P.ComplexDual) := (Ψ y).val (flatTransport (P.refinementCoefficient A τ)
    (P.parabolicRefinementParameter A α x) (P.parabolicRefinementParameter A α y) H)
  let r (y : P.ComplexDual) := (Ω y).val (flatTransport σ x y F)
  change l (p 0) = r (p 0) at e
  rw [hp₀] at e
  simpa only [l, r, flatTransport_self] using e

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
