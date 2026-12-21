import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAlignment
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTests

/-! # Continuation of a length-additive smooth Weyl product -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Product

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open MeasureTheory Filter Set
open scoped Manifold _root_.Topology

universe u v b i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}
  {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {x : P.ComplexDual} {y : Q.ComplexDual}

/-- Multiply successive operators with the zero-Levi correction for the chosen lift. -/
def join (A : a.Operator σ ν) (B : b.Operator (a.act σ) (a.parameter ν)) : w.Operator σ ν :=
  (p.align σ ν).comp (B.comp A)

theorem join_smul (A : a.Operator σ ν) (B : b.Operator (a.act σ) (a.parameter ν)) (c d : ℂ) :
    p.join (c • A) (d • B) = (c * d) • p.join A B := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  change p.align σ ν (d • B (c • A F)) = (c * d) • p.align σ ν (B (A F))
  rw [map_smul, map_smul, map_smul, smul_smul, mul_comm]

/-- In fixed coordinates the correction does not change with the exponent. -/
theorem inPicture_align (ν x : P.ComplexDual)
    (F : S.normalizedInductionSmooth (b.act (a.act σ)) (b.parameter (a.parameter x))) :
    inPicture (b.parameter (a.parameter x)) (w.parameter x) (p.align σ ν) F = p.align σ x F := by
  apply ext_compact
  intro k
  simp only [inPicture_apply, flatTransport_compact, align_apply]

theorem inPicture_join (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : a.Operator σ ν) (B : b.Operator (a.act σ) (a.parameter ν))
    (F : P.normalizedInductionSmooth σ x) :
    inPicture x (w.parameter x) (p.join A B) F =
      p.align σ x (inPicture y (b.parameter (a.parameter x)) B (inPicture x y A F)) := by
  rw [join, inPicture_comp x (b.parameter (a.parameter x)), inPicture_align, inPicture_comp x y]

variable {E : Type i} {r : E → P.ComplexDual}
  {A : ∀ t, a.Operator σ (r t)}
  {B : ∀ t, b.Operator (a.act σ) (a.parameter (r t))}
  {J : ∀ t, w.Operator σ (r t)}

theorem tested_align {C : (E → ℂ) → Prop} (hc : ∀ c : ℂ, C (fun _ => c)) :
    Tested (b.parameter (a.parameter x)) (w.parameter x) (fun t => p.align σ (r t)) C := by
  intro F _ L
  unfold pictureCoefficient
  simp only [inPicture_align]
  apply hc

variable (ha : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hb : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)

include ha hb

theorem join_limit {l : Filter E} {s : E}
    (hA : Tested x y A (fun f => Tendsto f l (𝓝 (f s))))
    (hB : Tested y (b.parameter (a.parameter x)) B (fun f => Tendsto f l (𝓝 (f s)))) :
    Tested x (w.parameter x) (fun t => p.join (A t) (B t))
      (fun f => Tendsto f l (𝓝 (f s))) :=
  Tested.comp_limit (p.tested_align (fun _ => tendsto_const_nhds)) (hB.comp_limit hA ha) hb

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {U V D W : Set E}

theorem join_analyticAt {s : E}
    (hA : Tested x y A (fun f => AnalyticAt ℂ f s))
    (hB : Tested y (b.parameter (a.parameter x)) B (fun f => AnalyticAt ℂ f s)) :
    Tested x (w.parameter x) (fun t => p.join (A t) (B t)) (fun f => AnalyticAt ℂ f s) :=
  Tested.comp_analyticAt (p.tested_align (fun _ => analyticAt_const)) (hB.comp_analyticAt hA ha) hb

theorem join_meromorphic
    (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (hB : Tested y (b.parameter (a.parameter x)) B (fun f => IsMeromorphicOn 𝓘(ℂ, E) f V)) :
    Tested x (w.parameter x) (fun t => p.join (A t) (B t))
      (fun f => IsMeromorphicOn 𝓘(ℂ, E) f (U ∩ V)) := by
  have h := p.tested_align (σ := σ) (r := r) (x := x)
    (C := fun f => IsMeromorphicOn 𝓘(ℂ, E) f univ) isMeromorphicOn_const
  simpa only [inter_univ, join] using h.comp_meromorphic (hB.comp_meromorphic hA ha) hb

variable (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
  (hB : Tested y (b.parameter (a.parameter x)) B (fun f => IsMeromorphicOn 𝓘(ℂ, E) f V))
  (hJ : Tested x (w.parameter x) J (fun f => IsMeromorphicOn 𝓘(ℂ, E) f D))

include hA hB hJ

/-- Continue an equality on a nonempty open region, allowing the three
families to have different holomorphy domains. -/
theorem eq_join_of_open (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W ∩ (D ∩ (U ∩ V)), J t = p.join (A t) (B t)) :
    ∀ t ∈ D ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J t) F =
        inPicture x (w.parameter x) (p.join (A t) (B t)) F := by
  apply hJ.eqOn_of_open (p.join_meromorphic ha hb hA hB) ho hne
  intro t ht F _
  rw [he t ht]

/-- Fubini on the simultaneous convergence region gives the meromorphic
product, with no integral hypothesis away from that region. -/
theorem eq_join_of_integrals
    [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
    [SFinite μ] [SFinite η] (hc : MeasurePreserving p.chart (μ.prod η) ξ)
    (ho : IsOpen W) (hne : W.Nonempty)
    (hi : ∀ t ∈ W ∩ (D ∩ (U ∩ V)),
      a.Realizes μ (A t) ∧ b.Realizes η (B t) ∧ w.Realizes ξ (J t)) :
    ∀ t ∈ D ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J t) F =
        inPicture x (w.parameter x) (p.join (A t) (B t)) F := by
  apply p.eq_join_of_open ha hb hA hB hJ ho hne
  intro t ht
  obtain ⟨h₁, h₂, h⟩ := hi t ht
  exact p.eq_align_comp hc h₁ h₂ h

/-- The factors only need to multiply on the convergence region. The
untwisted integrals need no assigned values at singular parameters. -/
theorem eq_join_of_scaled_integrals
    [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
    [SFinite μ] [SFinite η] (hc : MeasurePreserving p.chart (μ.prod η) ξ)
    (ho : IsOpen W) (hne : W.Nonempty)
    (hi : ∀ t ∈ W ∩ (D ∩ (U ∩ V)), ∃ (c d : ℂ) (A₀ : a.Operator σ (r t))
        (B₀ : b.Operator (a.act σ) (a.parameter (r t))) (J₀ : w.Operator σ (r t)),
        a.Realizes μ A₀ ∧ b.Realizes η B₀ ∧ w.Realizes ξ J₀ ∧
        A t = c • A₀ ∧ B t = d • B₀ ∧ J t = (c * d) • J₀) :
    ∀ t ∈ D ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J t) F =
        inPicture x (w.parameter x) (p.join (A t) (B t)) F := by
  apply p.eq_join_of_open ha hb hA hB hJ ho hne
  intro t ht
  obtain ⟨c, d, A₀, B₀, J₀, h₁, h₂, h, e₁, e₂, e⟩ := hi t ht
  have hj : J₀ = p.join A₀ B₀ := p.eq_align_comp hc h₁ h₂ h
  rw [e₁, e₂, e, hj, join_smul]

/-- Pass to regular values, even if a chosen common domain excluded the
point. Only scalar continuity at that point is needed for this step. -/
theorem eq_join_at {s : E}
    (he : ∀ t ∈ D ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J t) F =
        inPicture x (w.parameter x) (p.join (A t) (B t)) F)
    (hAc : Tested x y A (fun f => ContinuousAt f s))
    (hBc : Tested y (b.parameter (a.parameter x)) B (fun f => ContinuousAt f s))
    (hJc : Tested x (w.parameter x) J (fun f => ContinuousAt f s)) :
    ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J s) F =
        inPicture x (w.parameter x) (p.join (A s) (B s)) F := by
  have h := p.join_meromorphic ha hb hA hB 0 (Submodule.zero_mem _) 0
  have hd := (hJ 0 (Submodule.zero_mem _) 0).2.1.inter_of_isOpen_right h.2.1 h.1
  let l := 𝓝[D ∩ (U ∩ V)] s
  have hl : l ≤ 𝓝 s := nhdsWithin_le_nhds
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd s)
  apply Tested.eq_of_limits (l := l) (s := s)
  · exact fun F hF L => (hJc F hF L).tendsto.mono_left hl
  · apply p.join_limit ha hb (y := y)
    · exact fun F hF L => (hAc F hF L).tendsto.mono_left hl
    · exact fun F hF L => (hBc F hF L).tendsto.mono_left hl
  · exact mem_of_superset self_mem_nhdsWithin he

/-- Deduce an operator identity on the whole smooth source at a regular
value, given density and continuity into the target Hilbert space. -/
theorem eq_join_smooth {s : E}
    (he : ∀ t ∈ D ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J t) F =
        inPicture x (w.parameter x) (p.join (A t) (B t)) F)
    (hAc : Tested x y A (fun f => ContinuousAt f s))
    (hBc : Tested y (b.parameter (a.parameter x)) B (fun f => ContinuousAt f s))
    (hJc : Tested x (w.parameter x) J (fun f => ContinuousAt f s))
    [TopologicalSpace (P.normalizedInductionSmooth σ (r s))]
    (hd : Dense (kFiniteVectors (Ind P σ (r s)) R.maximalCompact :
      Set (P.normalizedInductionSmooth σ (r s))))
    (hc : Continuous fun F => S.normalizedInductionEmbed (w.act σ) (w.parameter (r s)) (J s F))
    (hp : Continuous fun F => S.normalizedInductionEmbed (w.act σ) (w.parameter (r s))
      (p.join (A s) (B s) F)) :
    J s = p.join (A s) (B s) :=
  eq_of_dense_tests (p.eq_join_at ha hb hA hB hJ he hAc hBc hJc) hd hc hp

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Product
