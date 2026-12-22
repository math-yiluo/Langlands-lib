import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChartRegularity
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTopology

/-! # Smooth restriction of the normalized family at a regular point -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component

open Langlands.RealReductive Langlands.Archimedean Filter _root_.Topology
open scoped _root_.Topology

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P Q S : ParabolicPair R} {c : Component H G} {U : Subgroup H} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : Option (σ.Space →L[ℂ] σ.Space)}
  {p : ℂ → P.ComplexDual} {r C : ℂ → ℂ} {V : Set ℂ} {s : ℂ} {x : P.ComplexDual}

/-- Density of sections compact-finite on each chart in the topology of both restrictions. -/
theorem FlatAt.dense_both (hx : c.FlatAt σ D x) (hσ : σ.IsUnitary) :
    let : TopologicalSpace ↥(c.induced P σ x D) := c.topology σ x D
    Dense {F : c.induced P σ x D | ∀ b,
      c.res _ D b F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact} := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  have hd := P.dense_smoothInduction_kFinite σ x hσ
  cases D with
  | none =>
    let : TopologicalSpace ↥(c.induced P σ x none) := c.topology σ x none
    have hpi := dense_pi (α := fun _ : Bool => ↥(P.normalizedInductionSmooth σ x))
      (s := fun _ => ↑(kFiniteVectors (Ind P σ x) R.maximalCompact)) Set.univ (fun _ _ => hd)
    apply (hpi.preimage (c.independentHomeomorph σ x).isOpenMap).mono
    intro F hf b
    exact hf b trivial
  | some A =>
    let : TopologicalSpace ↥(c.induced P σ x (some A)) := c.topology σ x (some A)
    apply (hd.preimage (stableHomeomorph hσ hx).isOpenMap).mono
    intro F hf
    change c.res _ (some A) false F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact at hf
    rintro (_ | _)
    · exact hf
    · have he := hx.reflection.res_twist F false
      rw [Bool.not_false] at he
      rw [he]
      exact kFinite_pull (hx A rfl).1 hx.reflection.twist A (fun _ _ => rfl) hf

variable {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {t : ℂ → S.ComplexDual}
    {hp : ∀ z, c.FlatAt σ D (p z)}

/-- A way of reading a connected section on the source, with its compact-finiteness,
continuity and transport properties. -/
structure SourceChart (hp : ∀ z, c.FlatAt σ D (p z))
    (δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) (t : ℂ → S.ComplexDual) where
  read : ∀ z, c.induced P σ (p z) D →ₗ[ℂ] S.normalizedInductionSmooth δ (t z)
  continuous : Continuous[c.topology σ (p 0) D, S.smoothInductionTopology δ (t 0)] (read 0)
  finite : ∀ F, (∀ b, c.res _ D b F ∈ kFiniteVectors (Ind P σ (p 0)) R.maximalCompact) →
    read 0 F ∈ kFiniteVectors (Ind S δ (t 0)) R.maximalCompact
  transport : ∀ z F, read z (flat (hp 0) (hp z) F) = flatTransport δ (t 0) (t z) (read 0 F)

def SourceChart.ordinary (hp : ∀ z, c.FlatAt σ D (p z)) (b : Bool) : SourceChart hp σ p where
  read _ := c.res _ D b
  continuous := c.continuous_res σ (p 0) D b
  finite _ h := h b
  transport z F := res_flat (hp 0) (hp z) F b

def SourceChart.outer [IsTopologicalGroup G] (hp : ∀ z, c.FlatAt σ D (p z))
    (e : c.Outer P S) (hσ : σ.IsUnitary) :
    SourceChart hp (e.act σ) (fun z => e.parameter (p z)) where
  read z := e.translated σ (p z) D
  continuous := by
    let : TopologicalSpace ↥(c.induced P σ (p 0) D) := c.topology σ (p 0) D
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (p 0)) := P.smoothInductionTopology σ (p 0)
    let : TopologicalSpace ↥(S.normalizedInductionSmooth (e.act σ) (e.parameter (p 0))) :=
      S.smoothInductionTopology (e.act σ) (e.parameter (p 0))
    exact ((e.continuous_translateByτ hσ (p 0)).comp (c.continuous_res σ (p 0) D true)).congr
      fun F => (e.translated_eq D F).symm
  finite F h := by
    rw [e.translated_eq]
    exact kFinite_pull e.compact (e.translateByτ σ (p 0)) id (fun _ _ => rfl) (h true)
  transport z F := by rw [e.translated_eq, res_flat, e.translateByτ_flat, e.translated_eq]

variable {w : WeylLift S Q} {J N : ∀ z, w.Operator δ (t z)}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind S δ (t z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act δ) (w.parameter (t z)))}
    {E : Option ((w.act δ).Space →L[ℂ] (w.act δ).Space)}
    {ht : ∀ z, c.FlatAt (w.act δ) E (w.parameter (t z))}
    {J' N' : ∀ z, (c.induction P σ (p z) D).IntertwiningMap
      (c.induction Q (w.act δ) (w.parameter (t z)) E)}

/-- Pass from the equality of unnormalized germs to the restriction of the
normalized map on every smooth vector. Only continuity into the Hilbert target
is required at the specialization point. -/
theorem ChartRegularity.restrict_smooth (h : ChartRegularity hp ht J' N' r V)
    (hc : w.Chamber δ t J N Ω Ωw C r s V) (hh : w.HilbertTests δ t J N V)
    (hv : IsPreconnected V) (hz : 0 ∈ V) (hσ : σ.IsUnitary) (a : SourceChart hp δ t) (b : Bool)
    (hn : Continuous[c.topology σ (p 0) D, inferInstance] (fun F =>
      Q.normalizedInductionEmbed (w.act δ) (w.parameter (t 0)) (c.res _ E b (N' 0 F))))
    (he : ∀ᶠ z in 𝓝[≠] s, ∀ F, c.res _ E b (J' z F) = J z (a.read z F))
    (F : c.induced P σ (p 0) D) : c.res _ E b (N' 0 F) = N 0 (a.read 0 F) := by
  let : TopologicalSpace ↥(c.induced P σ (p 0) D) := c.topology σ (p 0) D
  let : TopologicalSpace ↥(S.normalizedInductionSmooth δ (t 0)) := S.smoothInductionTopology δ (t 0)
  apply embed_injective (w.act δ) (w.parameter (t 0))
  refine congrFun (Continuous.ext_on ((hp 0).dense_both hσ) hn (hh.value.comp a.continuous) ?_) F
  intro X hX
  apply congrArg (Q.normalizedInductionEmbed (w.act δ) (w.parameter (t 0)))
  apply h.restrict_finite hc hh hv hz hX (a.finite X hX) b
  filter_upwards [he] with z he'
  rw [he', a.transport]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
