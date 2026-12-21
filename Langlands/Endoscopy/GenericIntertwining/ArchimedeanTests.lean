import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPicture
import Langlands.Analysis.Meromorphic.ScalarIdentity

/-! # Scalar tests, meromorphic products and specialization in smooth induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic Filter Set
open scoped Manifold _root_.Topology

universe u v b c d i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {x : P.ComplexDual} {y : Q.ComplexDual} {z : S.ComplexDual}

section Families

variable {E : Type i} {p : E → P.ComplexDual} {q : E → Q.ComplexDual}
  {r : E → S.ComplexDual}

/-- Test a smooth intertwiner on a fixed input by a continuous
functional on the target Hilbert induction. -/
def pictureCoefficient (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t)))
    (F : P.normalizedInductionSmooth σ x)
    (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ) (t : E) : ℂ :=
  L (Q.normalizedInductionEmbed τ y (inPicture x y (A t) F))

/-- The scalar property `C` holds for all compact-finite inputs and all Hilbert tests. -/
def Tested (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t)))
    (C : (E → ℂ) → Prop) : Prop :=
  ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, ∀ L, C (pictureCoefficient x y A F L)

namespace Tested

variable {A D : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}
  {B : ∀ t, (Ind Q τ (q t)).IntertwiningMap (Ind S δ (r t))}
  {C : (E → ℂ) → Prop}

theorem smul (hA : Tested x y A C) {a : E → ℂ} {C' : (E → ℂ) → Prop}
    (ha : ∀ f, C f → C' (a * f)) : Tested x y (fun t => a t • A t) C' := by
  intro F hF L
  have he : pictureCoefficient x y (fun t => a t • A t) F L =
      a * pictureCoefficient x y A F L := by
    funext t
    simp only [pictureCoefficient, inPicture_smul, map_smul, smul_eq_mul, Pi.mul_apply]
  rw [he]
  exact ha _ (hA F hF L)

theorem comp (hB : Tested y z B C) (hA : Tested x y A C)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hs : ∀ (n : ℕ) (f : Fin n → E → ℂ), (∀ j, C (f j)) → C (∑ j, f j))
    (hm : ∀ f g, C f → C g → C (f * g)) :
    Tested x z (fun t => (B t).comp (A t)) C := by
  intro F hF L
  let Λ (t : E) := L.toLinearMap.comp
    ((S.normalizedInductionEmbed δ z).comp (inPicture y z (B t)))
  have he : pictureCoefficient x z (fun t => (B t).comp (A t)) F L =
      fun t => Λ t (inPicture x y (A t) F) := by
    funext t
    exact congrArg (fun H => L (S.normalizedInductionEmbed δ z H))
      (inPicture_comp x y (A t) z (B t) F)
  rw [he]
  exact inPicture_pairing x y A ha hF Λ C hs hm (hA F hF) fun V hV => hB V hV L

theorem comp_limit {l : Filter E} {s : E}
    (hB : Tested y z B (fun f => Tendsto f l (𝓝 (f s))))
    (hA : Tested x y A (fun f => Tendsto f l (𝓝 (f s))))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    Tested x z (fun t => (B t).comp (A t)) (fun f => Tendsto f l (𝓝 (f s))) := by
  refine hB.comp hA ha ?_ (fun _ _ hf hg => hf.mul hg)
  intro n f hf
  rw [show (∑ j, f j) = fun t => ∑ j, f j t from funext fun _ => Finset.sum_apply _ _ _]
  exact tendsto_finsetSum (f := f) (a := fun j => f j s) Finset.univ (fun j _ => hf j)

theorem eq_of_limits {l : Filter E} [l.NeBot] {s : E}
    (hA : Tested x y A (fun f => Tendsto f l (𝓝 (f s))))
    (hD : Tested x y D (fun f => Tendsto f l (𝓝 (f s))))
    (he : ∀ᶠ t in l, ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x y (A t) F = inPicture x y (D t) F) :
    ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x y (A s) F = inPicture x y (D s) F := by
  intro F hF
  apply embed_injective τ y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  refine tendsto_nhds_unique_of_eventuallyEq (hA F hF L) (hD F hF L) ?_
  filter_upwards [he] with t ht
  simp only [pictureCoefficient, ht F hF]

section Several

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {U V W : Set E}

theorem comp_analyticAt {s : E}
    (hB : Tested y z B (fun f => AnalyticAt ℂ f s))
    (hA : Tested x y A (fun f => AnalyticAt ℂ f s))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    Tested x z (fun t => (B t).comp (A t)) (fun f => AnalyticAt ℂ f s) :=
  hB.comp hA ha (fun _ _ hf => Finset.analyticAt_sum Finset.univ fun j _ => hf j)
    (fun _ _ hf hg => hf.mul hg)

theorem comp_meromorphic
    (hB : Tested y z B (fun f => IsMeromorphicOn 𝓘(ℂ, E) f V))
    (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    Tested x z (fun t => (B t).comp (A t)) (fun f => IsMeromorphicOn 𝓘(ℂ, E) f (U ∩ V)) := by
  have hu := hA 0 (Submodule.zero_mem _) 0
  have hv := hB 0 (Submodule.zero_mem _) 0
  have ho := hu.1.inter hv.1
  have hd := hu.2.1.inter_of_isOpen_right hv.2.1 hv.1
  have a : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, E) f (U ∩ V)) :=
    fun F hF L => (hA F hF L).restrict_domain ho hd inter_subset_left
  have b : Tested y z B (fun f => IsMeromorphicOn 𝓘(ℂ, E) f (U ∩ V)) :=
    fun F hF L => (hB F hF L).restrict_domain ho hd inter_subset_right
  refine b.comp a ha (fun _ _ hf => IsMeromorphicOn.sum Finset.univ ho hd (fun j _ => hf j)) ?_
  intro f g hf hg
  simpa only [inter_self] using hf.mul hg

/-- Continue an equality from a nonempty open set to the intersection
of the two holomorphy domains. -/
theorem eqOn_of_open
    (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (hD : Tested x y D (fun f => IsMeromorphicOn 𝓘(ℂ, E) f V))
    (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x y (A t) F = inPicture x y (D t) F) :
    ∀ t ∈ U ∩ V, ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x y (A t) F = inPicture x y (D t) F := by
  intro t ht F hF
  apply embed_injective τ y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  refine (hA F hF L).eqOn_of_eqOn_open (hD F hF L) ho hne ?_ ht
  intro s hs
  simp only [pictureCoefficient, he s hs F hF]

end Several
end Tested
end Families

theorem Tested.comp_line {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
    {r : ℂ → S.ComplexDual} {A : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}
    {B : ∀ t, (Ind Q τ (q t)).IntertwiningMap (Ind S δ (r t))} {U : Set ℂ}
    (hB : Tested y z B (fun f => MeromorphicOn f U))
    (hA : Tested x y A (fun f => MeromorphicOn f U))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    Tested x z (fun t => (B t).comp (A t)) (fun f => MeromorphicOn f U) :=
  hB.comp hA ha (fun _ _ hf => MeromorphicOn.sum fun j _ => hf j)
    (fun _ _ hf hg => hf.mul hg)

/-- Equality on compact-finite inputs in any one picture gives equality of
the full operators provided the source topology has compact-finite density
and both evaluations into Hilbert induction are continuous. -/
theorem eq_of_dense_tests {ν : P.ComplexDual} {μ : Q.ComplexDual}
    {A D : (Ind P σ ν).IntertwiningMap (Ind Q τ μ)}
    (he : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x y A F = inPicture x y D F)
    [TopologicalSpace (P.normalizedInductionSmooth σ ν)]
    (hd : Dense (kFiniteVectors (Ind P σ ν) R.maximalCompact :
      Set (P.normalizedInductionSmooth σ ν)))
    (hA : Continuous fun F => Q.normalizedInductionEmbed τ μ (A F))
    (hD : Continuous fun F => Q.normalizedInductionEmbed τ μ (D F)) :
    A = D := by
  have h := Continuous.ext_on hd hA hD
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  refine embed_injective τ μ (congrFun (h ?_) F)
  intro V hV
  have hK : flatTransport σ ν x V ∈ kFiniteVectors (Ind P σ x) R.maximalCompact :=
    map_mem_kFiniteVectors_of_intertwines_subgroup (flatTransport σ ν x).toLinearMap
      R.maximalCompact (flatTransport_ind σ ν x) hV
  have h' := he _ hK
  simp only [inPicture_apply, flatTransport_trans, flatTransport_self] at h'
  exact congrArg (Q.normalizedInductionEmbed τ μ) ((flatTransport τ μ y).injective h')

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
