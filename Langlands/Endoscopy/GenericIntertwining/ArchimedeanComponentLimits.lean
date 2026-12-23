import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTopology
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularProduct

/-! Passage to a regular value outside the original domain of scalar tests. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic Filter
open scoped Manifold _root_.Topology

universe u v b d i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 H} {G : Type*} [Group G] [TopologicalSpace G]
  {c : Component H G} {P Q : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {y : Q.ComplexDual}
  {A : σ.Space →L[ℂ] σ.Space} {B : τ.Space →L[ℂ] τ.Space}
  {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E] {U W : Set E}
  {p : E → P.ComplexDual} {q : E → Q.ComplexDual}
  {T : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}

omit [NormedSpace ℂ E] in
private theorem limit_linear_test {s : E}
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => ContinuousWithinAt f U s))
    {f : P.normalizedInductionSmooth σ x} (hf : f ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (L : Module.Dual ℂ (Q.normalizedInductionSmooth τ y)) :
    ContinuousWithinAt (fun t => L (inPicture x y (T t) f)) U s := by
  refine inPicture_pairing x y T ha hf (fun _ => L) (fun g => ContinuousWithinAt g U s)
    ?_ (fun _ _ hg hh => hg.mul hh) (ht f hf) (fun _ _ => continuousWithinAt_const)
  intro n g hg
  rw [show (∑ j, g j) = fun t => ∑ j, g j t from funext fun _ => Finset.sum_apply _ _ _]
  exact tendsto_finsetSum (f := g) (a := fun j => g j s) Finset.univ (fun j _ => hg j)

variable (hx : c.FlatAt σ (some A) x) (hy : c.FlatAt τ (some B) y)
  (hp : ∀ t, c.FlatAt σ (some A) (p t)) (hq : ∀ t, c.FlatAt τ (some B) (q t))

include hx hy hp hq in
/-- Compatibility at a removable point from the special tests alone. -/
theorem compatible_at_limit (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W ∩ U, c.Compatible (some A) (some B) (T t).toLinearMap)
    (s : E) (hl : Tested x y T (fun f => ContinuousWithinAt f U s))
    (hc : Continuous[P.smoothInductionTopology σ (p s), Q.smoothInductionTopology τ (q s)] (T s)) :
    c.Compatible (some A) (some B) (T s).toLinearMap := by
  have hd := (ht 0 (Submodule.zero_mem _) 0).2.1
  have : (𝓝[U] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd s)
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ x) := P.smoothInductionTopology σ x
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ y) := Q.smoothInductionTopology τ y
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (p s)) := P.smoothInductionTopology σ (p s)
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ (q s)) := Q.smoothInductionTopology τ (q s)
  let : T2Space ↥(Q.normalizedInductionSmooth τ y) := Q.t2Space_smoothInduction τ y
  have hj : Continuous (inPicture x y (T s)) :=
    (continuous_flatTransport τ (q s) y hτ).comp (hc.comp (continuous_flatTransport σ x (p s) hσ))
  apply compatible_of_picture hx (hq s) (y := y)
  apply (compatible_iff_twist hx.reflection hy.reflection _).mpr
  suffices eq : (inPicture x y (T s)) ∘ hx.reflection.twist =
      hy.reflection.twist ∘ (inPicture x y (T s)) from fun f => congrFun eq f
  apply Continuous.ext_on (P.dense_smoothInduction_kFinite σ x hσ)
    (hj.comp (continuous_twist_section hσ hx)) ((continuous_twist_section hτ hy).comp hj)
  intro f hf
  have hf' := kFinite_pull (hx A rfl).1 hx.reflection.twist A (fun _ _ => rfl) hf
  apply embed_injective τ y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let l := L.toLinearMap.comp (Q.normalizedInductionEmbed τ y)
  have h₁ := limit_linear_test ha hl hf' l
  have h₂ := limit_linear_test ha hl hf (l.comp hy.reflection.twist)
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact congrArg l (continue_twist hx hy ha ht ho hne
    (fun z hz => compatible_picture (hp z) hy (x := x) _ (he z hz)) t ht' hf)

include hx hy hp hq in
/-- The normalizing scalar is used only on an open part of the meromorphic
domain. A purely imaginary shift from the inducing summand is allowed. -/
theorem compatible_at_imaginary (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (ho : IsOpen W) (hne : W.Nonempty)
    {J : ∀ t, (Ind P σ (p t)).IntertwiningMap (Ind Q τ (q t))}
    (he : ∀ t ∈ W ∩ U, c.Compatible (some A) (some B) (J t).toLinearMap)
    (a : E → ℂ) (hn : ∀ t ∈ W ∩ U, T t = a t • J t)
    (hr : ∀ s, (∀ X, (p s X).re = 0) →
      Tested x y T (fun f => ContinuousWithinAt f U s) ∧
      Continuous[P.smoothInductionTopology σ (p s), Q.smoothInductionTopology τ (q s)] (T s))
    (s : E) {ν ξ : P.ComplexDual} (hs : p s = ν + ξ)
    (hν : ∀ X, (ν X).re = 0) (hξ : ∀ X, (ξ X).re = 0) :
    c.Compatible (some A) (some B) (T s).toLinearMap := by
  obtain ⟨hl,hc⟩ := hr s (by
    intro X
    rw [hs]
    change (ν X + ξ X).re = 0
    rw [Complex.add_re, hν, hξ, zero_add])
  refine compatible_at_limit hx hy hp hq hσ hτ ha ht ho hne ?_ s hl hc
  intro t h
  rw [hn t h]
  exact (he t h).smul (a t)

variable {w : WeylLift P Q} {B' : σ.Space →L[ℂ] σ.Space} {V : Set P.ComplexDual}

/-- Specialize the full operator from regularity of the special family and
compatibility on an open set. The specialization may lie outside the common domain. -/
def regularLift (M : w.MeromorphicFamily σ x)
    (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (hP : ∀ t, c.FlatAt σ (some A) t)
    (hQ : ∀ t, c.FlatAt (w.act σ) (some B') (w.parameter t))
    (ho : IsOpen V) (hne : V.Nonempty)
    (he : ∀ t ∈ V ∩ M.regular, c.Compatible (some A) (some B') (M.op t).toLinearMap)
    {s : P.ComplexDual} (hs : M.RegularAt s) :
    (c.induction P σ s (some A)).IntertwiningMap
      (c.induction Q (w.act σ) (w.parameter s) (some B')) :=
  lift (M.op s) (compatible_at_limit (hP x) (hQ x) hP hQ hσ (fun g => hσ (w.levi g)) ha M.mero ho hne he s
    hs.test hs.continuous)

section Specialization
variable (M : w.MeromorphicFamily σ x)
    (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (hP : ∀ t, c.FlatAt σ (some A) t)
    (hQ : ∀ t, c.FlatAt (w.act σ) (some B') (w.parameter t))
    (ho : IsOpen V) (hne : V.Nonempty)
    (he : ∀ t ∈ V ∩ M.regular, c.Compatible (some A) (some B') (M.op t).toLinearMap)
    {s : P.ComplexDual} (hs : M.RegularAt s)

theorem res_regularLift (F : c.induced P σ s (some A)) (b : Bool) :
    c.res _ (some B') b (regularLift M hσ ha hP hQ ho hne he hs F) =
      M.op s (c.res _ (some A) b F) := res_lift _ _ _ _

theorem continuous_regularLift :
    Continuous[c.topology σ s (some A), c.topology (w.act σ) (w.parameter s) (some B')]
      (regularLift M hσ ha hP hQ ho hne he hs) := continuous_lift _ _ hs.continuous

end Specialization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
