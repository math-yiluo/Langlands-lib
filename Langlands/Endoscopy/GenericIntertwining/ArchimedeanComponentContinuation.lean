import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentTests

/-! # Continuation of the reflection equation -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open scoped Manifold

section Graph
variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  {c : Component H G} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {W : Submodule ℂ (H → E)} {Y : Submodule ℂ (H → V)}
  {A : E →L[ℂ] E} {B : V →L[ℂ] V}

/-- Reflection of a single subgroup section in the stable case. -/
def Reflection.twist (a : c.Reflection W A) : W →ₗ[ℂ] W where
  toFun f := ⟨_, a.preserves f⟩
  map_add' f g := Subtype.ext (funext fun x => map_add A (f.val (c.τ x)) (g.val (c.τ x)))
  map_smul' z f := Subtype.ext (funext fun x => map_smul A z (f.val (c.τ x)))

theorem Reflection.res_twist (a : c.Reflection W A) (F : c.full W (some A)) (b : Bool) :
    c.res W (some A) (!b) F = a.twist (c.res W (some A) b F) := by
  apply Subtype.ext
  funext x
  have h := (c.restriction W (some A) F).property b (c.τ x) A rfl
  rw [twist_twice] at h
  exact h

theorem compatible_iff_twist (a : c.Reflection W A) (d : c.Reflection Y B) (T : W →ₗ[ℂ] Y) :
    c.Compatible (some A) (some B) T ↔ ∀ f, T (a.twist f) = d.twist (T f) := by
  constructor
  · intro h f
    let F := (c.stable a).symm f
    have hf : c.res W (some A) false F = f := (c.stable a).apply_symm_apply f
    have he := d.res_twist (c.diagonal _ _ T h F) false
    rw [res_diagonal, res_diagonal, a.res_twist, hf] at he
    exact he
  · intro h F b x Z hZ
    obtain rfl := Option.mem_some_iff.mp hZ
    change (T (c.res _ _ (!b) F)).val (c.τ x) = _
    rw [a.res_twist, h]
    change B ((T (c.res _ _ b F)).val (c.τ (c.τ x))) = _
    rw [twist_twice]

end Graph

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

/-- Fixed algebraic tests suffice here since all outputs on a single
compact-finite input belong to a common finite-dimensional subspace. -/
theorem meromorphic_linear_test
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    {f : P.normalizedInductionSmooth σ x} (hf : f ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (L : Module.Dual ℂ (Q.normalizedInductionSmooth τ y)) :
    IsMeromorphicOn 𝓘(ℂ, E) (fun t => L (inPicture x y (T t) f)) U := by
  have hu := ht f hf 0
  refine inPicture_pairing x y T ha hf (fun _ => L)
    (fun g => IsMeromorphicOn 𝓘(ℂ, E) g U) ?_ ?_ (ht f hf) ?_
  · intro n g hg
    exact IsMeromorphicOn.sum _ hu.1 hu.2.1 (fun j _ => hg j)
  · intro g h hg hh
    simpa only [Set.inter_self] using hg.mul hh
  · intro v _
    exact (isMeromorphicOn_const (L v)).restrict_domain hu.1 hu.2.1 (Set.subset_univ _)

theorem FlatAt.reflection (hx : c.FlatAt σ (some A) x) :
    c.Reflection (P.normalizedInductionSmooth σ x) A := (hx A rfl).2

variable (hx : c.FlatAt σ (some A) x) (hy : c.FlatAt τ (some B) y)

/-- Continue the equation in the fixed picture, first on compact-finite vectors. -/
theorem continue_twist
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W ∩ U, c.Compatible (some A) (some B) (inPicture x y (T t)))
    (t : E) (hu : t ∈ U) {f : P.normalizedInductionSmooth σ x}
    (hf : f ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    inPicture x y (T t) (hx.reflection.twist f) = hy.reflection.twist (inPicture x y (T t) f) := by
  have hf' := kFinite_pull (hx A rfl).1 hx.reflection.twist A (fun _ _ => rfl) hf
  apply embed_injective τ y
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let l := L.toLinearMap.comp (Q.normalizedInductionEmbed τ y)
  have h₁ := meromorphic_linear_test ha ht hf' l
  have h₂ := meromorphic_linear_test ha ht hf (l.comp hy.reflection.twist)
  refine h₁.eqOn_of_eqOn_open h₂ ho hne ?_ (show t ∈ U ∩ U from ⟨hu,hu⟩)
  intro s hs
  exact congrArg l ((compatible_iff_twist hx.reflection hy.reflection _).mp
    (he s ⟨hs.1,hs.2.1⟩) f)

/-- Extend from compact-finite vectors by density in the subgroup topology,
then return to the varying fibers. All continuity assumptions refer to the
subgroup picture. -/
theorem continue_compatible
    [TopologicalSpace (P.normalizedInductionSmooth σ x)]
    [TopologicalSpace (Q.normalizedInductionSmooth τ y)] [T2Space (Q.normalizedInductionSmooth τ y)]
    (hd : Dense (kFiniteVectors (Ind P σ x) R.maximalCompact : Set (P.normalizedInductionSmooth σ x)))
    (hs : Continuous hx.reflection.twist) (hdst : Continuous hy.reflection.twist)
    (hp : ∀ t, c.FlatAt σ (some A) (p t)) (hq : ∀ t, c.FlatAt τ (some B) (q t))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (ht : Tested x y T (fun f => IsMeromorphicOn 𝓘(ℂ, E) f U))
    (ho : IsOpen W) (hne : W.Nonempty)
    (he : ∀ t ∈ W ∩ U, c.Compatible (some A) (some B) (T t).toLinearMap)
    (t : E) (hu : t ∈ U) (hc : Continuous (inPicture x y (T t))) :
    c.Compatible (some A) (some B) (T t).toLinearMap := by
  apply compatible_of_picture hx (hq t) (y := y)
  apply (compatible_iff_twist hx.reflection hy.reflection _).mpr
  have eq := Continuous.ext_on hd (hc.comp hs) (hdst.comp hc) (fun _ hf =>
    continue_twist hx hy ha ht ho hne
      (fun s hw => compatible_picture (hp s) hy (x := x) _ (he s hw)) t hu hf)
  exact fun f => congrFun eq f

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
