import Langlands.Endoscopy.CoTempered.ComponentAssignment
import Langlands.Endoscopy.ECR.DerivativeExtension

/-! # Specializing the action determined by generic twisted traces -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Aubert.Twisted BaseChange MeasureTheory Filter _root_.Topology

universe g r s h z j
namespace ComponentFamily
variable {G : Type g} [Group G] {K : Subgroup G} (D : IndexTwo K)
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]

/-- Regard the action of the outside involution as a twisted extension
of the restricted representation. -/
def extension (σ : Representation ℂ G V) :
    ECR.TwistedExtension D.conjugation (σ.comp K.subtype) where
  op :=
    { toLinearMap := σ D.ε
      invFun := σ D.ε
      left_inv := D.epsilon_epsilon σ
      right_inv := D.epsilon_epsilon σ }
  intertwine := D.restrict_epsilon σ
  involutive := D.epsilon_epsilon σ

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TotallyDisconnectedSpace G] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure]

/-- A comparison of distributions only, on the identity component with
the two outside operators inserted in the traces. -/
def TraceAgreement (σ : Representation ℂ G V) (ρ : Representation ℂ G W) (t : ℂ) : Prop :=
  ∃ (a : IsAdmissible (σ.comp K.subtype)) (b : IsAdmissible (ρ.comp K.subtype)),
    twistedDistribution μ (σ.comp K.subtype) a (σ D.ε) =
      t • twistedDistribution μ (ρ.comp K.subtype) b (ρ D.ε)

/-- On an irreducible fibre every connected intertwiner has the scalar
prescribed by the twisted characters, including a vanishing intertwiner. -/
theorem outside_of_trace {σ : Representation ℂ G V} {ρ : Representation ℂ G W}
    {t : ℂ} (tr : TraceAgreement D μ σ ρ t)
    (i : Representation.IsIrreducible (σ.comp K.subtype))
    (j : Representation.IsIrreducible (ρ.comp K.subtype))
    (c : V →ₗ[ℂ] W) (hc : ∀ (k : K) x, c (σ k x) = ρ k (c x)) (v : V) :
    c (σ D.ε v) = t • ρ D.ε (c v) := by
  obtain ⟨a, b, ht⟩ := tr
  let P : Representation.IntertwiningMap (σ.comp K.subtype) (ρ.comp K.subtype) :=
    ⟨c, fun k => LinearMap.ext (hc k)⟩
  rcases Representation.IsIrreducible.bijective_or_eq_zero P with hp | hp
  · let e : Representation.Equiv (σ.comp K.subtype) (ρ.comp K.subtype) :=
      Representation.Equiv.mk (LinearEquiv.ofBijective c hp) (fun k => LinearMap.ext (hc k))
    exact ((extension D σ).trace_scale_iff D.continuousConjugation.continuous
      D.conjugation_conjugation a i μ (extension D ρ) b e t).mp ht v
  · have hz : c = 0 := congrArg (fun f => f.toLinearMap) hp
    simp only [hz, LinearMap.zero_apply, map_zero, smul_zero]

/-- The trace comparison is required only on nearby parameters where
both restrictions are irreducible. -/
def GenericTrace (σ : ℂ → Representation ℂ G V) (ρ : ℂ → Representation ℂ G W)
    (t : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), Representation.IsIrreducible ((σ z).comp K.subtype) →
    Representation.IsIrreducible ((ρ z).comp K.subtype) → TraceAgreement D μ (σ z) (ρ z) t

variable {D μ} {σ : ℂ → Representation ℂ G V} {ρ : ℂ → Representation ℂ G W}
    {c : V →ₗ[ℂ] W} (C : ComponentFamily D σ ρ c)

include C in
/-- The special fibre inherits the prescribed scalar. No simplicity or
admissibility of the restriction at zero is used. -/
theorem outside_of_generic_trace {t : ℂ} (tr : GenericTrace D μ σ ρ t) (v : V) :
    c (σ 0 D.ε v) = t • ρ 0 D.ε (c v) := by
  unfold GenericTrace at tr
  let F := 𝓝[≠] (0 : ℂ) ⊓ 𝓟 {z | Representation.IsIrreducible ((σ z).comp K.subtype) ∧
    Representation.IsIrreducible ((ρ z).comp K.subtype)}
  have : F.NeBot := frequently_iff_neBot.mp C.generic
  have hF : F ≤ 𝓝 0 := inf_le_left.trans nhdsWithin_le_nhds
  have hirr : ∀ᶠ z in F, Representation.IsIrreducible ((σ z).comp K.subtype) ∧
      Representation.IsIrreducible ((ρ z).comp K.subtype) :=
    mem_inf_of_right (mem_principal_self _)
  have eq : ∀ᶠ z in F, ρ z D.ε (C.comparison.op z (σ z D.ε v)) = t • C.comparison.op z v := by
    filter_upwards [hirr, tr.filter_mono (show F ≤ 𝓝[≠] (0 : ℂ) from inf_le_left),
      C.comparison.intertwines.filter_mono hF] with z hz htr hc
    rw [outside_of_trace D μ (htr hz.1 hz.2) hz.1 hz.2 _ hc v, map_smul, D.epsilon_epsilon]
  have he : ρ 0 D.ε (c (σ 0 D.ε v)) = t • c v := by
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    have a := (C.conjugate_regular v φ).mono_left hF
    have b := (C.comparison.regular v φ).mono_left hF
    rw [C.value] at b
    refine tendsto_nhds_unique a ((tendsto_const_nhds (x := t) |>.mul b).congr' ?_)
    filter_upwards [eq] with z hz
    simp only [hz, map_smul, smul_eq_mul]
  simpa only [D.epsilon_epsilon, map_smul] using congrArg (ρ 0 D.ε) he

end ComponentFamily

open _root_.CategoryTheory Langlands.Endoscopy.Classification

namespace AubertModel.TerminalComparison
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TotallyDisconnectedSpace G] {K : Subgroup G} [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [μ.IsHaarMeasure] {D : IndexTwo K}
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
    {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}
    {M : AubertModel.{g,r,h} ρ A σ R} {hs : IsSmooth σ}
    {F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G}
    (C : M.TerminalComparison hs F) (S : C.Specialization D)

/-- The full equivalence has the original connected comparison as its
underlying linear equivalence. Its target is twisted by the prescribed
character, which can be trivial. -/
def equivOfGenericTrace (range : K ≤ M.restrict.range)
    (χ : G →* ℂˣ) (hχ : K ≤ χ.ker)
    (tr : ComponentFamily.GenericTrace D μ S.source S.target (χ D.ε : ℂ)) :
    (F.obj (SmoothRep.of σ hs)).representation.Equiv (twist χ ρ) := by
  apply C.signedEquiv D range χ (fun k => hχ k.property)
  intro x
  have eq := S.family.outside_of_generic_trace tr x
  rw [S.source_zero, S.target_zero] at eq
  exact eq

theorem equivOfGenericTrace_apply (range : K ≤ M.restrict.range)
    (χ : G →* ℂˣ) (hχ : K ≤ χ.ker)
    (tr : ComponentFamily.GenericTrace D μ S.source S.target (χ D.ε : ℂ)) (x) :
    C.equivOfGenericTrace S range χ hχ tr x = C.comparison x := rfl

end AubertModel.TerminalComparison

namespace DualImages
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {J : Type j} [Fintype J] {U : J → Type z} [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    {τ : ∀ b, Representation ℂ G (U b)} (S : Summands σ τ)
    {L : LocalGroup.{g}} (D : IndexTwo L.identity.toSubgroup) (M : L.AubertModels.{g,z})
    (e : L.X ≃ₜ* G) (F : SmoothRep.{0,g,r} ℂ L.X ⥤ SmoothRep.{0,g,r} ℂ L.X)
    [F.Additive] (hs : IsSmooth σ)
    {W : Type r} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ L.X W)
    (a c : J → L.Irr.{g,z}) (A : J → SmoothRep.{0,g,r} ℂ L.X)

set_option maxHeartbeats 1200000 in
/-- On the whole induction use generic twisted characters, and on the
summands use the outer character formula for the assignment. -/
def ofGenericTrace
    (src : ∀ b, Representation.Equiv ((τ b).comp e.toMonoidHom) (A b).representation)
    (label : ∀ b, M.dual (a b) = c b)
    (χ : L.X →* ℂˣ) (hχ : L.identity.toSubgroup ≤ χ.ker)
    (parts : ∀ b, ComponentAssignment.Summand D M (a b) χ (F.obj (A b)).representation)
    {B : ρ.IntertwiningMap ρ}
    {R : Representation.IntertwiningMap (σ.comp e.toMonoidHom) (σ.comp e.toMonoidHom)}
    {O : AubertModel.{g,r,h} ρ B (σ.comp e.toMonoidHom) R}
    (C : O.TerminalComparison (isSmooth_comp e.toMonoidHom e.continuous hs) F)
    (T : C.Specialization D) (range : L.identity.toSubgroup ≤ O.restrict.range)
    [LocallyCompactSpace L.identity.toSubgroup] {μ : Measure L.identity.toSubgroup}
    [μ.IsHaarMeasure]
    (tr : ComponentFamily.GenericTrace D μ T.source T.target (χ D.ε : ℂ)) :
    DualImages S ρ (fun b => (L.model (c b)).representation) :=
  ofCommonCharacter S M e F hs ρ a c A src label χ (ComponentAssignment.open_kernel D χ hχ)
    (fun b => Classical.choice ((parts b).assigned hχ))
    (C.equivOfGenericTrace T range χ hχ tr)

end DualImages
end Langlands.Endoscopy.CoTempered
