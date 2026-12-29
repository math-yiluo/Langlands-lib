import Langlands.Endoscopy.GenericIntertwining.DualWallWord
import Langlands.Endoscopy.GenericIntertwining.SingleFlatTest
import Langlands.Endoscopy.GenericIntertwining.AlignedEquations

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
open Whittaker

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G}

namespace LeviParabolic

variable {M : Subgroup G} {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}

/-- A chamber functional and a single vector at zero to which it assigns one.
The functional need only be equivariant on parameters accumulating at zero. -/
structure UnitEvaluation (P : LeviParabolic M) (K : Subgroup G)
    (π : ℂ → Representation ℂ M V) (u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z)))
    (U : Subgroup G) (χ : U →* ℂˣ) where
  dimension : Module.finrank ℂ (functionals U χ (P.toParabolic.ind (π 0))) = 1
  vector : P.toParabolic.sections (π 0)
  unit : u 0 vector = 1
  analytic : P.AnalyticTestAt K π u 0

variable {U : Subgroup G} {χ : U →* ℂˣ} {X : P.FlatPicture K π}

theorem UnitEvaluation.specialize (a : P.UnitEvaluation K π u U χ) (hr : X.RegularAction)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), u z ∈ functionals U χ (P.toParabolic.ind (π z))) :
    u 0 ∈ functionals U χ (P.toParabolic.ind (π 0)) := by
  let L := fun z => (u z).comp (X.fiber z).toLinearMap
  have ha (f) : AnalyticAt ℂ (fun z => L z f) 0 := a.analytic _ (X.flat f)
  have hm : L 0 ∈ functionals U χ (P.toParabolic.ind (π 0)) :=
    (X.subgroup hr U).specializes ha (he.mono fun _ h => X.pull_equivariant h)
  have hl : L 0 = u 0 := LinearMap.ext fun f => congrArg (u 0) (X.fiber_at_zero f)
  exact hl ▸ hm

theorem UnitEvaluation.relation (a : P.UnitEvaluation K π u U χ) (hr : X.RegularAction)
    {J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    (hm : P.MeromorphicEntry Q K π J) {S : Set ℂ} (h0 : (0 : ℂ) ∈ S)
    (hs : IsPreconnected S) (hu : ∀ z ∈ S, P.AnalyticTestAt K π u z)
    (hv : ∀ z ∈ S, Q.AnalyticTestAt K π v z) {c : ℂ → ℂ} (hc : MeromorphicOn c S)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), u z ∈ functionals U χ (P.toParabolic.ind (π z)) ∧
      v z ∈ functionals U χ (Q.toParabolic.ind (π z)))
    (ht : ∃ s ∈ S, ∃ᶠ z in 𝓝[≠] s, c z * v z (J z (X.fiber z a.vector)) =
      u z (X.fiber z a.vector)) : P.CoefficientRelation Q K π J u v c S := by
  let b : P.SingleFlatTest Q K π J u v c S :=
    ⟨h0, hs, hu, hv, hc, U, χ, a.specialize hr (he.mono fun _ h => h.1), a.dimension,
      he, fun z => X.fiber z a.vector, X.flat a.vector,
      by rw [X.fiber_at_zero, a.unit]; exact one_ne_zero, ht⟩
  exact b.relation hm hr

end LeviParabolic

namespace PairAssembly.WeylWeights
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {D P : Parabolic G} {w : Lift D P}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    {η : Type*} {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M} {s t : ℂ}
    {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}
    {u : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    {v : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}
    {X : Q.FlatPicture K π} {Y : R.FlatPicture K π}
    {U : Subgroup G} {χ : U →* ℂˣ} {b : W.WallWord Q R s}

/-- Scalar evaluation on the shifted forward lift and the inverse return lift.
Each direction is tested on the extension of its one vector at zero. -/
structure WallEvaluations (J : ∀ z, SameLeviFamily D.M (π z)) (r : b.DualWord t)
    (X : Q.FlatPicture K π) (Y : R.FlatPicture K π)
    (a : Q.UnitEvaluation K π u U χ) (a' : R.UnitEvaluation K π v U χ) : Prop where
  forward : ∃ᶠ z in 𝓝[≠] s, ∃ e : W.WallChart Q R (π z) (u z) (v z),
    let f := e.c.conjugator.left (π z) (X.fiber z a.vector)
    (b.steps.map fun i => i.coefficient x.oppositeLambda (b.slope * z)).prod *
      (e.shifted (J z)).target.val ((e.shifted (J z)).J f) = (e.shifted (J z)).source.val f
  backward : ∃ᶠ z in 𝓝[≠] t, ∃ e : W.WallChart Q R (π z) (u z) (v z),
    let g := e.carries.conjugator.left (π z) (Y.fiber z a'.vector)
    (r.steps.map fun i => i.coefficient x.oppositeLambda (-b.slope * z)).prod *
      (e.returning (J z)).target.val ((e.returning (J z)).J g) = (e.returning (J z)).source.val g

namespace WallEvaluations
variable {r : b.DualWord t} {a : Q.UnitEvaluation K π u U χ} {a' : R.UnitEvaluation K π v U χ}
    (e : WallEvaluations J r X Y a a')

include e in
theorem forward_scalar : ∃ᶠ z in 𝓝[≠] s,
    ((W.wallScale Q R : ℂ) * W.wallGamma W.constants.conventions Q R z) *
      v z (J z Q R (X.fiber z a.vector)) = u z (X.fiber z a.vector) := by
  refine (e.forward.and_eventually b.product).mono ?_
  rintro z ⟨⟨c, hc⟩, hz⟩
  dsimp only at hc
  rw [c.shifted_source, c.shifted_target, hz, W.conjugateGamma_eq, mul_assoc,
    W.scaledGamma_wallScale] at hc
  exact mul_left_cancel₀ (W.wallPinning Q R).ne_zero hc

include e in
theorem backward_scalar (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β)))) :
    ∃ᶠ z in 𝓝[≠] t,
    ((↑(W.wallScale Q R)⁻¹ : ℂ) * W.wallGamma W.constants.conventions.opposite R Q z) *
      u z (J z R Q (Y.fiber z a'.vector)) = v z (Y.fiber z a'.vector) := by
  refine (e.backward.and_eventually (r.product h hd)).mono ?_
  rintro z ⟨⟨c, hc⟩, hz⟩
  dsimp only at hc
  rwa [c.return_source, c.return_target, hz] at hc

include e in
def tests (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))
    (hx : X.RegularAction) (hy : Y.RegularAction)
    (hm : Q.MeromorphicEntry R K π (fun z => J z Q R))
    (hn : R.MeromorphicEntry Q K π (fun z => J z R Q))
    {S T : Set ℂ} (hs : s ∈ S) (ht : t ∈ T) (hS : S ∈ 𝓝 (0 : ℂ)) (hT : T ∈ 𝓝 (0 : ℂ))
    (cs : IsPreconnected S) (ct : IsPreconnected T)
    (hu : ∀ z ∈ S ∪ T, Q.AnalyticTestAt K π u z) (hv : ∀ z ∈ S ∪ T, R.AnalyticTestAt K π v z)
    (he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), u z ∈ functionals U χ (Q.toParabolic.ind (π z)) ∧
      v z ∈ functionals U χ (R.toParabolic.ind (π z)))
    (hg : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (π z)) ∧
      (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible) :
    W.GammaTests K π J Q R where
  u := u
  v := v
  scale := W.wallScale Q R
  S := S
  T := T
  left := hS
  right := hT
  connected := cs
  reverseConnected := ct
  source := hu
  target := hv
  forward := (a.relation hx hm (mem_of_mem_nhds hS) cs (fun z hz => hu z (.inl hz))
    (fun z hz => hv z (.inl hz)) (fun z _ => analyticAt_const.meromorphicAt.mul
      (W.wallGamma_meromorphic _ _ _ z)) he ⟨s, hs, e.forward_scalar⟩).test
  backward := (a'.relation hy hn (mem_of_mem_nhds hT) ct (fun z hz => hv z (.inr hz))
    (fun z hz => hu z (.inr hz)) (fun z _ => analyticAt_const.meromorphicAt.mul
      (W.wallGamma_meromorphic _ _ _ z)) (he.mono fun _ i => i.symm)
        ⟨t, ht, e.backward_scalar h hd⟩).test
  nonzero := ⟨a.vector, a.unit.trans_ne one_ne_zero⟩
  generic := hg

end WallEvaluations
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
