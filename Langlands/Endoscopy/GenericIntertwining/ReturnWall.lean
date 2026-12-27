import Langlands.Endoscopy.GenericIntertwining.WallWord

/-! # The inverse representative and the reverse chamber integral -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining
open Langlands.LocalFactor CommonClosure
open Aubert.General InversionProduct SignedPermutation ClassicalTable MeasureTheory Whittaker

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] {M : Subgroup G}

namespace LeviParabolic

/-- The identity representative between two parabolics with the same Levi. -/
abbrev directLift (R Q : LeviParabolic M) : Lift R.toParabolic Q.toParabolic where
  rep := 1
  carries g := by simp

theorem direct_transports (R Q : LeviParabolic M) :
    (R.directLift Q).Transports Q Q.toParabolic.toLevi where
  parabolic g := by change g ∈ Q.P ↔ 1 * g * 1⁻¹ ∈ Q.P; simp
  radical g := by change g ∈ Q.N ↔ 1 * g * 1⁻¹ ∈ Q.N; simp

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V}
    {R Q : LeviParabolic M}

theorem direct_realizes (J : SameLeviFamily M ρ)
    [MeasurableSpace (WeylQuotient R.N Q.N 1)] {ν : Measure (WeylQuotient R.N Q.N 1)}
    (h : R.Realizes Q ρ ν (J R Q)) :
    (R.directLift Q).Realizes ρ ν
      (((R.direct_transports Q).conjugator.left ρ).toIntertwiningMap.comp (J R Q)) := by
  intro f g
  change HasWeylIntegral ρ R.N Q.N 1 ν (R.toParabolic.eval ρ f) g
    (Q.toParabolic.eval ρ (J R Q f) (1⁻¹ * g))
  rw [inv_one, one_mul]
  exact h f g

end LeviParabolic

namespace PairAssembly.WeylWeights
variable {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {Q R : LeviParabolic D.M}

/-- The forward scale for the two chamber tests. -/
def wallScale (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M) : ℂˣ :=
  ((W.edgeFields Q R).map (RankOneFields.factor x.lam)).prod⁻¹

theorem wallScale_opposite (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M) :
    ((W.edgeFields Q R).map (RankOneFields.factor x.oppositeLambda)).prod = W.wallScale Q R := by
  have ho (i : InversionField F E) : x.oppositeLambda i = (x.lam i)⁻¹ :=
    eq_inv_of_mul_eq_one_right
      (extensionLambda.mul_opposite F x.e x.ε x.system E i.val i.property x.ψ x.μ (x.ν i))
  unfold wallScale
  generalize W.edgeFields Q R = a
  induction a with
  | nil => simp
  | cons r a ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, mul_inv]
    cases r <;> simp only [RankOneFields.factor, ho, inv_pow, mul_inv]

theorem scaledGamma_wallScale (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M)
    (z : ℂ) : W.scaledGamma Q R (W.edgeFields Q R) z =
      (W.wallScale Q R : ℂ) * W.wallGamma W.constants.conventions Q R z := by
  rw [wallScale, Units.val_inv_eq_inv_val]
  rfl

namespace WallChart
variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ D.M V}
    {u : Module.Dual ℂ (Q.toParabolic.sections ρ)}
    {v : Module.Dual ℂ (R.toParabolic.sections ρ)} (a : W.WallChart Q R ρ u v)
    (J : SameLeviFamily D.M ρ)

abbrev returnLift : Lift a.B Q.toParabolic :=
  a.carries.conjugator.residual (R.directLift Q)

theorem return_rep : a.returnLift.rep = a.e.rep⁻¹ := by
  change 1 * a.e.rep⁻¹ = _
  rw [one_mul]

/-- Start at the original Weyl target. The output is tested through
the canonical alignment of the twice transported inducing action. -/
def returning : a.returnLift.Segment a.χ V where
  π := a.e.act ρ
  J := a.carries.conjugator.untranslate (R.directLift Q) ρ
    (((R.direct_transports Q).conjugator.left ρ).toIntertwiningMap.comp (J R Q))
  source := a.Λ
  target := a.carries.conjugator.residualTarget (R.directLift Q) ρ
    (functionalsComap ((R.direct_transports Q).conjugator.left ρ).symm.toIntertwiningMap a.Ω)

theorem return_realizes [MeasurableSpace (WeylQuotient R.N Q.N 1)]
    [BorelSpace (WeylQuotient R.N Q.N 1)]
    [MeasurableSpace a.returnLift.domain] [BorelSpace a.returnLift.domain]
    {ν : Measure (WeylQuotient R.N Q.N 1)} {μ : Measure a.returnLift.domain}
    (h : R.Realizes Q ρ ν (J R Q))
    (hm : MeasurePreserving (a.carries.conjugator.quotient (R.directLift Q)) μ ν) :
    a.returnLift.Realizes (a.e.act ρ) μ (a.returning J).J :=
  a.carries.conjugator.realizes_untranslate (R.directLift Q) ρ hm
    (LeviParabolic.direct_realizes J h)

theorem return_source (g : R.toParabolic.sections ρ) :
    (a.returning J).source.val (a.carries.conjugator.left ρ g) = v g := by
  have h := DFunLike.congr_fun a.target g
  rw [Lift.Transports.left, one_smul] at h
  exact h

theorem return_target (g : R.toParabolic.sections ρ) :
    (a.returning J).target.val ((a.returning J).J (a.carries.conjugator.left ρ g)) =
      u (J R Q g) := by
  let L := (R.direct_transports Q).conjugator.left ρ
  let T := L.toIntertwiningMap.comp (J R Q)
  change a.Ω.val (L.symm (a.carries.conjugator.translate (R.directLift Q) ρ
    (a.carries.conjugator.untranslate (R.directLift Q) ρ T) g)) = _
  rw [a.carries.conjugator.translate_untranslate (R.directLift Q) ρ T]
  change a.Ω.val (L.symm (L (J R Q g))) = _
  rw [Representation.Equiv.symm_apply_apply, a.source]

theorem return_iff (C : ℂ) :
    (a.returning J).Coefficient C ↔ ∀ g, C * u (J R Q g) = v g := by
  constructor
  · intro h g
    have he := h (a.carries.conjugator.left ρ g)
    rwa [a.return_target, a.return_source] at he
  · intro h f
    let g := (a.carries.conjugator.left ρ).symm f
    have he : a.carries.conjugator.left ρ g = f :=
      (a.carries.conjugator.left ρ).apply_symm_apply f
    rw [← he, a.return_source, a.return_target, h g]

end WallChart
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
