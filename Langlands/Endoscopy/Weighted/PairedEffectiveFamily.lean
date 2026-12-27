import Langlands.Endoscopy.Weighted.PairedEffectiveAction
import Langlands.Endoscopy.Weighted.PairedLocalMass

/-! # Local Lie families on a quotient of the monodromy group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ActionQuotient
open Nonstandard CentralProjection RootInduction MeasureTheory GroupScheme RationalLie
open scoped ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {D : BasedDatum} {σ : Γ →* D.datum.Aut} {K : Subgroup Γ} [K.Normal] (hk : K ≤ σ.ker)
  {S : Set D.I} {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The composite Galois action is unchanged on both pinnings. -/
def localLevi (C : LocalLevi π σ S) : LocalLevi (quotient π K) (action hk) S where
  G := C.G
  M := C.M
  redG := C.redG
  redM := C.redM
  B := C.B
  smooth := C.smooth
  special := C.special
  i := C.i
  parabolics := C.parabolics
  Q := C.Q
  P := C.P
  A := C.A
  L := C.L
  torus := C.torus
  commutes := C.commutes
  lattice := C.lattice
  closed := C.closed
  ambient := ⟨C.ambient.pinned, C.ambient.action⟩
  levi := ⟨C.levi.pinned, C.levi.action⟩
  weylG := C.weylG
  weylM := C.weylM

variable {C : LocalLevi π σ S} (U : LocalLieFamily C e)

include U in
private theorem height : Function.Bijective (LeviHeight.eval C.P C.L (action hk) e) := by
  let d := LinearEquiv.ofEq _ _ (flat hk e S)
  exact U.height.comp d.bijective

private theorem represents (b : RegularParameter π σ S)
    (X : ToralPoint D (SeparableClosure F)) (hx : toralOrbit S X = b.val) :
    RationalPinned.Represents (quotient π K) (action hk) C.P C.L U.r (U.y b) X := by
  obtain ⟨z, hz, hd, A, ha, hl, hc, he, hg⟩ := U.represents b X hx
  refine ⟨z, hz, hd, A, ha, hl, hc, ?_, hg⟩
  intro g
  obtain ⟨z', h₁, h₂⟩ := he g
  exact ⟨z', h₁, h₂⟩

/-- Use the original rational representatives, orbits and measures. -/
def family : LocalLieFamily (localLevi hk C) e where
  height := height hk U
  c := U.c
  invariant := U.invariant
  units := U.units
  r := U.r
  y := U.y
  represents b X hx := represents hk U b X hx
  orbit := U.orbit
  measures b :=
    { dt := (U.measures b).dt
      haar := (U.measures b).haar
      right := (U.measures b).right
      ν := (U.measures b).ν
      compatible := (U.measures b).compatible }

theorem integral (hi : U.Integral) : (family hk U).Integral :=
  ⟨⟨hi.pinning.torus, hi.pinning.ambient, hi.pinning.levi⟩, hi.units⟩

theorem normalized (hn : U.Normalized) : (family hk U).Normalized :=
  ⟨hn.ambient, hn.levi, integral hk U hn.integral, fun b => hn.standard b⟩

private theorem lift (y : rationalCharacters C.M →+ ℝ) :
    (LeviHeight.lift C.P C.L (action hk) e (height hk U) y).val =
      (LeviHeight.lift C.P C.L σ e U.height y).val := by
  let d := LinearEquiv.ofEq _ _ (flat hk e S)
  suffices d (LeviHeight.lift C.P C.L (action hk) e (height hk U) y) =
      LeviHeight.lift C.P C.L σ e U.height y from congrArg Subtype.val this
  apply U.height.injective
  ext χ
  exact (LeviHeight.lift_apply C.P C.L (action hk) e (height hk U) y χ).trans
    (LeviHeight.lift_apply C.P C.L σ e U.height y χ).symm

theorem weight (b : RegularParameter π σ S) (c : LeviClasses (U.y b)) (g : rationalPoints C.G) :
    arthurWeight ((family hk U).family.data b).μ
      (((family hk U).family.data b).Y c (Quotient.mk _ g)) =
    arthurWeight (U.family.data b).μ ((U.family.data b).Y c (Quotient.mk _ g)) := by
  rw [(family hk U).weight b c g, U.weight b c g]
  have hf : relativeFlat e (action hk) S Set.univ = relativeFlat e σ S Set.univ := by
    rw [relativeFlat, flat hk, flat hk, relativeFlat]
  rw [hf]
  exact congrArg (pairedProjectedWeight _) (funext fun a => lift hk U _)

/-- Equality of the ordinary orbital sums with arbitrary class coefficients. -/
theorem value (b : RegularParameter π σ S) (χ : LeviClasses (U.y b) → ℂ) :
    (family hk U).family.value b χ = U.family.value b χ := by
  unfold LieUnitFamily.value LieSumData.value lieClassSum
  refine Finset.sum_congr rfl fun c _ => congrArg (χ c * ·) ?_
  unfold weightedLieIntegral arthurIntegral
  refine congrArg (_ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  refine Quotient.inductionOn t fun g => ?_
  unfold arthurIntegrand
  rw [weight hk U b c g]
  rfl

variable {h : IsLevi D σ S} (L : StableLieFamily h π e)

/-- Descend each induced model along the same quotient. -/
def stableFamily : StableLieFamily (levi hk h) (quotient π K) e where
  A i := induced hk (L.A (row hk h i))
  Ci i := localLevi (induced_kernel hk (L.A (row hk h i))) (L.Ci (row hk h i))
  Ui i := family (induced_kernel hk (L.A (row hk h i))) (L.Ui (row hk h i))

theorem unramified (hl : L.Unramified) : (stableFamily hk L).Unramified := by
  intro i
  have ha := hl (row hk h i)
  exact ⟨integral (induced_kernel hk (L.A (row hk h i))) (L.Ui (row hk h i)) ha.1, ha.2⟩

theorem positiveRow (b : RegularParameter π σ S) (i : (trivial (levi hk h)).Row) :
    (stableFamily hk L).positiveRow b i = L.positiveRow b (row hk h i) := by
  let j := row hk h i
  exact value (induced_kernel hk (L.A j)) (L.Ui j) (L.parameter b j)
    (fun c => (((L.measures b j).dt c ((L.data b j).positiveSet c)).toNNReal : ℂ))

theorem positiveStable (b : RegularParameter π σ S) :
    (stableFamily hk L).positiveStable b = L.positiveStable b := by
  rw [StableLieFamily.positiveStable, funext (positiveRow hk L b)]
  exact stable hk h _

variable {A B : BasedDatum} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}
  {M : LeviPair ρ} {v : V ≃ₗ[ℝ] RealCocharacters A}
  (L₁ : StableLieFamily M.levi₁ π v) (L₂ : StableLieFamily M.levi₂ π (v.trans (realPush ψ)))

/-- It suffices to compare the positive normalizations on a common quotient
of order prime to the characteristic, for paired toral representatives. -/
theorem pairedLocalIdentity_of_effective (p : ℕ) [Fact p.Prime] [CharP F p]
    (compare : ∀ {Δ : Type v} [Group Δ] [Finite Δ] {τ : CommonAction ψ Δ}
      (P : LeviPair τ) {π' : UnramifiedQuotient F Δ}
      (U : StableLieFamily P.levi₁ π' v) (W : StableLieFamily P.levi₂ π' (v.trans (realPush ψ))),
      τ.GoodAt p → (¬ p ∣ Nat.card Δ) → InvariantFrame τ.first v →
      U.Unramified → W.Unramified →
      ∀ (b : IntegralRegularParameter π' τ.first P.first)
        (c : IntegralRegularParameter π' τ.second P.second)
        (X : ToralPoint A (SeparableClosure F)) (Y : ToralPoint B (SeparableClosure F)),
        toralOrbit P.first X = b.val.val → toralOrbit P.second Y = c.val.val →
        PairedPoint ψ X Y →
        U.positiveStable b.val = (τ.coefficient P : ℂ) * W.positiveStable c.val) :
    PairedLocalIdentity M L₁ L₂ p := by
  intro hp he h₁ h₂ b c H
  apply (H.positive_iff p hp.1).mp
  obtain ⟨X, Y, hx, hy, hxy, -⟩ := H
  obtain ⟨hp', hg, hc⟩ := effective_good ρ M hp
  rw [← positiveStable (first ρ) L₁, ← positiveStable (second ρ) L₂, hc]
  exact compare (pair ρ M) (stableFamily (first ρ) L₁) (stableFamily (second ρ) L₂)
    hp' hg (frame (first ρ) he) (unramified (first ρ) L₁ h₁) (unramified (second ρ) L₂ h₂)
    ⟨b.val, b.property⟩ ⟨c.val, c.property⟩ X Y hx hy hxy

end Langlands.Endoscopy.Weighted.ActionQuotient
