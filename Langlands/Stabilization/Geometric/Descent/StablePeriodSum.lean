import Langlands.Stabilization.Geometric.Descent.StableOrbitPeriod

/-! # Assembling the orbit periods over the outer stable fibre -/

noncomputable section

open Langlands.Global Langlands.GroupScheme MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open CentralPeriod StableBase

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}
    {G Q : GlobalKGroup F}

namespace CentralPeriod.Volume

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {P : CentralPeriod ζ S} {m : P.Volume}
    {I : Type*} {u : I → normOne Z S → ℂ} {b : I → ℂ} {t : ℂ}

/-- Finite support of a family of integrands implies finite support of its
coefficients whenever the common test value is nonzero. -/
theorem integrates_finsum_of_ne_zero (hi : ∀ i, m.Integrates (u i) (b i * t))
    (hu : (Function.support u).Finite) (ht : t ≠ 0) :
    (Function.support b).Finite ∧ m.Integrates (fun z => ∑ᶠ i, u i z) ((∑ᶠ i, b i) * t) := by
  have hzero : m.Integrates (fun _ => 0) 0 :=
    ⟨fun _ => 0, fun _ => rfl, integrable_zero _ _ _, integral_zero _ _⟩
  have hs : Function.support b ⊆ ↑hu.toFinset := by
    intro i hi'
    apply hu.mem_toFinset.mpr
    intro hz
    exact mul_ne_zero hi' ht ((hi i).unique hzero (fun z => congrFun hz z))
  refine ⟨hu.toFinset.finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_mul]
  have hf (z : normOne Z S) : (∑ᶠ i, u i z) = ∑ i ∈ hu.toFinset, u i z := by
    apply finsum_eq_sum_of_support_subset
    intro i hi'
    exact hu.mem_toFinset.mpr (fun hz => hi' (congrFun hz z))
  simp_rw [hf]
  unfold Integrates at hi
  choose f he him heq using hi
  refine ⟨fun x => ∑ i ∈ hu.toFinset, f i x, fun z => ?_,
    integrable_finsetSum _ (fun i _ => him i), ?_⟩
  · simp only [he]
  · rw [integral_finsetSum _ (fun i _ => him i)]
    simp only [heq]

end CentralPeriod.Volume

namespace StableSum

variable {q : GlobalCentralExtension G Q} {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} {Y : StableSum W C B}

/-- One set of matched unipotent labels per nonzero stable indicator. -/
structure PlainOrbits (Y : StableSum W C B) where
  orbit : ∀ d hd, (Y.term d hd).PlainOrbit

namespace PlainOrbits

variable (O : PlainOrbits Y) (R : QuotientChoices Q)

/-- After unfolding, before changing the unipotent coefficients. -/
def summand (d : B.Fibre) : ℂ :=
  if hd : (Y.rep d).indicator ≠ 0 then
    (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt *
      ((Nat.card (StableComponents (Q.component (q.index B.i)).reductive (Y.rep d).image) : ℂ)⁻¹ *
        ∑ a : ↥(O.orbit d hd).labels, (O.orbit d hd).coefficient a)
  else 0

/-- Support in the selected labels and change of coefficients on their images. -/
def Compares : Prop := ∀ d hd,
  (∀ a ∉ Set.range (O.orbit d hd).matchLabel, (Y.term d hd).coefficient a = 0) ∧
  ∀ a, (O.orbit d hd).coefficient a = (Y.term d hd).coefficient ((O.orbit d hd).matchLabel a)

theorem summand_eq (hc : O.Compares) : O.summand R = Y.quotientSummand R := by
  funext d
  unfold summand quotientSummand
  split_ifs with hd
  · rw [(Y.term d hd).inner_eq, (O.orbit d hd).sum_eq (hc d hd).1 (hc d hd).2]
  · rfl

variable {K : Levels (G.component B.i).G} {hK : HyperspecialOutside S K}
    {hu : χ.TrivialOnBoundedOutside S} {m : (B.period hK hu).Volume}
    (V : LiftVolume m) (g : T.space)

/-- Translated test data on the actual bounded lift classes. Only the
nonvanishing indicator branch needs test data and a bounded lift. -/
structure Test where
  x : ∀ d, (Y.rep d).indicator ≠ 0 → (G.component B.i).points
  lift : ∀ d hd, q.BoundedLift S B.i (Y.rep d).image (x d hd)
  family : ∀ d hd, StableIntegrand (B.period hK hu) B.quotient
    ((G.boundedOutside_iff B.i).mp (lift d hd).2)
  expansion : ∀ d hd, (O.orbit d hd).Expansion V (family d hd) g

namespace Test

variable {O V g} (L : O.Test V g)

/-- Contribution indexed by a single rational stable class in the quotient. -/
def row (d : B.Fibre) (z : normOne q.globalKernel S) : ℂ :=
  if hd : (Y.rep d).indicator ≠ 0 then
    (Y.rep d).indicator * R.ratio (Y.rep d).sectionAt *
      ((∑' c, (L.family d hd).value c z) * CentralPeriod.weight (ζ := χ) z)
  else 0

theorem integrates_row (hsc : G.toMultipleGroup.SimplyConnectedDerived) (d : B.Fibre) :
    m.Integrates (L.row R d) (O.summand R d * A.endoscopic e g) := by
  change m.Integrates (fun z => L.row R d z) _
  by_cases hd : (Y.rep d).indicator ≠ 0
  · simp only [row, summand, dite_eq_left hd, mul_assoc]
    have h := Term.PlainOrbit.integrates_plain (L.expansion d hd) hsc (L.lift d hd)
    simpa only [mul_assoc] using h.const_mul ((Y.rep d).indicator * R.ratio (Y.rep d).sectionAt)
  · simp only [row, summand, dite_eq_right hd, zero_mul]
    exact ⟨fun _ => 0, fun _ => rfl, integrable_zero _ _ _, integral_zero _ _⟩

/-- Sum of (2.11) after grouping by projected stable class, with the
unipotent coefficients still taken at trivial central datum. -/
theorem integrates_plain (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hf : (Function.support (L.row R)).Finite) (hg : A.endoscopic e g ≠ 0) :
    (Function.support (O.summand R)).Finite ∧
      m.Integrates (fun z => ∑ᶠ d, L.row R d z) ((∑ᶠ d, O.summand R d) * A.endoscopic e g) :=
  Volume.integrates_finsum_of_ne_zero (L.integrates_row R hsc) hf hg

/-- The form of the integral in (2.13) for the given ambient test label. -/
theorem integrates (hsc : G.toMultipleGroup.SimplyConnectedDerived)
    (hf : (Function.support (L.row R)).Finite) (hg : A.endoscopic e g ≠ 0) (hc : O.Compares) :
    (Function.support (Y.quotientSummand R)).Finite ∧
      m.Integrates (fun z => ∑ᶠ d, L.row R d z) ((∑ᶠ d, Y.quotientSummand R d) * A.endoscopic e g) := by
  rw [← O.summand_eq R hc]
  exact L.integrates_plain R hsc hf hg

end Test
end PlainOrbits
end StableSum
end Langlands.Stabilization.Geometric.Descent
