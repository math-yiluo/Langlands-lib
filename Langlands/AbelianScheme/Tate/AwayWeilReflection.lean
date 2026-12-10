import Langlands.AbelianScheme.PrimeToPDual
import Langlands.AbelianScheme.Tate.AwayLatticeReflection
import Langlands.AbelianScheme.Tate.WeilAlongHom0
import Langlands.AbelianScheme.Tate.WeilPrimeIntegralPerfectness

/-! # Integrality from the prime-to-prime Weil pairing -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.TateTwist.Divisibility

/-- The prime-to-`p` integral twist embeds in its rationalization. -/
theorem away_toRational_injective (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] :
    Function.Injective (toRational R (fun n => n.Coprime p)) := by
  intro x y he
  let e := integralPrimeAwayEquiv R p
  let x' := e.symm (0, x)
  let y' := e.symm (0, y)
  have hr : x' = y' := by
    apply full_toRational_injective R
    apply (rationalPrimeAwayEquiv R p).injective
    simp only [rationalPrimeAwayEquiv_toRational]
    change (TateTwist.toRational R p (e x').1, toRational R _ (e x').2) =
      (TateTwist.toRational R p (e y').1, toRational R _ (e y').2)
    rw [show e x' = (0, x) from e.apply_symm_apply _, show e y' = (0, y) from e.apply_symm_apply _]
    exact Prod.ext rfl he
  simpa only [x', y', AddEquiv.apply_symm_apply, Prod.mk.injEq, true_and] using congrArg e hr

#print axioms away_toRational_injective

end Langlands.TateTwist.Divisibility

namespace Langlands.AbelianScheme

open GroupScheme.Tate (Index)
open PolarizedFiniteLevel

variable {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]
    {p : ℕ} [Fact p.Prime] {A : AbelianScheme S}
    (P : Prerequisites.{u}) (W : DualWitness A)
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    (htor : TorsionFiniteEtaleStatement.{u})
    (hu : ∀ n : Index (fun n => n.Coprime p), IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

local notation "Away" => (fun n : ℕ => Nat.Coprime n p)
local notation "T" => Over.mk s
local notation "DA" => W.dual P
local notation "I" => integralWeilBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
  W.evaluation compatibility T Away
local notation "Q" => rationalWeilBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
  W.evaluation compatibility T Away

/-- The rational away Weil pairing of a localized map takes integral values
on the integral away Tate group at the given point. -/
def DualWitness.HasIntegralAwayWeilPairing (lam : HomP p A DA) : Prop :=
  ∀ x y : Tate.AwayAt A s p, ∃ z : TateTwist.Divisibility.Away Γ((T).left, ⊤) p,
    Q (GroupScheme.Tate.toRational A.toGrp T Away x)
        (Tate.rationalHomMap T Away (homPToHom0 p A DA lam)
          (GroupScheme.Tate.toRational A.toGrp T Away y)) =
      TateTwist.Divisibility.toRational Γ((T).left, ⊤) Away z

include htor hu in
/-- A localized homomorphism to the dual is actual if its away Weil pairing has integral
values on the integral Tate group at one algebraically closed point. -/
theorem DualWitness.exists_actual_of_awayWeil_integral (lam : HomP p A DA)
    (h : DualWitness.HasIntegralAwayWeilPairing P W compatibility s lam) :
    ∃ mu : A ⟶ DA, homToHomP p mu = lam := by
  obtain ⟨n, f, hf⟩ := Tate.exists_primeToP_multiple lam
  have hf0 : homToHom0 f = n.val • homPToHom0 p A DA lam := by
    simpa only [homPToHom0_homToHomP, map_nsmul] using congrArg (homPToHom0 p A DA) hf
  apply Tate.exists_homToHomP_eq_of_away_image htor hu s lam
  intro y
  let v : Tate.AwayAt DA s p := Tate.map T Away f y
  have hv : GroupScheme.Tate.toRational (DA).toGrp T Away v =
      n.val • Tate.rationalHomMap T Away (homPToHom0 p A DA lam)
        (GroupScheme.Tate.toRational A.toGrp T Away y) := by
    calc
      _ = Tate.rationalHomMap T Away (homToHom0 f)
          (GroupScheme.Tate.toRational A.toGrp T Away y) := by
        rw [show homToHom0 f = Rationalization.ofHom f from rfl, Tate.rationalHomMap_ofHom]
        rfl
      _ = _ := by rw [hf0, map_nsmul]; rfl
  have hdiv (x : Tate.AwayAt A s p) :
      ∃ z : TateTwist.Divisibility.Away Γ((T).left, ⊤) p, I x v = n.val • z := by
    obtain ⟨z, hz⟩ := h x y
    refine ⟨z, TateTwist.Divisibility.away_toRational_injective _ p ?_⟩
    calc
      _ = Q (GroupScheme.Tate.toRational A.toGrp T Away x)
          (GroupScheme.Tate.toRational (DA).toGrp T Away v) :=
        (rationalWeilBilinearMap_toRational P.preservation P.composition P.unitCoherence
          P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
          W.evaluation compatibility T Away x v).symm
      _ = _ := by
        rw [hv, map_nsmul, hz, map_nsmul]
  have hnK : (n.val : Ω) ≠ 0 := by
    exact IsUnit.ne_zero (by simpa using
      ((hu n).map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom)
  have hn : GroupScheme.Tate.evaluation (DA).toGrp T Away n v = 0 := by
    refine (geometricFiniteWeilNondegeneracy P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      compatibility S A W.hasDual W.geometry W.inverseBundle W.evaluation
      Ω s n.val hnK).2 _ ?_
    intro x'
    obtain ⟨x, rfl⟩ := Tate.away_evaluation_surjective_at A s n x'
    obtain ⟨z, hz⟩ := hdiv x
    have he := evaluation_integralWeilValue P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
      W.evaluation compatibility T Away n x v
    exact he.symm.trans (by
      change TateTwist.Divisibility.evaluation Γ((T).left, ⊤) Away n (I x v) = 0
      rw [hz, map_nsmul]
      exact TateTwist.level_nsmul_eq_zero _ n.val _)
  obtain ⟨w, hw⟩ := GroupScheme.Tate.integral_exists_nsmul_of_evaluation_eq_zero (P := Away)
    (fun {_ _} ha hb => ha.mul_left hb) (DA).toGrp T n v hn
  refine ⟨w, ?_⟩
  have he := hv.symm.trans (congrArg (GroupScheme.Tate.toRational (DA).toGrp T Away) hw.symm)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at he
  have hunit : IsUnit (n.val : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.property.1.ne')
  exact hunit.smul_left_cancel.mp he

#print axioms DualWitness.exists_actual_of_awayWeil_integral

end Langlands.AbelianScheme
