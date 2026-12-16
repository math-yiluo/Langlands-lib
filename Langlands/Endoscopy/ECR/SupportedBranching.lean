import Langlands.Endoscopy.ECR.DeterminantTests

/-! # Passing from component tests to formal identities of packets -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical
universe u v w g r
variable {C : Catalog.{u,v,w}}

theorem Parameter.det_sArthur (Q : Parameter C) : Q.family.det Q.sArthur = 0 := by
  rw [Parameter.sArthur, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have h := ZMod.natCast_eq_zero_iff_even.mpr (Finset.mem_filter.mp hj).2
  simp [GoodFamily.det, dimParity, e, Parameter.family, Catalog.dim, h]

namespace Spectrum
variable (S : Spectrum.{u,v,w,g,r} C) {P Q : Parameter C} (L : S.PacketAt P) (M : S.PacketAt Q)
    (U : A P.I → A Q.I) (D : S.Irr P.group → S.Irr Q.group →₀ ℂ)

theorem support_shift (Q : Parameter C) (y : A Q.I) (f : S.Test Q.group) :
    S.Support Q (y + Q.sArthur) f ↔ S.Support Q y f := by
  simp only [Support, GoodFamily.plus, LinearMap.mem_ker, map_add, Q.det_sArthur, add_zero]

/-- Undo the normalization and the Arthur shift of the target distribution. -/
theorem distribution_shift (y : A Q.I) (f : S.Test Q.group) :
    (↑(C.kind Q.group).index : ℂ) * S.distribution Q M (y + Q.sArthur) f =
      ∑ j, M.pairing j (Q.family.centralRelations.mkQ y) * S.theta Q.group (M.label j) f := by
  have hn : (↑(C.kind Q.group).index : ℂ) ≠ 0 := by
    cases C.kind Q.group <;> norm_num [Kind.index]
  rw [distribution, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, add_assoc,
      show Q.sArthur + Q.sArthur = 0 by funext j; exact CharTwo.add_self_eq_zero (Q.sArthur j), add_zero]

/-- A comparison of unnormalized packet sums only on the tests allowed for
the target by the support clause in ECR2. -/
def SupportedIdentity : Prop :=
  ∀ x f, S.Support Q (U x) f → S.weightedValue L D (P.family.centralRelations.mkQ x) f =
    ∑ j, M.pairing j (Q.family.centralRelations.mkQ (U x)) * S.theta Q.group (M.label j) f

/-- The extra assumptions used only for a full even orthogonal target. -/
structure TwistComparison where
  tests : S.ComponentTests Q.group
  source : S.DetTwist P.group
  target : S.DetTwist Q.group
  left : source.PacketAction L
  right : target.PacketAction M
  commutes : source.Commutes target D

variable {S L M U D}

theorem SupportedIdentity.all_tests (h : S.SupportedIdentity L M U D)
    (ht : C.kind Q.group = .evenO → S.TwistComparison L M D)
    (hd : ∀ x, Q.family.det (U x) = P.family.det x)
    (x : A P.I) (f : S.Test Q.group) :
    S.weightedValue L D (P.family.centralRelations.mkQ x) f =
      ∑ j, M.pairing j (Q.family.centralRelations.mkQ (U x)) * S.theta Q.group (M.label j) f := by
  by_cases he : C.kind Q.group = .evenO
  · let T := ht he
    obtain ⟨f₁, f₂, h₁, h₂, ha⟩ := T.tests.split (Q.family.det (U x)) f
    have hr := T.right.vanish T.target.commutes_single (U x) h₂
    rw [hd] at h₂
    have hl := T.left.vanish T.commutes x h₂
    rw [← S.weightedValue_single M, S.weightedValue_add_test L _ _ ha,
      S.weightedValue_add_test M _ _ ha, hl, hr, S.weightedValue_single]
    exact congrArg (· + 0) (h x f₁ (S.support_of_component h₁))
  · exact h x f (fun e => (he e).elim)

/-- The source and target occurrence coordinates need only induce the given
map of quotients. The source pairing can have repeated characters. -/
theorem SupportedIdentity.branching (h : S.SupportedIdentity L M U D)
    (ht : C.kind Q.group = .evenO → S.TwistComparison L M D)
    (hd : ∀ x, Q.family.det (U x) = P.family.det x)
    (indep : LinearIndependent ℂ (S.theta Q.group))
    (q : P.family.Full →+ Q.family.Full)
    (hq : ∀ x, q (P.family.centralRelations.mkQ x) = Q.family.centralRelations.mkQ (U x)) :
    L.Branching M q D := by
  apply (S.branching_iff L M q D indep).mpr
  intro b f
  obtain ⟨x, rfl⟩ := P.family.centralRelations.mkQ_surjective b
  rw [hq]
  exact h.all_tests ht hd x f

end Spectrum
end Langlands.Endoscopy.ECR
