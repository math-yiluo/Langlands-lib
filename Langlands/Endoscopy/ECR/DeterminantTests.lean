import Langlands.Endoscopy.ECR.FormalCharacters

/-! # Restricting tests and twisting occurrences by the determinant -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Spectrum
open Packet
open scoped Classical
universe u v w g r
variable {C : Catalog.{u,v,w}} (S : Spectrum.{u,v,w,g,r} C) {G : C.G}

/-- The component index in additive notation. -/
def component (G : C.G) (x : S.Point G) : ZMod 2 := if S.inIdentity G x then 0 else 1

def OnComponent (d : ZMod 2) (f : S.Test G) : Prop :=
  ∀ x, S.component G x ≠ d → f.val x = 0

theorem support_of_component {P : Parameter C} {s : A P.I} {f : S.Test P.group}
    (h : S.OnComponent (P.family.det s) f) : S.Support P s f := by
  intro _
  constructor
  · intro hs x hx
    exact h x (by simp [component, hx, show P.family.det s = 0 from hs])
  · intro hs x hx
    exact h x (by simpa [component, hx] using Ne.symm (show P.family.det s ≠ 0 from hs))

/-- Test functions admit component restrictions, and character evaluations
are additive whenever a test is a pointwise sum of two tests. -/
structure ComponentTests (G : C.G) : Prop where
  restrict : ∀ (f : S.Test G) (d : ZMod 2),
    S.test G (fun x => if S.component G x = d then f.val x else 0)
  add : ∀ (f f₁ f₂ : S.Test G), (∀ x, f.val x = f₁.val x + f₂.val x) →
    ∀ π, S.theta G π f = S.theta G π f₁ + S.theta G π f₂

variable {S}

theorem ComponentTests.split (H : S.ComponentTests G) (d : ZMod 2) (f : S.Test G) :
    ∃ f₁ f₂ : S.Test G, S.OnComponent d f₁ ∧ S.OnComponent (d+1) f₂ ∧
      ∀ π, S.theta G π f = S.theta G π f₁ + S.theta G π f₂ := by
  refine ⟨⟨_, H.restrict f d⟩, ⟨_, H.restrict f (d+1)⟩,
    fun _ h => ite_eq_right h, fun _ h => ite_eq_right h, H.add _ _ _ ?_⟩
  intro x
  have dich : ∀ a b : ZMod 2, a = b ∨ a = b+1 := by decide
  rcases dich (S.component G x) d with h | h <;> simp [h]

/-- The determinant twist on irreducibles and its trace on each component. -/
structure DetTwist (S : Spectrum.{u,v,w,g,r} C) (G : C.G) where
  twist : Equiv.Perm (S.Irr G)
  involutive : Function.Involutive twist
  trace : ∀ π d (f : S.Test G), S.OnComponent d f →
    S.theta G (twist π) f = parityCharacter d * S.theta G π f

namespace DetTwist
variable (t : S.DetTwist G)

theorem realize_twist (v : S.Irr G →₀ ℂ) {d : ZMod 2} {f : S.Test G} (hf : S.OnComponent d f) :
    S.realize G (v.mapDomain t.twist) f = parityCharacter d * S.realize G v f := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, Pi.add_apply, ha, hb, mul_add]
  | single i c => rw [Finsupp.mapDomain_single, realize_single, realize_single, t.trace i d f hf,
      mul_left_comm]

/-- A lift of the label twist to the packet, with the determinant rule for
pairings on occurrence coordinates. -/
structure PacketAction {P : Parameter C} (t : S.DetTwist P.group) (L : S.PacketAt P) where
  perm : Equiv.Perm L.Occ
  label : ∀ i, L.label (perm i) = t.twist (L.label i)
  weight : ∀ i x, L.pairing (perm i) (P.family.centralRelations.mkQ x) =
    parityCharacter (P.family.det x) * L.pairing i (P.family.centralRelations.mkQ x)

/-- Commutation of a formal operation with determinant twisting. -/
def Commutes {H : C.G} (s : S.DetTwist H) (D : S.Irr G → S.Irr H →₀ ℂ) : Prop :=
  ∀ π, D (t.twist π) = (D π).mapDomain s.twist

theorem commutes_single : t.Commutes t (fun π => Finsupp.single π 1) :=
  fun _ => Finsupp.mapDomain_single.symm

variable {P : Parameter C} {t₁ : S.DetTwist P.group} {L : S.PacketAt P}

theorem PacketAction.vanish (a : t₁.PacketAction L) {t₂ : S.DetTwist G}
    {D : S.Irr P.group → S.Irr G →₀ ℂ} (hD : t₁.Commutes t₂ D)
    (x : A P.I) {f : S.Test G} (hf : S.OnComponent (P.family.det x + 1) f) :
    S.weightedValue L D (P.family.centralRelations.mkQ x) f = 0 := by
  let b := P.family.centralRelations.mkQ x
  let W (i : L.Occ) := L.pairing i b * S.realize G (D (L.label i)) f
  have sign : parityCharacter (P.family.det x) * parityCharacter (P.family.det x + 1) = -1 := by
    rw [← AddChar.map_add_eq_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    simp [parityCharacter]
  have eq (i : L.Occ) : W (a.perm i) = -W i := by
    unfold W b
    rw [a.weight, a.label, hD, t₂.realize_twist _ hf, mul_mul_mul_comm, sign, neg_one_mul]
  have h : (∑ i, W i) = -∑ i, W i := by
    calc
      _ = ∑ i, W (a.perm i) := (Equiv.sum_comp a.perm W).symm
      _ = _ := by simp only [eq, Finset.sum_neg_distrib]
  change (∑ i, W i) = 0
  exact (mul_eq_zero.mp (show (2 : ℂ) * (∑ i, W i) = 0 by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (by norm_num)

end DetTwist
end Langlands.Endoscopy.ECR.Spectrum
