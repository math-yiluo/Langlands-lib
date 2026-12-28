import Langlands.Stabilization.Descent.DescentFixed

/-! # The fibre of rational conjugacy in the set of descent representatives -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Field StableParameters Endoscopy.TwistedConjugacy

namespace DescentConjugacy

variable {F : Type} [Field F] {A : Coordinates F} (H : Chambers A) (p : Pair A)
  {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
  [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
  [MulDistribMulAction (absoluteGaloisGroup F) G]

/-- Changing the base point to `y`. The rational action is written in
absolute Galois coordinates, allowing an equivalent original presentation. -/
structure Chart (D : DescentInclusion Γ I G) (y : D.Y) where
  ρ : absoluteGaloisGroup F →* Γ
  onto : Function.Surjective ρ
  action : ∀ (σ : absoluteGaloisGroup F) (g : G), σ • g = ρ σ • g
  J : Type
  [group : Group J]
  [act : MulDistribMulAction (absoluteGaloisGroup F) J]
  E : DescentInclusion (absoluteGaloisGroup F) J G
  change : ∀ g, g ∈ E.j.range ↔ y.val * g * y.val⁻¹ ∈ D.j.range
  C : DescentComponents E
  L : DescentFixed.Diagram H p C

namespace Chart

attribute [instance] group act

variable {H p} {D : DescentInclusion Γ I G} {y : D.Y} (T : Chart H p D y)

/-- In coordinates based at `y`, the point corresponding to `z` is
obtained by the inverse action of `y⁻¹ z`. -/
def Conjugate (z : D.Y) : Prop :=
  let _ := T.L.action
  ∃ g ∈ fixedGroup Γ G, (y.val⁻¹ * z.val)⁻¹ • T.L.point = g • T.L.point

end Chart
end DescentConjugacy

/-- The identification of the fibre in VII.8.4(4) with (5), including the
transport of the descent condition and the resulting cardinality. -/
def DescentConjugacyStatement : Prop :=
  DescentComponentsStatement → DescentFixedStatement →
  ∀ {F : Type} [Field F] {A : Coordinates F} (H : Chambers A) (p : Pair A),
    H.Normalized p →
    ∀ {Γ I G : Type} [Group Γ] [TopologicalSpace Γ] [Group I] [Group G]
      [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
      [MulDistribMulAction (absoluteGaloisGroup F) G] (D : DescentInclusion Γ I G)
      (y : D.Y) (T : DescentConjugacy.Chart H p D y),
      (∀ g : G, y.val * g ∈ D.Y ↔ g ∈ T.E.Y) ∧
      (∀ x z : D.Y, D.doubleClass x = D.doubleClass z ↔
        DoubleCoset.mk T.E.j.range (fixedGroup (absoluteGaloisGroup F) G) (y.val⁻¹ * x.val) =
        DoubleCoset.mk T.E.j.range (fixedGroup (absoluteGaloisGroup F) G) (y.val⁻¹ * z.val)) ∧
      ∀ (R : Finset D.Y) (S : Type) (cl : R → S) (c : S),
        Set.InjOn D.doubleClass (↑R) →
        (∀ z, T.Conjugate z → D.doubleClass z ∈ D.doubleClass '' (↑R : Set D.Y)) →
        (∀ z : R, cl z = c ↔ T.Conjugate z.val) →
        (∃ e : {z // cl z = c} ≃ T.C.fibre, ∀ z,
          (e z).val = DoubleCoset.mk T.E.j.range (fixedGroup (absoluteGaloisGroup F) G)
            (y.val⁻¹ * z.val.val.val)) ∧
        Nat.card {z // cl z = c} * T.C.rationalIndex = Nat.card (H.fix p)

end Langlands.Stabilization.Descent
