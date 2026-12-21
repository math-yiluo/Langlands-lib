import Langlands.Endoscopy.GenericIntertwining.NormalizedInverseOnStatement

/-! # Proof of the inverse specialization of normalized Weyl operators from the instances used -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- `ℓ(1) ∘ R_{D|D}` does not change values (the identity specialization). -/
private theorem inverseOn_identity_aux {D : Parabolic G} (x : Lift D D)
    (π : Representation ℂ D.M V) (R : SameLeviFamily D.M π) (hx : x.rep = 1)
    (hR : ∀ f : D.sections π, R D.toLevi D.toLevi f = f)
    (f : D.sections π) (g : G) :
    D.eval (x.act π) (x.normalizedOperator π R 1 f) g = D.eval π f g := by
  have hP : x.pullback.P = D.P := by
    ext y; simp [Lift.pullback, hx]
  have hN : x.pullback.N = D.N := by
    ext y; simp [Lift.pullback, hx]
  have key : ∀ Q : LeviParabolic D.M, Q.P = D.P → Q.N = D.N →
      Q.toParabolic.eval π (R D.toLevi Q f) g = D.eval π f g := by
    rintro ⟨P, N, s, c⟩ hP' hN'
    simp only at hP' hN'
    subst hP' hN'
    rw [hR]
  show D.eval (x.act π) ((x.transports_pullback.left π 1) (R D.toLevi x.pullback f)) g = _
  refine (Lift.Transports.left_eval x.transports_pullback π 1
    (R D.toLevi x.pullback f) g).trans ?_
  rw [one_smul, hx, inv_one, one_mul]
  exact key _ hP hN

/-- The §A.6 product relation of normalized Weyl operators, from the instances used. -/
private theorem inverseOn_product_aux {D E F : Parabolic G} {a : Lift D E} {b : Lift E F}
    {w : Lift D F} (p : LiftProduct a b w) (π : Representation ℂ D.M V)
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily E.M (a.act π)) (κ₁ κ₂ κ : ℂ)
    (hmult : (R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback)
    (hc : (p.transports_pullback.left π 1).comp (R a.pullback w.pullback) =
      (R' E.toLevi b.pullback).comp (a.transports_pullback.left π 1))
    (hcoc : p.LeftCocycle p.transports_pullback b.transports_pullback w.transports_pullback
      π κ₁ κ₂ κ) :
    w.normalizedOperator π R κ =
      (F.map (p.cast π)).comp
        ((b.normalizedOperator (a.act π) R' κ₂).comp (a.normalizedOperator π R κ₁)) := by
  have s₁ : ∀ x, (p.transports_pullback.left π κ₁) x =
      κ₁ • (p.transports_pullback.left π 1) x := by
    intro x
    show κ₁ • (p.transports_pullback.conjugator.left π).toIntertwiningMap x =
      κ₁ • ((1 : ℂ) • (p.transports_pullback.conjugator.left π).toIntertwiningMap x)
    rw [one_smul]
  have s₂ : ∀ x, (a.transports_pullback.left π κ₁) x =
      κ₁ • (a.transports_pullback.left π 1) x := by
    intro x
    show κ₁ • (a.transports_pullback.conjugator.left π).toIntertwiningMap x =
      κ₁ • ((1 : ℂ) • (a.transports_pullback.conjugator.left π).toIntertwiningMap x)
    rw [one_smul]
  unfold Lift.normalizedOperator Lift.Transports.normalized
  rw [← hmult, hcoc]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have hc' : (p.transports_pullback.left π 1) (R a.pullback w.pullback (R D.toLevi a.pullback f)) =
      R' E.toLevi b.pullback ((a.transports_pullback.left π 1) (R D.toLevi a.pullback f)) :=
    congrArg (fun T : (a.pullback.toParabolic.ind π).IntertwiningMap
        (b.pullback.toParabolic.ind (a.act π)) => T (R D.toLevi a.pullback f)) hc
  show (F.map (p.cast π)) ((b.transports_pullback.left (a.act π) κ₂)
      ((p.transports_pullback.left π κ₁) (R a.pullback w.pullback (R D.toLevi a.pullback f)))) =
    (F.map (p.cast π)) ((b.transports_pullback.left (a.act π) κ₂)
      (R' E.toLevi b.pullback ((a.transports_pullback.left π κ₁) (R D.toLevi a.pullback f))))
  rw [s₁, hc', ← map_smul, ← s₂]

theorem normalizedInverseOn : NormalizedInverseOnStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D E a b w p π R R' κ₁ κ₂ hw hmult hU hc hcoc f g
  have hprod := inverseOn_product_aux p π R R' κ₁ κ₂ 1 hmult hc hcoc
  calc D.eval (b.act (a.act π))
        (b.normalizedOperator (a.act π) R' κ₂ (a.normalizedOperator π R κ₁ f)) g
      = D.eval (w.act π) ((D.map (p.cast π))
          (b.normalizedOperator (a.act π) R' κ₂ (a.normalizedOperator π R κ₁ f))) g := rfl
    _ = D.eval (w.act π) (w.normalizedOperator π R 1 f) g := by rw [hprod]; rfl
    _ = D.eval π f g := inverseOn_identity_aux w π R hw hU f g

end Langlands.Endoscopy.GenericIntertwining
