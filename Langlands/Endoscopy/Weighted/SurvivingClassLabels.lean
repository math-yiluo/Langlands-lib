import Langlands.Endoscopy.Weighted.SurvivingClasses

/-! # Rational labels of the surviving part of a geometric descent family -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t e l a b c d s

/-- Compare conjugation on the geometric members and on their realizations
in the ambient rational twisted space. Index the surviving twists by `Fin n`
and retain the individual fibres of `index`, including empty ones. -/
def SurvivingClassLabelsStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (P : InducedRegular.{u,v,w,t,e,l} F) (r : P.L.rows.regular)
    {R : Type a} [Group R] {G : Type b} [Group G] {X : Type c}
    (B : TwistedSpace G X) (j : R →* G) (f : R →* P.R.G)
    {Y : Type d} {Ξ : Type s} (index : Ξ → Y) (ϕ : Ξ → X) (ψ : Ξ → P.R.X)
    (I N : Y → Subgroup R) (survives : Y → Prop),
    Function.Injective j → Function.Injective f → f.range = P.M →
    DescentFamily B j.range index ϕ (fun y => (I y).map j) (fun y => (N y).map j) →
    (∀ p q g, B.conj (j g) (ϕ p) = ϕ q ↔ P.R.space.conj (f g) (ψ p) = ψ q) →
    (∀ p, ψ p ∈ P.locus r) →
    (∀ δ ∈ P.locus r, ∃ p, P.R.space.IsConjugate P.M δ (ψ p)) →
    (∀ p h, P.R.space.conj h (ψ p) ∈ P.R.coset → survives (index p)) →
    (∀ p, survives (index p) → ∀ k g, g ∈ P.M →
      P.R.space.conj g ((P.sums r).δ k) = ψ p →
      ((P.sums r).connected k).map (MulAut.conj g⁻¹).toMonoidHom =
        P.R.space.centralizer (ψ p) ⊓ (N (index p)).map f) →
    Nonempty {y // survives y} → Finite {y // survives y} →
    let n := Nat.card {y // survives y}
    (∀ y, survives y → (N y).relIndex (I y) = n) →
    Nonempty (Fin n ≃ {y // survives y}) ∧
    ∀ z : Fin n ≃ {y // survives y},
      let ι := fun y => {p // index p = (z y).val}
      ∃ D : SurvivingClasses P r ι,
        (∀ y, D.I y = (I (z y).val).map f ∧ D.N y = (N (z y).val).map f) ∧
        (∀ q, D.ϕ q = ψ q.2.val) ∧ (∀ y, Finite (ι y)) ∧
        ∀ k, k ∈ Set.range D.label →
          let m := ((P.sums r).connected k).relIndex
            (P.R.space.centralizer ((P.sums r).δ k))
          Nat.card {q // D.label q = k} * m = n ∧ Nat.card {q // D.label q = k} = n / m


end Langlands.Endoscopy.Weighted.Unramified
