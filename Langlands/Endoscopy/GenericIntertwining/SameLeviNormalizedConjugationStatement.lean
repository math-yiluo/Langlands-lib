import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Conjugation of normalized same-Levi families extended by zero

Let `x : Lift D E` be a Weyl lift carrying a set `S` of parabolic decompositions with
Levi factor `D.M` onto a set `S'` with Levi factor `E.M`. If the unnormalized families
`J` (for `π`) and `J'` (for `xπ`) satisfy `L(x̃) ∘ J_{Q'|Q} = J'_{Q₁'|Q₁} ∘ L(x̃)` for
`Q, Q' ∈ S` with `x̃ Q x̃⁻¹ = Q₁`, `x̃ Q' x̃⁻¹ = Q₁'`, and the normalizing scalars satisfy
`r_{Q'|Q} = r'_{Q₁'|Q₁}` for the same pairs, then the normalized families
`r⁻¹ J` and `r'⁻¹ J'`, extended by zero off `S × S` and `S' × S'`, are compatible with
conjugation by `x` in the sense of `SameLeviFamily.Conjugates` (Arthur, (2.3.8) and
Proposition 2.3.1, at one parameter).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `x : Lift D E` be a Weyl lift, `S` and `S'` sets of parabolic decompositions with
Levi factors `D.M` and `E.M` such that `Q ∈ S ↔ Q₁ ∈ S'` whenever `x̃ Q x̃⁻¹ = Q₁`, `J` a
same-Levi family for `π`, `J'` one for `xπ`, and `r Q Q' = r_{Q'|Q}`, `r' Q₁ Q₁' = r'_{Q₁'|Q₁}`
complex scalars. If `L(x̃) ∘ J_{Q'|Q} = J'_{Q₁'|Q₁} ∘ L(x̃)` and `r_{Q'|Q} = r'_{Q₁'|Q₁}` for all
`Q, Q' ∈ S` and all `Q₁, Q₁'` with `x̃ Q x̃⁻¹ = Q₁` and `x̃ Q' x̃⁻¹ = Q₁'`, then the family equal
to `r_{Q'|Q}⁻¹ J_{Q'|Q}` on `S × S` and to `0` elsewhere and the family equal to
`r'_{Q₁'|Q₁}⁻¹ J'_{Q₁'|Q₁}` on `S' × S'` and to `0` elsewhere are compatible with conjugation
by `x`. -/
def SameLeviNormalizedConjugationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G} (x : Lift D E)
    {π : Representation ℂ D.M V}
    (S : Set (LeviParabolic D.M)) (S' : Set (LeviParabolic E.M))
    (J : SameLeviFamily D.M π) (J' : SameLeviFamily E.M (x.act π))
    (r : LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (r' : LeviParabolic E.M → LeviParabolic E.M → ℂ),
    (∀ (Q : LeviParabolic D.M) (Q₁ : LeviParabolic E.M), x.Transports Q Q₁ →
      (Q ∈ S ↔ Q₁ ∈ S')) →
    (∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M)
      (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁'),
      (h'.left π 1).comp (J Q Q') = (J' Q₁ Q₁').comp (h.left π 1)) →
    (∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' → r Q Q' = r' Q₁ Q₁') →
    SameLeviFamily.Conjugates x (SameLeviFamily.extendByZero S (J.normalize r))
      (SameLeviFamily.extendByZero S' (J'.normalize r'))

end Langlands.Endoscopy.GenericIntertwining
