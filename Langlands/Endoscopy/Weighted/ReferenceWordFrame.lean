import Langlands.Endoscopy.Weighted.SignedReferenceValue

/-! # Comparing the original pinning words after restriction -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TwistedConjugacy RootSigns

variable {Γ Δ H : Type} [Group Γ] [Group Δ] [Group H]
  {U V R S : Type*} [CommGroup U] [CommGroup V] [CommGroup R] [CommGroup S]

/-- A normalizer presentation of a pair consisting of the uncorrected
cochain and the transported point. The acting group can be larger than
`Γ`. The words are recorded only on the subgroup used for evaluation. -/
structure WordFrame (X : TorusComplex Γ U V) (x : (Γ → U) × V) where
  L : Type
  [grp : Group L]
  σ : Γ →* L
  J : Type*
  J' : Type*
  [sc : Group J]
  [adj : Group J']
  [act : MulDistribMulAction L J]
  π : J →* J'
  j : U →* J
  ad : V →* J'
  inj : Function.Injective j
  ad_inj : Function.Injective ad
  θ : MulAut J'
  comm : ∀ v a, ad v * π (j a) = π (j a) * ad v
  diff : ∀ a, ad (X.d a) = π (j a) * (θ (π (j a)))⁻¹
  n : Γ → J
  m : Γ → J
  g : J
  s : J'
  action : ∀ w a, j (X.act₀ w a) = n w * σ w • j a * (n w)⁻¹
  ratio : ∀ w, j (x.1 w) = normalizerRatio (σ w) (n w) (m w) g
  point : ad x.2 = π g * s * (θ (π g))⁻¹

attribute [instance] WordFrame.grp WordFrame.sc WordFrame.adj WordFrame.act

namespace WordFrame
variable {X : TorusComplex Γ U V} {x : (Γ → U) × V} {Y : TorusComplex Γ R S} {y : (Γ → R) × S}
  (A : WordFrame X x) (B : WordFrame Y y)

def restrictTo (p : Δ →* Γ) : WordFrame (restrict p X) (pull p x) where
  L := A.L
  σ := A.σ.comp p
  J := A.J
  J' := A.J'
  π := A.π
  j := A.j
  ad := A.ad
  inj := A.inj
  ad_inj := A.ad_inj
  θ := A.θ
  comm := A.comm
  diff := A.diff
  n := A.n ∘ p
  m := A.m ∘ p
  g := A.g
  s := A.s
  action w := A.action (p w)
  ratio w := A.ratio (p w)
  point := A.point

/-- Both words and the twisted origin are transported exactly. The
conjugator is allowed to differ by a torus element. -/
structure Transport (f : X.Map Y) where
  shift : R
  φ : A.J →* B.J
  ψ : A.J' →* B.J'
  equiv : ∀ w g, φ (A.σ w • g) = B.σ w • φ g
  proj : ∀ g, ψ (A.π g) = B.π (φ g)
  twist : ∀ g, ψ (A.θ g) = B.θ (ψ g)
  torus : ∀ a, φ (A.j a) = B.j (f.f₀ a)
  ambient : ∀ b, ψ (A.ad b) = B.ad (f.f₁ b)
  first : ∀ w, φ (A.n w) = B.n w
  second : ∀ w, φ (A.m w) = B.m w
  conjugator : B.g = B.j shift * φ A.g
  origin : ψ A.s = B.s

namespace Transport
variable {A B} {f : X.Map Y} (t : A.Transport B f)

theorem cochain (w : Γ) : y.1 w = f.f₀ (x.1 w) * (t.shift⁻¹ * Y.act₀ w t.shift) := by
  apply B.inj
  rw [B.ratio, t.conjugator]
  refine normalizerRatio_boundary _ _ _ _ _ _ _ _ ?_ (B.action w t.shift)
  rw [← t.torus, A.ratio]
  simp only [normalizerRatio, map_mul, map_inv, t.first, t.second, t.equiv]

theorem point : y.2 = f.f₁ x.2 * Y.d t.shift := by
  apply B.ad_inj
  rw [B.point, t.conjugator, map_mul, map_mul, mul_inv_rev, map_mul, B.diff,
    ← mul_assoc (B.ad _), B.comm, ← t.ambient, A.point, map_mul, map_mul, map_inv,
    t.proj, t.twist, t.proj, t.origin]
  group

/-- The same torus translation gives the total boundary in both degrees. -/
theorem boundary : y = f.push x * Y.boundary t.shift :=
  Prod.ext (funext t.cochain) t.point

end Transport
end WordFrame

namespace SignedAction.Words
variable {I K J J' : Type*} [Fintype I] [CommGroup K] [Group J] [Group J']
  [MulDistribMulAction H J] {s : RootSigns H I} {X : TorusComplex H U V}
  {a : H →* MulAut K} {r : s.Coordinates a X} {P : SignedAction Γ s}
  {j : U →* J} {n m : H → J} {g : J} {v : V} {A B : I → K}
  (w : P.Words r j n m g v A B)

/-- The normalizer presentation at the original action, for instance
for a pair of dual words with point in the adjoint group. -/
def frame (π : J →* J') (ad : V →* J') (θ : MulAut J') (s₀ : J')
    (hi : Function.Injective ad) (hc : ∀ v a, ad v * π (j a) = π (j a) * ad v)
    (hd : ∀ a, ad (X.d a) = π (j a) * (θ (π (j a)))⁻¹)
    (hp : ad v = π g * s₀ * (θ (π g))⁻¹) : WordFrame (restrict P.j X) (pull P.j (w.y,v)) where
  L := H
  σ := P.j
  J := J
  J' := J'
  π := π
  j := j
  ad := ad
  inj := w.inj
  ad_inj := hi
  θ := θ
  comm := hc
  diff := hd
  n := n ∘ P.j
  m := m ∘ P.j
  g := g
  s := s₀
  action b := w.act (P.j b)
  ratio b := w.ratio (P.j b)
  point := hp

variable {Y : Type*} {D : TwistedSpace J' Y} {π : J →* J'} {T : TwistedCoordinates X D π}

/-- The geometric presentation takes the coordinate of the twisted point
at the chosen origin, before applying the conjugator. -/
def geometricFrame (w : P.Words r T.j n m g v A B) (y : Y) (hy : T.places y g v) :
    WordFrame (restrict P.j X) (pull P.j (w.y,v)) :=
  w.frame π T.ad (D.ad T.e) ((D.chart T.e).symm y) T.ad_inj T.comm (by
    intro a
    have h := T.comm (X.d a) a
    rw [T.diff] at h
    exact mul_right_cancel (by rw [T.diff, mul_assoc (π _)] ; exact h)) (by
    have he : D.conj (π g)⁻¹ (D.chart T.e ((D.chart T.e).symm y)) = D.chart T.e (T.ad v) := by
      rw [Equiv.apply_symm_apply]
      exact hy.symm
    have hp := ((D.conj_chart_eq_iff T.e _ _ _).mp he).symm
    rw [inv_inv, map_inv] at hp
    exact hp)

end SignedAction.Words
end Langlands.Endoscopy.Weighted.WeylCup
