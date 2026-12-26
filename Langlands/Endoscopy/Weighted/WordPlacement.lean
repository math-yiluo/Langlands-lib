import Langlands.Endoscopy.Weighted.SignedWords
import Langlands.Endoscopy.Weighted.DiagramGeometricBoundary

/-! # Torus coordinates of two normalizer words acting on a twisted space -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal

variable {Λ Γ : Type} [Group Λ] [Group Γ] {J J' Y M N : Type*} [Group J] [Group J']
  [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N} {π : J →* J'}
  [MulDistribMulAction Λ J] {B : TwistedSpace J' Y} {T : TwistedCoordinates Z B π}

namespace Normalizers
variable [MulAction Λ Y] (A : Normalizers T)

/-- The words induce the same torus action in the two sets of
coordinates. The ambient word preserves the origin, and the second
word preserves the point in its own coordinates. -/
structure Alignment (y : Y) (v : N) : Prop where
  placed : T.places y A.g v
  central : ∀ x, (∀ u, x * T.j u = T.j u * x) → ∃ t, T.j t = x
  second : ∀ h u, A.g⁻¹ * T.j (Z.act₀ h u) * A.g =
    A.lie h * h • (A.g⁻¹ * T.j u * A.g) * (A.lie h)⁻¹
  equiv : ∀ (h : Λ) x, h • B.conj (π x)⁻¹ y = B.conj (π (h • x))⁻¹ (h • y)
  left : ∀ (h : Λ) u, h • B.left (T.ad u) T.e =
    B.left ((π (A.ambient h))⁻¹ * T.ad (Z.act₁ h u) * π (A.ambient h)) (h • T.e)
  origin : ∀ h, B.conj (π (A.ambient h))⁻¹ (h • T.e) = T.e
  fixed : ∀ h, B.conj (π (A.lie h))⁻¹ (h • y) = y

namespace Alignment
variable {A} {y : Y} {v : N} (d : A.Alignment y v)

include d in
theorem in_torus (h : Λ) : ∃ x, T.j x = A.ratio h A.g := by
  apply d.central
  intro u
  obtain ⟨u,rfl⟩ := (Z.act₀ h).surjective u
  have eq := d.second h u
  simp only [smul_mul',smul_inv'] at eq
  have e' : h • T.j u =
      h • A.g * (A.lie h)⁻¹ * (A.g⁻¹ * T.j (Z.act₀ h u) * A.g) * A.lie h * (h • A.g)⁻¹ := by
    rw [eq]
    group
  have e₀ := A.act h u
  rw [e'] at e₀
  unfold ratio normalizerRatio
  calc
    _ = (A.ambient h * (h • A.g * (A.lie h)⁻¹ * (A.g⁻¹ * T.j (Z.act₀ h u) * A.g) *
           A.lie h * (h • A.g)⁻¹) * (A.ambient h)⁻¹) *
          (A.ambient h * h • A.g * (A.lie h)⁻¹ * A.g⁻¹) := by group
    _ = _ := by rw [← e₀]

def coord (h : Λ) := (d.in_torus h).choose

theorem ratio (h : Λ) : T.j (d.coord h) = A.ratio h A.g := (d.in_torus h).choose_spec

theorem transported (h : Λ) : T.places y (T.j (d.coord h) * A.g) (Z.act₁ h v) := by
  have hp := d.placed
  unfold TwistedCoordinates.places at hp ⊢
  have e := congrArg (fun z => B.conj (π (A.ambient h))⁻¹ (h • z)) hp
  rw [d.left, d.equiv, ← B.conj_mul, ← mul_inv_rev, ← map_mul] at e
  have hl (x b : J') (p : Y) :
      B.conj x⁻¹ (B.left (x⁻¹ * b * x) p) = B.left b (B.conj x⁻¹ p) := by
    rw [TwistedSpace.conj, TwistedSpace.conj, inv_inv, ← B.mul_left, ← mul_assoc,
      mul_inv_cancel_left, B.mul_left, B.commute]
  rw [hl, d.origin] at e
  rw [e, d.ratio, Normalizers.ratio, normalizerRatio, inv_mul_cancel_right,
    map_mul π _ (A.lie h)⁻¹, map_inv,
    mul_inv_rev, inv_inv, B.conj_mul]
  have hy := congrArg (B.conj (π (A.lie h))) (d.fixed h)
  rw [← B.conj_mul, inv_mul_cancel, show B.conj 1 (h • y) = h • y by
    rw [TwistedSpace.conj,inv_one,B.one_left,B.right_one]] at hy
  rw [← hy]

theorem point (h : Λ) : Z.d (d.coord h) = v⁻¹ * Z.act₁ h v := by
  rw [T.change (d.coord h) d.placed (d.transported h), inv_mul_cancel_left]

variable {I K : Type*} [Fintype I] [CommGroup K] {s : RootSigns Λ I}
  {δ : Λ →* MulAut K} (r : s.Coordinates δ Z) (P : SignedAction Γ s) (a b : I → K)

/-- Obtain the two word coordinates and the differential equation from
the actions. The two multiplication formulas are still required. -/
def words
    (ha : ∀ h k, k ∈ P.generators → A.ambient h * h • A.ambient k =
      T.j (r.doubleProduct h k a) * A.ambient (h * k))
    (hb : ∀ h k, k ∈ P.generators → A.lie h * h • A.lie k =
      A.g⁻¹ * T.j (r.doubleProduct h k b) * A.g * A.lie (h * k)) :
    P.Words r T.j A.ambient A.lie A.g v a b where
  inj := T.inj
  act := A.act
  y := d.coord
  ratio := d.ratio
  point := d.point
  first := ha
  second := hb

end Alignment
end Normalizers

namespace TwistedCoordinates

/-- Use the twisted space of the dual automorphism with identity origin. -/
def dual (θ : MulAut J') (j : M →* J) (ad : N →* J') (hj : Function.Injective j)
    (ha : Function.Injective ad) (hc : ∀ u t, ad u * π (j t) = π (j t) * ad u)
    (hd : ∀ t, ad (Z.d t) = π (j t) * (θ (π (j t)))⁻¹) :
    TwistedCoordinates Z (TwistedSpace.ofAut θ) π where
  j := j
  inj := hj
  ad := ad
  ad_inj := ha
  e := 1
  comm := hc
  diff t := by
    have h := (TwistedSpace.ofAut θ).right_eq_left_ad (1 : J') (π (j t))
    change 1 * θ (π (j t)) = (TwistedSpace.ofAut θ).ad 1 (π (j t)) * 1 at h
    rw [one_mul,mul_one] at h
    have e := hc (Z.d t) t
    rw [hd,mul_assoc,mul_left_cancel_iff] at e
    rw [← h,hd,e]

end TwistedCoordinates
end Langlands.Endoscopy.Weighted.WeylCup
