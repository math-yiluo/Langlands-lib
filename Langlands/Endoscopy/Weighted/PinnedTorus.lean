import Langlands.Endoscopy.Weighted.TorusPairingCharacter
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The pinned geometric representative for the absolute twisted factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal TwistedConjugacy LocalDuality

variable {Γ U V G H X : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group G] [Group H] [MulDistribMulAction Γ G] [MulAction Γ X]

/-- Geometric part of the data of Mœglin–Waldspurger I.6.3 in torus
coordinates. `G → H` is the map from the simply connected group to the
adjoint group on geometric points. The twisted origin and the rational
point in this description also belong to the adjoint space. -/
structure PinnedTorus (C : TorusComplex Γ U V) (B : TwistedSpace H X) (π : G →* H) where
  sc : U →* G
  sc_injective : Function.Injective sc
  sc_equivariant : ∀ σ a, sc (C.act₀ σ a) = σ • sc a
  ad : V →* H
  ad_injective : Function.Injective ad
  /-- Conjugator from the chosen pinning to the rational pinning. -/
  g : G
  /-- Origin of the twisted space attached to the chosen pinning. -/
  e : X
  origin : ∀ σ : Γ, σ • e = B.conj (π (g⁻¹ * σ • g)) e
  differential : ∀ a, ad (C.d a) = (B.ad e (π (sc a)))⁻¹ * π (sc a)
  ν : V
  compatible : ∀ σ, σ • B.left (ad ν) e = B.left (ad (C.act₁ σ ν)) (σ • e)
  rational : ∀ σ : Γ, σ • B.left (ad ν) e = B.left (ad ν) e
  /-- The product of the coroot evaluations on the inversion set. -/
  r : Γ → U
  /-- The Springer representatives of the Weyl elements. -/
  n : Γ → G
  fixed : ∀ σ, B.ad e (π (sc (r σ) * n σ)) = π (sc (r σ) * n σ)
  /-- The splitting identity for `r n` relative to the pinned action. -/
  splitting : ∀ σ τ : Γ, sc (r (σ * τ)) * n (σ * τ) =
    sc (r σ) * n σ * (g⁻¹ * σ • g) * (σ • (sc (r τ) * n τ)) * (g⁻¹ * σ • g)⁻¹
  /-- Coordinates of `r n u` in the simply connected torus. -/
  v : Γ → U
  coord : ∀ σ, sc (v σ) = sc (r σ) * n σ * (g⁻¹ * σ • g)
  regular : C.regular v

namespace PinnedTorus
variable {C : TorusComplex Γ U V} {B : TwistedSpace H X} {π : G →* H}
  (T : PinnedTorus C B π)

/-- The geometric pair `(V_T,ν_ad)`. -/
def representative : (Γ → U) × V := (T.v, T.ν)

theorem cocycle (σ τ : Γ) : T.v (σ * τ) = T.v σ * C.act₀ σ (T.v τ) := by
  apply T.sc_injective
  rw [map_mul, T.sc_equivariant, T.coord, T.coord, T.coord, T.splitting]
  simp only [smul_mul', smul_inv', mul_smul]
  group

theorem coboundary (σ : Γ) : C.d (T.v σ) = T.ν⁻¹ * C.act₁ σ T.ν := by
  have hr := T.rational σ
  rw [T.compatible, T.origin, TwistedSpace.conj, B.commute, B.right_eq_left_ad,
    ← B.mul_left, ← B.mul_left] at hr
  have he := (B.left_bijective T.e).1 hr
  apply T.ad_injective
  rw [T.differential, T.coord, map_mul π, map_mul (B.ad T.e), T.fixed, map_mul T.ad, map_inv]
  rw [← he]
  group

theorem cycle : C.IsCycle T.representative := ⟨T.regular, T.cocycle, T.coboundary⟩

/-- Transport of the input data in common torus coordinates. The new pinning
is obtained by left conjugation by `h`. -/
structure Transport (T' : PinnedTorus C B π) (h : G) : Prop where
  sc : ∀ a, T'.sc a = h * T.sc a * h⁻¹
  pin : T'.g = T.g * h⁻¹
  coroot : T'.r = T.r
  springer : ∀ σ, T'.n σ = h * T.n σ * h⁻¹
  torus : T'.ν = T.ν

variable [TopologicalSpace Γ] {A : Type*} [CommGroup A] [MulDistribMulAction Γ A]
  {T T' : PinnedTorus C B π} {h : G}

theorem Transport.representative_mul (t : T.Transport T' h) (j : KernelTorusMap A C)
    (z : Cocycle Γ A) (hz : ∀ σ, T.sc (j.incl (z.val σ)) = h⁻¹ * σ • h) :
    T'.representative * j.push z = T.representative := by
  apply Prod.ext
  · funext σ
    change T'.v σ * j.incl (z.val σ) = T.v σ
    apply T.sc_injective
    have hc := T'.coord σ
    rw [t.sc, t.sc, t.pin, t.coroot, t.springer, smul_mul', smul_inv'] at hc
    have hd : T.sc (T'.v σ) = h⁻¹ * (h * T.sc (T'.v σ) * h⁻¹) * h := by group
    rw [map_mul, hd, hc, hz, T.coord]
    group
  · exact (mul_one T'.ν).trans t.torus

variable {W U' V' : Type*} [Group W] [CommGroup U'] [CommGroup V']
  {D : TorusComplex W U' V'}

theorem Transport.inverse_pair (t : T.Transport T' h) (j : KernelTorusMap A C)
    (P : TorusComplex.Pairing C D) {y : (W → U') × V'} (hy : D.IsCycle y)
    (z : Cocycle Γ A) (hlc : IsLocallyConstant z.val)
    (hz : ∀ σ, T.sc (j.incl (z.val σ)) = h⁻¹ * σ • h) :
    (P.pair T'.representative y)⁻¹ =
      (P.pair T.representative y)⁻¹ * j.character P hy (lcClass z hlc) :=
  j.inverse_pair_transport P hy T.cycle T'.cycle z hlc (t.representative_mul j z hz)

end PinnedTorus
end Langlands.Endoscopy.Weighted
