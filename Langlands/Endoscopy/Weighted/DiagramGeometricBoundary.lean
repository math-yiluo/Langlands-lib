import Langlands.Endoscopy.Weighted.DiagramInversionTransport
import Langlands.Endoscopy.Weighted.PinnedNormalizers

/-! # Geometric boundary equations from comparison of pinnings -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

namespace WeylCup

variable {Λ J J' Y M N : Type*} [Group Λ] [Group J] [Group J']
  [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}

/-- The torus coordinates at a twisted origin in the reference pinning. -/
structure TwistedCoordinates (Z : TorusComplex Λ M N) (B : TwistedSpace J' Y) (π : J →* J') where
  j : M →* J
  inj : Function.Injective j
  ad : N →* J'
  ad_inj : Function.Injective ad
  e : Y
  comm : ∀ v x, ad v * π (j x) = π (j x) * ad v
  diff : ∀ x, ad (Z.d x) = (B.ad e (π (j x)))⁻¹ * π (j x)

namespace TwistedCoordinates
variable {B : TwistedSpace J' Y} {π : J →* J'} (T : TwistedCoordinates Z B π)

/-- Conjugate the semisimple point into reference coordinates. -/
def places (y : Y) (g : J) (v : N) : Prop := B.left (T.ad v) T.e = B.conj (π g)⁻¹ y

theorem change {y : Y} {g : J} {v v' : N} (x : M) (h : T.places y g v)
    (h' : T.places y (T.j x * g) v') : v' = v * Z.d x := by
  unfold places at h h'
  rw [map_mul,mul_inv_rev,B.conj_mul,← h,TwistedSpace.conj,inv_inv,B.commute,
    B.commute,B.right_eq_left_ad,← B.mul_left,← B.mul_left,map_inv] at h'
  apply T.ad_inj
  rw [(B.left_bijective T.e).1 h',map_mul,← T.comm,mul_assoc]
  have h₀ := T.comm (Z.d x) x
  rw [T.diff] at h₀
  rw [T.diff]
  exact congrArg (T.ad v * ·) (mul_right_cancel (by rw [mul_assoc]; exact h₀.symm))

end TwistedCoordinates

variable [MulDistribMulAction Λ J] {B : TwistedSpace J' Y} {π : J →* J'}
  (T : TwistedCoordinates Z B π)

/-- The two words in the reference pinning, with the conjugator identifying
the pinning coordinates. -/
structure Normalizers where
  ambient : Λ → J
  lie : Λ → J
  g : J
  act : ∀ h u, T.j (Z.act₀ h u) = ambient h * h • T.j u * (ambient h)⁻¹

namespace Normalizers
variable {T} (A : Normalizers T)

def ratio (h : Λ) (g : J) := normalizerRatio h (A.ambient h) (A.lie h) g

theorem change (h : Λ) (x u v : M) (hx : T.j x = T.j u * A.ratio h A.g) :
    T.j u * A.ratio h (T.j v * A.g) = T.j (x * (v⁻¹ * Z.act₀ h v)) := by
  have he : A.ratio h A.g = T.j (u⁻¹ * x) := by rw [map_mul,map_inv,hx,inv_mul_cancel_left]
  unfold ratio at he ⊢
  rw [normalizerRatio_boundary _ _ _ _ _ _ _ _ he (A.act h v), ← map_mul, ← mul_assoc,
    mul_inv_cancel_left]

end Normalizers
end WeylCup

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} [CharZero K] [CharZero Ω]
  (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  (ε : rationalPoints S.toGrp)
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  (A₁ : Normalizers T₁) (x : L.Input c.coordinates)

/-- Coordinates of the common geometric input before restriction. -/
structure GeometricInput where
  y : Y₁
  point : T₁.places y A₁.g x.point
  data : a.Pos → PinnedArgument.Row
  word : ∀ h, T₁.j (x.x h) = T₁.j (c.coordinates.inversion h (arguments c data x.point)) *
    A₁.ratio h A₁.g

/-- Transport of the two rational pinnings. The discrepancy changes by a
torus element `v` on the left. -/
structure PinningTransport (P₀ : GeometricInput A₁ x) where
  v : M
  φ : J →* J₁
  equiv : ∀ w g, φ (p w • g) = Dg.i w • φ g
  torus : ∀ v, φ (t.based v) = T₁.j (Dg.g.f₀ v)
  ambient : ∀ w, φ (t.basedWord (p w)) = A₁.ambient (Dg.i w)
  lie : ∀ w, φ (l.basedWord t χ i (p w)) = A₁.lie (Dg.i w)
  discrepancy : φ (l.discrepancy t χ i) = T₁.j v * A₁.g
  point : T₁.places P₀.y (φ (l.discrepancy t χ i)) (Dg.g.f₁ t.ν)
  rows : Dg.rows ε = P₀.data

namespace PinningTransport
variable {Dg ε t l χ i A₁ x} {P₀ : GeometricInput A₁ x}
  (f : Dg.PinningTransport ε t l χ i A₁ x P₀)

omit [CharZero K] in
theorem geom₁ : Dg.g.f₁ (t.relative i.j l.inverse).2 = x.point * Z.d f.v := by
  change Dg.g.f₁ (t.ν * 1) = _
  rw [mul_one]
  exact T₁.change f.v P₀.point (f.discrepancy ▸ f.point)

theorem geom₀ (ha : q.AdaptedData ε) (hv : r.HasValues ε t.ν) (hg : t.r = b.special q.a)
    (hl : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ)) (w : W) :
    Dg.g.f₀ ((t.relative i.j l.inverse).1 (p w) * b.product (q.fullData b R.powers ε) (p w)) =
      x.x (Dg.i w) * (f.v⁻¹ * Z.act₀ (Dg.i w) f.v) := by
  have h₁ : Dg.g.f₁ t.ν = x.point * Z.d f.v := by
    have e := f.geom₁
    change Dg.g.f₁ (t.ν * 1) = _ at e
    rwa [mul_one] at e
  have ht : arguments c (Dg.rows ε) (Dg.g.f₁ t.ν) = arguments c P₀.data x.point := by
    funext j
    rw [f.rows,h₁,arguments,arguments,map_mul,c.coordinates.kills,mul_one]
  apply T₁.inj
  rw [← f.torus,q.geometric_ratio b ε t l χ i hg hl,map_mul,f.torus,Dg.map_combined ε ha t.ν hv,
    ht,← A₁.change _ _ _ _ (P₀.word (Dg.i w))]
  simp only [Normalizers.ratio,normalizerRatio,map_mul,map_inv,f.ambient,f.lie,f.equiv,f.discrepancy]

end PinningTransport
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
