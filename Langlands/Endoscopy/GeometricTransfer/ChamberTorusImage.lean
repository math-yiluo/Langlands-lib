import Langlands.Endoscopy.GeometricTransfer.ChamberWeylCutoff
import Langlands.Endoscopy.GeometricTransfer.RealCuspInversion
import Langlands.Endoscopy.GeometricTransfer.KDiagram

/-! # From the elliptic torus image to lifts on individual chambers -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
universe u v w t s

namespace ArchOrbital

/-- Regular elliptic points, their transport law, the ambient space for support
and the charts testing smooth extension after sign normalization. -/
structure EllipticTori (A : ArchOrbital.{u,v,w}) where
  P : Type t
  orbit : P → A.tests.Index
  relate : P → P → ℂˣ → Prop
  X : Type t
  [top : TopologicalSpace X]
  loc : P → X
  Chart : Type s
  E : Chart → Type t
  [norm : ∀ d, NormedAddCommGroup (E d)]
  [space : ∀ d, NormedSpace ℝ (E d)]
  region : ∀ d, Set (E d)
  point : ∀ d, region d → P
  sign : ∀ d, E d → ℂ

attribute [local instance] EllipticTori.top EllipticTori.norm EllipticTori.space
variable {A : ArchOrbital.{u,v,w}}

namespace EllipticTori
variable (T : EllipticTori.{u,v,w,t,s} A)

def pull (d : T.Chart) (φ : T.P → ℂ) (v : T.E d) : ℂ := by
  classical
  exact if hv : v ∈ T.region d then φ (T.point d ⟨v, hv⟩) else 0

/-- The sufficiency direction of the cuspidal image description on elliptic tori. -/
def Realizes (C : Submodule ℂ A.Q) : Prop := ∀ φ : T.P → ℂ,
  (∃ K : Set T.X, IsCompact K ∧ ∀ p, φ p ≠ 0 → T.loc p ∈ K) →
  (∀ p q a, T.relate p q a → φ q = (a : ℂ) * φ p) →
  (∀ d, RealRoot.SmoothAlong (T.region d) (fun v => T.sign d v * T.pull d φ v)) →
  ∃ y ∈ C, ∀ p, A.tests.eval (T.orbit p) y = φ p

end EllipticTori

namespace Chamber.EllipticPiece
variable {D : Type} {charts : D → A.Chamber} (B : EllipticPiece charts)

/-- Two weighted coordinates agree up to the local character, or both vanish
for every function supported inside `U`. -/
def Compatible (U : Set B.base.E) (a : ℂ) (x : B.base.E) (b : ℂ) (y : B.base.E) : Prop :=
  ((a = 0 ∨ x ∉ U) ∧ (b = 0 ∨ y ∉ U)) ∨ ∃ g : B.W, x = B.act g y ∧ a * B.χ g = b

theorem Compatible.apply {B : EllipticPiece charts} {U : Set B.base.E} {a b : ℂ}
    {x y : B.base.E} (h : B.Compatible U a x b y) {f : B.base.E → ℂ}
    (hf : tsupport f ⊆ U) (ht : B.Transforms f) : a * f x = b * f y := by
  have zero (z : B.base.E) (c : ℂ) (hz : c = 0 ∨ z ∉ U) : c * f z = 0 := by
    rcases hz with rfl | hz
    · rw [zero_mul]
    · have h0 : f z = 0 := by
        by_contra hn
        exact hz (hf (subset_closure hn))
      rw [h0, mul_zero]
  rcases h with ⟨hx, hy⟩ | ⟨g, rfl, he⟩
  · rw [zero x a hx, zero y b hy]
  · rw [ht, ← mul_assoc, he]

variable (T : EllipticTori.{u,v,w,t,s} A) (C : Submodule ℂ A.Q)

/-- An exponential patch described by its weighted coordinates on all regular
torus points. Setting the weight to zero gives extension by zero. -/
structure Patch where
  U : Set B.base.E
  near : U ∈ 𝓝 0
  coord : T.P → B.base.E
  weight : T.P → ℂ
  bounded : ∃ K : Set T.X, IsCompact K ∧ ∀ p, weight p ≠ 0 → coord p ∈ U → T.loc p ∈ K
  transport : ∀ p q a, T.relate p q a →
    B.Compatible U (weight q) (coord q) ((a : ℂ) * weight p) (coord p)
  transition : ∀ d : T.Chart, ∃ (m : T.E d → ℂ) (u : T.E d → B.base.E),
    (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ m v ∧ ContDiffAt ℝ ∞ u v) ∧
    ∀ᶠ v in 𝓝 0, ∀ hv : v ∈ T.region d, let p := T.point d ⟨v, hv⟩
      B.Compatible U (T.sign d v * weight p) (coord p) (m v) (u v)
  rays : ∀ d z, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (B.weight d z = 0 ∧ ∀ y ∈ C, A.tests.eval ((charts d).point z t) y = 0) ∨
    ∃ (p : T.P) (a : ℂ),
      (∀ y ∈ C, A.tests.eval ((charts d).point z t) y = a * A.tests.eval (T.orbit p) y) ∧
      B.Compatible U (a * weight p) (coord p) (B.weight d z) (t • B.coord d z)

namespace Patch
variable {B T C} (P : B.Patch T C)

def extend (f : B.base.E → ℂ) (p : T.P) : ℂ := P.weight p * f (P.coord p)

theorem regular {f : B.base.E → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ P.U)
    (ht : B.Transforms f) (d : T.Chart) :
    RealRoot.SmoothAlong (T.region d) (fun v => T.sign d v * T.pull d (P.extend f) v) := by
  obtain ⟨m, u, hu, he⟩ := P.transition d
  refine ⟨fun v => m v * f (u v), ?_, ?_⟩
  · filter_upwards [hu] with v hv
    exact hv.1.mul (hf.contDiffAt.comp v hv.2)
  · filter_upwards [he] with v hv hreg
    rw [EllipticTori.pull, dite_eq_left hreg, extend, ← mul_assoc]
    exact ((hv hreg).apply hs ht).symm

include P in
theorem smoothLifts (image : T.Realizes C) : B.SmoothLifts C := by
  refine ⟨P.U, P.near, fun f hf _ hs ht => ?_⟩
  obtain ⟨K, hK, hb⟩ := P.bounded
  have hbound : ∀ p, P.extend f p ≠ 0 → T.loc p ∈ K := by
    intro p hp
    exact hb p (left_ne_zero_of_mul hp) (hs (subset_closure (right_ne_zero_of_mul hp)))
  have htransport : ∀ p q a, T.relate p q a → P.extend f q = (a : ℂ) * P.extend f p := by
    intro p q a h
    rw [extend, extend, ← mul_assoc]
    exact (P.transport p q a h).apply hs ht
  obtain ⟨y, hy, he⟩ := image _ ⟨K, hK, hbound⟩ htransport (P.regular hf hs ht)
  refine ⟨y, hy, fun d z => ?_⟩
  filter_upwards [P.rays d z] with t hr
  rcases hr with ⟨hz, hv⟩ | ⟨p, a, hv, hc⟩
  · rw [hz, zero_mul, hv y hy]
  · rw [hv y hy, he, extend, ← mul_assoc]
    exact hc.apply hs ht

end Patch
end Chamber.EllipticPiece
end ArchOrbital

namespace KDiagram
open SimultaneousTransfer RealCusp
variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
  {m : Z.diagram.Rows} (R : Coordinates.{0,0,0,t} Z.diagram m) (B : R.Tori) (patches : Set R.Patch)

/-- The elliptic torus tests underlying the regular inversion data. -/
def sourceTori : ArchOrbital.EllipticTori (KOrbital.invariant C) where
  P := R.P
  orbit := R.orbit
  relate := R.relate
  X := B.X
  loc := B.source
  Chart := patches
  E d := d.val.E
  region d := d.val.R
  point d := d.val.point
  sign d := d.val.sign

theorem realizes_sourceTori (H : R.Descent B patches) :
    (Z.sourceTori R B patches).Realizes Z.diagram.cuspidal := by
  intro φ hb ht hs
  exact H.source φ hb ht (fun d hd => hs ⟨d, hd⟩)

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
