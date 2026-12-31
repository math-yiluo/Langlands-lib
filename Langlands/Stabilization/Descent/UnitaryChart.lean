import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryGeometric

/-! # The pinned chart at the rational degree-four unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Matrix hiding J
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy TwistedElliptic TwistedElliptic.Centralizer
open TwistedElliptic.SpecialPrenormRealization (model coord)

namespace UnitaryOrbit

abbrev K := AlgebraicClosure ℚ
abbrev Mat := Matrix (Fin 4) (Fin 4) K

def P : Mat := diagonal ![1, 1, 1, -1]
def d : Mat := diagonal ![1, -1, 1, -1]
def S : Mat := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def J : Mat := d * S

def R (a : K) : Mat := (a • P) * J⁻¹

/-- Use the fourth root of unity `a²` in the isotropic basis. -/
def g (a : K) : Mat :=
  !![1, a ^ 2, 0, 0; 0, 0, 1, 1; 0, 0, 1 / (2*a), -1 / (2*a);
    1 / (2*a), -(a ^ 2) / (2*a), 0, 0]

/-- Nontrivial restriction to the fourth cyclotomic field. -/
def outer (a : K) (σ : Gal ℚ) : Prop := σ (a ^ 2) ≠ a ^ 2

open Classical in
/-- The scalar in `D.z` before passing to torus coinvariants. -/
def shift (a : K) (σ : Gal ℚ) : K := if outer a σ then a / σ a else σ a / a

/-- The elliptic identity and matrix splitting of `PairExpansionUnitaryGeometricStatement`,
with the quadratic action and the choices in the quasi-split chart retained. -/
structure Chart where
  G : GroupScheme (Spec (CommRingCat.of ℚ))
  hG : IsConnectedReductive G
  θ : G ≅ G
  L : QuasiSplitChart ℚ
  D : TwistedInnerForm θ L
  e : overClosure G ≅ model K
  ρ : Geom G →* Mat
  ss : IsQuasiSemisimple θ 1
  regular : SplitRegular θ
  elliptic : IsElliptic hG θ 1
  centre : Subsingleton (positiveTwistedCentre θ)
  missed : ∀ q, D.IsSpecialPoint q → ∀ y, D.translate y (geometricPoint 1) ≠ q
  matrix : ∀ t, ρ t = coord (rationalPoints.map e.hom ((geomEquiv G).symm t))
  injective : Function.Injective ρ
  det : ∀ t, (ρ t).det = 1
  onto : ∀ X : Mat, X.det = 1 → ∃ t, ρ t = X
  dual : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P
  full : ∀ t, t ∈ geomFull hG θ 1 ↔ ρ t * P * (ρ t)ᵀ = P
  a : K
  fourth : a ^ 4 = -1
  conjugation : ∃ σ : Gal ℚ, σ * σ = 1 ∧ outer a σ ∧ σ a * a = 1
  action : ∀ (σ : Gal ℚ) t, (¬ outer a σ → ρ (σ • t) = (ρ t).map σ) ∧
    (outer a σ → ρ (σ • t) * P * ((ρ t).map σ)ᵀ = P)
  pinned : let m := fun t => ρ ((geomIso D.groupIso).symm t)
           ∀ t, m (geomAut L.twist t) * J * (m t)ᵀ = J
  origin : ρ ((geomIso D.groupIso).symm D.origin) = R a
  cochain : ∀ σ, (¬ outer a σ → D.u σ = 1) ∧ (outer a σ → D.u σ = D.origin)

namespace Chart

variable (C : Chart)

/-- The same geometric matrix coordinates on the quasi-split group. -/
def m : Geom C.L.group →* Mat := C.ρ.comp (geomIso C.D.groupIso).symm.toMonoidHom

/-- The geometric location of the rational identity after transport. -/
def q (x : Geom C.L.group) := C.D.translate x (geometricPoint 1)

end Chart
end UnitaryOrbit

open UnitaryOrbit

/-- Realize the rational counterexample with the specified pinned chart. -/
def UnitaryChartStatement : Prop := Nonempty Chart

open Classical in
/-- The exact determinant-one change of basis, the action in the pinned chart,
and the central translation of the twisted origin. -/
def UnitaryTransportStatement : Prop :=
  (∀ a : K, a ^ 4 = -1 → (R a).det = 1 ∧ R a * J = a • P ∧
    (g a).det = 1 ∧ g a * (a • P) * (g a)ᵀ = S ∧ d * J = S) ∧
  ∀ C : Chart,
    (∃ x, C.m x = g C.a ∧ C.m (C.q x) = d) ∧
    ∀ σ : Gal ℚ,
      (∀ t, (¬ outer C.a σ → C.m (σ • t) = (C.m t).map σ) ∧
        (outer C.a σ → C.m (σ • t) * J * ((C.m t).map σ)ᵀ = J)) ∧
      C.m (C.D.z σ) = shift C.a σ • (1 : Mat) ∧
      shift C.a σ ^ 2 = if outer C.a σ then -1 else 1

end Langlands.Stabilization.Descent
