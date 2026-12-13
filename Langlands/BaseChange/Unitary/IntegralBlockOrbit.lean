import Langlands.BaseChange.Unitary.DiagonalInduced
import Langlands.BaseChange.Unitary.WeilSimilitudeCenter
import Langlands.BaseChange.Unitary.WeilSimilitudeDescent

/-! # Integral block groups over one multiplier factor -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u

namespace Langlands.BaseChange.Unitary

open GroupScheme GeneralLinear AdjointPattern PartnerProjection Langlands.Algebra.SeparableTensor

/-- Coefficients and block shapes for an integral group over one factor of the
multiplier algebra, with a distinguished coefficient ring detecting conjugation. -/
structure IntegralBlockOrbit (A : Type u) [CommRing A] (n : ℕ) where
  R : Type u
  [ring : CommRing R]
  [alg : Algebra A R]
  [finite : Module.Finite A R]
  [free : Module.Free A R]
  [etale : Algebra.Etale A R]
  W : Type u
  [index : Fintype W]
  [dec : DecidableEq W]
  E : W → Type u
  [coeff : ∀ w, CommRing (E w)]
  [coeffAlg : ∀ w, Algebra R (E w)]
  [base : ∀ w, Algebra A (E w)]
  [tower : ∀ w, IsScalarTower A R (E w)]
  [coeffFinite : ∀ w, Module.Finite R (E w)]
  [coeffFree : ∀ w, Module.Free R (E w)]
  [coeffEtale : ∀ w, Algebra.Etale R (E w)]
  bar : W → W
  c : ∀ w, E (bar w) →ₐ[R] E w
  involutive : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w
  fixed : ∀ x : ∀ w, E w, (∀ w, c w (x (bar w)) = x w) → ∃ r : R, ∀ w, x w = algebraMap R (E w) r
  i : W
  [domain : IsDomain (E i)]
  injective : Function.Injective (algebraMap R (E i))
  moved : ∃ x : ∀ w, E w, x i ≠ c i (x (bar i))
  shape : W → BlockShape n
  reverse : ∀ w, shape (bar w) = (shape w).reverse
  length : ∀ w, (shape w).length = (shape i).length

namespace IntegralBlockOrbit

attribute [instance] ring alg finite free etale index dec coeff coeffAlg base tower coeffFinite
  coeffFree coeffEtale domain
attribute [local instance] diagonal_affine diagonal_finiteType

variable {A : Type u} [CommRing A] {n : ℕ} (D : IntegralBlockOrbit A n)

abbrev basis (w : D.W) := Module.Free.chooseBasis D.R (D.E w)

abbrev group (p : AdjointPattern D.bar n) :=
  AffineWeil.groupScheme A D.R (p.group D.c D.involutive D.basis)

abbrev ambient := D.group (blocks D.shape D.reverse)
abbrev triangular := D.group (upper D.shape D.reverse)

abbrev diag (m : ℕ) := AffineWeil.commGroupScheme A D.R (diagonalGroup D.c D.involutive D.basis m).toGrp

def incl : (D.diag n).toGrp ⟶ D.triangular :=
  AffineWeil.map A D.R (inclusionHom D.c D.involutive D.basis (diagonal_le (upper D.shape D.reverse)))

def embed : D.triangular ⟶ D.ambient :=
  AffineWeil.map A D.R (inclusionHom D.c D.involutive D.basis (upper_le_blocks D.shape D.reverse))

def proj : D.triangular ⟶ (D.diag n).toGrp :=
  AffineWeil.map A D.R (diagonalHom D.shape D.reverse D.c D.involutive D.basis)

abbrev scalars := D.diag (D.shape D.i).length

def scalarHom : D.scalars.toGrp ⟶ D.ambient :=
  weilBlockScalarHom D.involutive D.basis D.shape D.reverse D.length A

theorem trace : ScalarTrace D.c := scalarTrace_of_fixed D.involutive D.fixed

theorem induced (k : Type u) [Field k] [Algebra A k] (m : ℕ) :
    IsInducedTorus ((CommGroupScheme.baseChange (Spec.algebraMap A k)).obj (D.diag m)) :=
  DiagonalParameter.isInducedTorus D.involutive (scalarNorm_of_fixed D.involutive D.fixed)
    D.basis D.trace D.i A k m

instance finite_base (w : D.W) : Module.Finite A (D.E w) := Module.Finite.trans D.R _
instance free_base (w : D.W) : Module.Free A (D.E w) := Module.Free.trans (S := D.R)
instance etale_base (w : D.W) : Algebra.Etale A (D.E w) := Algebra.Etale.comp A D.R _

variable {S : Type u} [CommRing S] [Algebra A S] [IsDomain S] [Module.Flat A S]
  (hs : Function.Injective (algebraMap A S))
  (he : Algebra.IsFiniteSplit S (S ⊗[A] D.E D.i)) (hr : Algebra.IsFiniteSplit S (S ⊗[A] D.R))

local notation "F" => GroupScheme.baseChange (algebraBaseMap A S)

set_option maxHeartbeats 1600000 in
/-- Split diagram on the common étale cover of the base. -/
def factors {J : Type} (e : J ≃ (D.R →ₐ[A] S)) :
    BlockPointModel.ClosedFactors J n
      (T := (CommGroupScheme.baseChange (algebraBaseMap A S)).obj (D.diag n))
      ((F).map (D.incl ≫ D.embed)) ((F).map D.embed) ((F).map D.proj) := by
  unfold incl embed
  erw [← AffineWeil.map_comp]
  exact closedWeilFactors D.involutive D.basis D.shape D.reverse D.trace D.moved D.injective hs he hr e

include hs he hr in
set_option maxHeartbeats 1600000 in
theorem center_represented [Module.Finite A S] [Algebra.Etale A S] :
    (center D.ambient).IsRepresentedBy D.scalarHom :=
  weilCenter D.involutive D.basis D.shape D.reverse D.length D.trace D.moved D.injective hs he hr

end IntegralBlockOrbit
end Langlands.BaseChange.Unitary
