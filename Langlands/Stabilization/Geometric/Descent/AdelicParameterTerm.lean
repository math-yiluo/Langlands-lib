import Langlands.Stabilization.Geometric.Descent.ParameterSelection
import Langlands.Stabilization.Geometric.Descent.AdelicRationalFibre
import Langlands.GroupScheme.GeometricConnectedness

/-! # Matched parameter contributions at a rational anchor -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe v w

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F]

local instance componentAffine (C : Component F) : IsAffineHom C.G.X.hom := C.reductive.isAffineHom

/-- Data of one descendant parameter and its unipotent terms at a fixed
rational anchor. The centralizer, dual models and inner index type may vary
with the parameter. -/
structure RationalTerm (C : Component F) (x : C.points) where
  I : GroupScheme (Spec (CommRingCat.of F))
  i : I ⟶ C.G
  hi : (C.G.pointCentralizer x).IsRepresentedBy i
  hI : IsConnectedReductive I
  D : GroupScheme (Spec (CommRingCat.of F))
  H : HasseData (D := D) hI C.reductive i
  E : EllipticPresentation x
  L : MatrixLGroup Gal(AlgebraicClosure F/F)
  R : MatrixLGroup Gal(AlgebraicClosure F/F)
  M : DualModel F C.G L
  N : DualModel F I R
  B : GaloisEllipticTriple F R
  s : centreRep (Elliptic.torusAction E.choice)
  h : Realizes (E.centralizerChoice hi hI) N s B.toGaloisEllipticDatum
  selection : MatchedPair.Selection C.reductive M h
  U : Type v
  coeff : U → ℂ
  transfer : MatchedPair M h → U → ℂ
  delta : U → ℂ
  theta : ℂ

namespace RationalTerm

variable {C : Component F} {x : C.points} (P : RationalTerm.{v} C x)

/-- Ambient parameter sum with the two finite stabilizer factors. -/
def ambient : ℂ := MatchedPair.row C.reductive P.selection P.coeff P.transfer

/-- Transfer-factor descent on the coefficient support. -/
def Factors : Prop := ∀ y u, P.coeff u ≠ 0 →
  P.transfer (P.selection y).val u = P.theta * P.delta u

/-- Contribution of this parameter before the relative Hasse character. -/
def reference : ℂ :=
  (tamagawaFactor (chosenChoice F P.I P.hI) : ℂ) *
    (tamagawaFactor (chosenChoice F P.B.H P.B.quasiSplit.isConnectedReductive) : ℂ)⁻¹ *
    ((Nat.card P.B.D.Out : ℂ)⁻¹ * P.theta * ∑ᶠ u, P.coeff u * P.delta u)

local notation "Z" => AdelicallyConjugateClasses (F := F) (G := C.G) x

private theorem connected : GeometricallyConnected P.I.X.hom := by
  let := P.hI.smooth
  let := P.hI.isAffineHom
  let := P.hI.connectedSpace
  exact P.I.geometricallyConnected_of_connected

/-- The rational term on each class, including the relative Hasse character. -/
def value (z : Z) : ℂ := by
  let := P.hI.smooth
  let := P.connected
  exact P.H.phase P.hi ⟨(MatchedPair.base P.h).cocycle, MatchedPair.cocycle_local C.reductive P.h⟩ z *
    P.reference

include P in
theorem finite_classes : Finite (Z) := by
  let := P.hI.smooth
  let := P.connected
  exact P.H.finite_classes P.hi

theorem sum_value (hf : P.Factors) : P.ambient = ∑ᶠ z, P.value z := by
  let := P.hI.smooth
  let := P.connected
  exact MatchedPair.rational C.reductive P.H P.selection P.coeff P.transfer P.delta P.theta hf
    P.value (fun _ => rfl)

theorem value_zero (h : P.reference = 0) (z : Z) : P.value z = 0 := by
  unfold value
  rw [h, mul_zero]

variable {J : Type w} (A : J → RationalTerm.{v} C x)

theorem value_support (hs : (Function.support fun j => (A j).reference).Finite) (z : Z) :
    (Function.support fun j => (A j).value z).Finite :=
  hs.subset fun j hj he => hj ((A j).value_zero he z)

theorem ambient_support (hf : ∀ j, (A j).Factors)
    (hs : (Function.support fun j => (A j).reference).Finite) :
    (Function.support fun j => (A j).ambient).Finite := by
  apply hs.subset
  intro j hj he
  apply hj
  change (A j).ambient = 0
  rw [(A j).sum_value (hf j)]
  exact finsum_eq_zero_of_forall_eq_zero ((A j).value_zero he)

/-- Sum over the parameters in either order with the rational classes.
One parameter suffices to deduce finiteness of the latter. -/
theorem sum_family (hf : ∀ j, (A j).Factors)
    (hs : (Function.support fun j => (A j).reference).Finite) :
    (∑ᶠ j, (A j).ambient) = ∑ᶠ z, ∑ᶠ j, (A j).value z := by
  cases isEmpty_or_nonempty J with
  | inl h => simp only [finsum_of_isEmpty, finsum_zero]
  | inr h =>
    obtain ⟨j⟩ := h
    let : Finite (Z) := (A j).finite_classes
    let := Fintype.ofFinite (Z)
    simp only [fun i => (A i).sum_value (hf i), finsum_eq_sum_of_fintype]
    exact (sum_finsum_comm Finset.univ (fun z j => (A j).value z)
      (fun z _ => value_support A hs z)).symm

end RationalTerm
end Langlands.Stabilization.Geometric.Descent.Parameter
