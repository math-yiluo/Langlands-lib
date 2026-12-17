import Langlands.Endoscopy.Weighted.LeviCenterProduct

/-! # The three quotient maps in the barred projection -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

/-- A surjection `P/N → Q/K` presented by a map of ambient groups.
The final clause is surjectivity expressed on representatives. -/
def OntoCenterQuotient {T U : Type*} [CommGroup T] [CommGroup U] (f : T →* U)
    (P N : Subgroup T) (Q K : Subgroup U) : Prop :=
  N ≤ P ∧ K ≤ Q ∧ P ≤ Q.comap f ∧ N ≤ K.comap f ∧
    ∀ y ∈ Q, ∃ x ∈ P, (f x)⁻¹ * y ∈ K

/-- Centre data at the two stages of the projection. `F` is the simultaneous fixed
centre of the twisted Levi and the other groups are the barred fixed centres. -/
structure BarredProjection (D K B : BasedDatum.{0,0,0}) where
  i : K.Y →+ D.Y
  j : B.Y →+ K.Y
  F : Subgroup (DualTorus D)
  R : Subgroup (DualTorus K)
  L : Subgroup (DualTorus K)
  Rad : Subgroup (DualTorus B)
  Lad : Subgroup (DualTorus B)
  kernel : IsTorusKernel D F
  levi : IsLeviCenterPair K R L
  leviAd : IsLeviCenterPair B Rad Lad
  restrictR : (torusDirections K R).map (restrictDirections (D := K) (B := B) j) =
    torusDirections B Rad
  restrictL : (torusDirections K L).map (restrictDirections (D := K) (B := B) j) =
    torusDirections B Lad

namespace BarredProjection
variable {D K B : BasedDatum.{0,0,0}} (P : BarredProjection D K B)

def τ : DualTorus D →* DualTorus K := dualProjection P.i

def adjoint : DualTorus K →* DualTorus B := dualProjection P.j

def τad : DualTorus D →* DualTorus B := dualProjection (P.i.comp P.j)

/-- The sum of real spaces in the first row of (14), expressed dually. -/
def Spans : Prop :=
  torusDirections K P.R =
    (torusDirections D P.F).map (restrictDirections (D := D) (B := K) P.i) ⊔ torusDirections K P.L

/-- The three surjections of (15). -/
def Surjections : Prop :=
  OntoCenterQuotient P.τ (dualNeutral D P.F) ⊥ (dualNeutral K P.R) (dualNeutral K P.L) ∧
  OntoCenterQuotient P.adjoint (dualNeutral K P.R) (dualNeutral K P.L)
    (dualNeutral B P.Rad) (dualNeutral B P.Lad) ∧
  OntoCenterQuotient (MonoidHom.id _) (dualNeutral B P.Rad) (dualNeutral B P.Lad) P.Rad P.Lad

end BarredProjection

/-- Surjectivity in (15), the corresponding product of full fixed centres, and
the product using the full source translations when they map into the target. -/
def BarredProjectionStatement (D K B : BasedDatum.{0,0,0}) : Prop :=
  ∀ P : BarredProjection D K B, P.Spans → P.Surjections ∧
    P.Rad = P.Lad ⊔ (dualNeutral D P.F).map P.τad ∧
    (P.F ≤ P.Rad.comap P.τad → P.Rad = P.Lad ⊔ P.F.map P.τad)

end Langlands.Endoscopy.Weighted
