import Langlands.Endoscopy.TransferFactor.VaryingSections
import Langlands.Endoscopy.Real.RealEllipticCompoundStatement

/-! # The ordinary torus term in the real elliptic compound pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Weil.Archimedean
open Langlands.Endoscopy.Real
open Langlands.Endoscopy.EvenOrthogonal
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Real.EllipticCohomology Langlands.Endoscopy.Real.EllipticPlanes
open Langlands.Endoscopy.Real.EllipticPairing Langlands.Endoscopy.Real.EllipticCompound

namespace Langlands.Endoscopy.TransferFactor
namespace RealCompound

abbrev q := RealWeil.toGalois.toMonoidHom

abbrev Lattice (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) :=
  cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap ℝ ℂ)).obj T)

abbrev TorusDual (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) :=
  Multiplicative (Lattice T) →* ℂˣ

abbrev Rational (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) :=
  Abelianization (affinePoints T.toGrp (CommAlgCat.of ℝ ℝ))

variable {m : ℕ} {Y : Type} [CommGroup Y] [TopologicalSpace Y]
  {T : CommGroupScheme (Spec (CommRingCat.of ℝ))}

/-- Compatibility with the individual norm-one circles of the ordinary quotient.
`J` carries their dual coordinates to the dual torus of the lifts. -/
structure IsAngularPairing (π : Y →ₜ* (Fin m → Circle)) (liftIso : Y ≃* Rational T)
    (J : EllipticDual m →* TorusDual T) (pair : TorusPairingFamily ℝ ℂ RealWeil) : Prop where
  equivariant : ∀ w t, J (ellipticAction m w t) =
    dualAct q (cocharacterLattice.galoisRepresentation ℝ ℂ T) w (J t)
  circle : ∀ (i : Fin m) (k : ℤ) (y : Y),
    pair T (fun w => J (EllipticWeil.angular (Multiplicative.ofAdd (Pi.single i k)) w)) (liftIso y) =
      Circle.toUnits (π y i) ^ k

variable {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
  {G H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (D : EndoscopicDatum L a) (C : VaryingSections.QuasiSplitChoice ℝ ℂ L G H)
  (s₀ sH : RealWeil → ComplexGL L.n)

/-- The two torus parameters give the same ambient parameter through the χ-embeddings,
allowing a change of representative of the second by a dual torus coboundary. -/
def Matches (φG φH : RealWeil → TorusDual C.torus) : Prop :=
  let ρX := characterLattice.galoisRepresentation ℝ ℂ C.torus
  let ρY := cocharacterLattice.galoisRepresentation ℝ ℂ C.torus
  ∀ cG cH,
    IsChiEmbedding L.group C.rootDatum C.base ρX ρY q C.weilChi C.dualTorus C.rootHom
      s₀ cG →
    IsChiEmbedding D.group C.rootDatumH C.baseH ρX ρY q C.weilChi C.dualTorus C.rootHomH
      sH cH →
    ∃ t, ∀ w, C.dualTorus (φG w) * cG w =
      C.dualTorus (φH w * (dualAct q ρY w t * t⁻¹)) * cH w

def HasValue (pair : TorusPairingFamily ℝ ℂ RealWeil) (v : ℂˣ) : Prop :=
  IsDeltaIIITwoValue D C.rootDatum C.base C.rootDatumH C.baseH
    (characterLattice.galoisRepresentation ℝ ℂ C.torus)
    (cocharacterLattice.galoisRepresentation ℝ ℂ C.torus) q (pair C.torus)
    (Abelianization.of C.image) C.weilChi C.dualTorus C.rootHom C.rootHomH s₀ sH v

def ordinary (pair : TorusPairingFamily ℝ ℂ RealWeil) : ℂˣ :=
  deltaIIITwo D C.rootDatum C.base C.rootDatumH C.baseH
    (characterLattice.galoisRepresentation ℝ ℂ C.torus)
    (cocharacterLattice.galoisRepresentation ℝ ℂ C.torus) q (pair C.torus)
    (Abelianization.of C.image) C.weilChi C.dualTorus C.rootHom C.rootHomH s₀ sH

/-- Evaluation for an arbitrary compatible cycle and for a geometric signed Weyl lift. -/
def Agrees {π : Y →ₜ* (Fin m → Circle)} (e : Dual π ≃* (Lifted π →ₜ* ℂˣ))
    (r : PairSigns m) (b : Half m → ℕ) (τ : Y →ₜ* ℂˣ) (x : compatible π) (v : ℂˣ) : Prop :=
  (∃! z : PairSigns m, classOf m x.val.1 = comparison m (z, π x.val.2) ∧
    deltaIII e r b τ x * v = signLabel m z r) ∧
  ∀ {d : ℝˣ} {s t : PairSigns m} {a : Chart d s} {f : Chart d t}
    (E : ComplexChart a) (F : ComplexChart f) (w : SignedOrder m)
    {n : full m (complexUnit d)}, (∃ c, n = E.lift w * E.rotate c) →
    ∀ {u : CompactElliptic m}, E.Represents F (E.transition F * n) u x.val.1 →
    deltaIII e r b τ x * v = signLabel m (w.pullSigns t / s) r

end RealCompound

open RealCompound in
/-- The LS torus term cancels the angular and lift characters of the real compound
pairing on matching parameters, leaving the geometric sign. -/
def RealCompoundComparisonStatement : Prop :=
  ∀ {L : TwistedMatrixLGroup RealWeil} {a : RealWeil → ComplexGL L.n}
    {G H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (D : EndoscopicDatum L a) (C : VaryingSections.QuasiSplitChoice ℝ ℂ L G H)
    (s₀ sH : RealWeil → ComplexGL L.n)
    (pair : TorusPairingFamily ℝ ℂ RealWeil), (∃ v, HasValue D C s₀ sH pair v) →
    ∀ {m : ℕ} {Y : Type} [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
      (π : Y →ₜ* (Fin m → Circle)) (liftIso : Y ≃* Rational C.torus)
      (J : EllipticDual m →* TorusDual C.torus), IsAngularPairing π liftIso J pair →
    ∀ (r : PairSigns m) (b : Half m → ℕ), b none = 0 →
    ∀ (φH : RealWeil → TorusDual C.torus),
    IsDualCocycle q (cocharacterLattice.galoisRepresentation ℝ ℂ C.torus) φH →
    Matches D C s₀ sH (fun w => J (ellipticSection b w).left) φH →
    ∀ (τ : Y →ₜ* ℂˣ), (∀ y, τ y = pair C.torus φH (liftIso y)) →
    ∀ (P : Pairing m), Normalized P →
    ∀ (e : Dual π ≃* (Lifted π →ₜ* ℂˣ)), (∀ d, e (project π d) = EllipticCompound.restrict π P d) →
    ∀ (x : compatible π), liftIso x.val.2 = Abelianization.of C.image →
      (∀ v, HasValue D C s₀ sH pair v → v = ordinary D C s₀ sH pair) ∧
      Agrees e r b τ x (ordinary D C s₀ sH pair)

end Langlands.Endoscopy.TransferFactor
