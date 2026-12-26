import Langlands.Endoscopy.Weighted.GeometricTorusPairing
import Langlands.Endoscopy.Weighted.ShiftedTorusSquare

/-! # Adjointness for the two inclusions of the shifted stabilizer complex -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.TorusPlacement
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof TorusAbelianization CocharacterComplex
open GeometricIntegralForms LatticeExponential groupCohomology _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : LieOrbitFactor (GeometricLie.Points K p.group) (extend K p.group X)
    (GeometricLie.Points K T.toGrp)}
  (P : B.TorusPlacement i) (A : UpperTorus T d)
  {W N : Type} [Group W] [CommGroup N] [MulDistribMulAction W N]
  {π : W →* (K ≃ₐ[F] K)} (c : Coefficients π N)
  (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
  {reg : (W → Dual (Lattice F K P.S)) → Prop}

/-- Evaluate the stabilizer pairing in the coordinates of the two geometric tori. -/
def stabilizerPairing (reg : (W → Dual (Lattice F K P.S)) → Prop) :
    (B.stabilizerComplex d).Pairing ((lattices π (P.differential A)).dual reg) :=
  (pairing c phase (P.differential A) A.torus P.lowerMaximal.1 reg).alongLeft (P.coordinates A)

section Ambient
variable {C D : GroupScheme (Spec (CommRingCat.of F))} {δ : D ⟶ G} {q : C ⟶ D}
  (h : IsSimplyConnectedDerivedCover δ q) (f : p.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  {regA : (W → Dual (Lattice F K P.T)) → Prop}
  {Y Z : Type} [CommGroup Y] [CommGroup Z] {Dₐ : TorusComplex W Y Z}
  (m : Dₐ.Map ((lattices π (P.choice h).scToTorus).dual regA))
  (hr : ∀ z, regA z → reg (dualMap (post F K (Additive.ofMul P.intoTorus : P.S ⟶ P.T)) ∘ z))

/-- Allow the ambient dual variable to be given in any compatible coordinates. -/
def ambientPairing : (ambientComplex K (P.choice h)).Pairing Dₐ :=
  (pairing c phase (P.choice h).scToTorus (P.choice h).scPreimage_isTorus
    P.maximal.1 regA).alongRight m

/-- The ambient inclusion and dual restriction are adjoint. -/
theorem ambient_natural : TorusComplex.Natural (P.inclusion d h f hsq).val.p
    (m.followedBy ((latticeMap π (P.square A h f hsq)).dual (reg := reg) (reg' := regA) hr))
    (P.stabilizerPairing A c phase reg) (P.ambientPairing c phase h m) := by
  intro x y hx hy
  have hn := pairing_natural c phase A.torus P.lowerMaximal.1 (P.square A h f hsq)
    (P.choice h).scPreimage_isTorus P.maximal.1 (reg := reg) (reg' := regA) hr
  refine (hn _ _ ((P.coordinates A).cycle hx) (m.cycle hy)).trans ?_
  exact congrArg (fun v => (P.ambientPairing c phase h m).pair v y)
    (P.inclusion_push A h f hsq x).symm

end Ambient

section Twisted
variable {U V : CommGroupScheme (Spec (CommRingCat.of F))} {j : T ⟶ U} {b : U ⟶ V}
  (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp) (hj : j ≫ b = 0)
  (regT : (W → Dual (Lattice F K V)) → Prop) (hr : reg 1)

/-- The twisted square uses the trivial map on the lower torus. -/
theorem twisted_natural : TorusComplex.Natural
    ((B.abelianLift d).toTwisted (kernelPoints K hj) (fun _ hz => hz))
    (AbelianLift.fromTwisted ((lattices π b).dual regT) ((lattices π (P.differential A)).dual reg)
      (dualMap (post F K j)) ((kernelLattice π hj).eqv regT)
      ((kernelLattice π hj).trivial_d regT) hr)
    (P.stabilizerPairing A c phase reg) (pairing c phase b hU hV regT) := by
  have sq : P.differential A ≫ (0 : P.S ⟶ V) = j ≫ b := by rw [hj, comp_zero]
  have hz (z : W → Dual (Lattice F K V)) : dualMap (post F K (0 : P.S ⟶ V)) ∘ z = 1 :=
    funext fun w => dual_zero (z w)
  have hr' (z) (_ : regT z) : reg (dualMap (post F K (0 : P.S ⟶ V)) ∘ z) := by
    rw [hz]; exact hr
  have hn := pairing_natural c phase A.torus P.lowerMaximal.1 sq hU hV
    (reg := reg) (reg' := regT) hr'
  intro x y hx hy
  have e := hn _ _ ((P.coordinates A).cycle hx) hy
  have h₀ : ((latticeMap π sq).dual (reg := reg) (reg' := regT) hr').push y =
      (AbelianLift.fromTwisted ((lattices π b).dual regT) ((lattices π (P.differential A)).dual reg)
        (dualMap (post F K j)) ((kernelLattice π hj).eqv regT)
        ((kernelLattice π hj).trivial_d regT) hr).push y :=
    Prod.ext (hz y.1) rfl
  have h₁ : (GeometricIntegralForms.pointMap K sq).push ((P.coordinates A).push x) =
      ((B.abelianLift d).toTwisted (kernelPoints K hj) (fun _ h => h)).push x :=
    Prod.ext rfl (comp_groupHom_zero ((P.coordinates A).f₁ x.2))
  rw [h₀, h₁] at e
  exact e

end Twisted
end Langlands.Endoscopy.Weighted.ShiftedClass.TorusPlacement
