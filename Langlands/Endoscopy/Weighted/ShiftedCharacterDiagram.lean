import Langlands.Endoscopy.Weighted.ShiftedTwistedTorus
import Langlands.Endoscopy.Weighted.OrbitExpansion
import Langlands.Endoscopy.Weighted.AmbientTorusCharacter

/-! # The character diagram of a shifted torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof TorusAbelianization CocharacterComplex TwistedConjugacy
open GeometricIntegralForms LatticeExponential Multiplicative _root_.CategoryTheory.Limits
open GroupScheme.TorusPointsTensorGalois groupCohomology TorusLogCup Tate
open ClassFieldTheory.Local GaloisCohomology.Local
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace ShiftedClass.TorusPlacement.Twist
variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : LieOrbitFactor (GeometricLie.Points K p.group) (extend K p.group X)
    (GeometricLie.Points K T.toGrp)}
  {P : B.TorusPlacement i} (A : UpperTorus T d)
  {C D : GroupScheme (Spec (CommRingCat.of F))} {δ : D ⟶ G} {q : C ⟶ D}
  (h : IsSimplyConnectedDerivedCover δ q) (f : p.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  (R : P.Twist)
  {W L M : Type} [Group W] [TopologicalSpace W] [Group L] [Group M]
  [MulDistribMulAction W L] [MulDistribMulAction W M]
  {ρ' : L →* M} {π : W →* (K ≃ₐ[F] K)}
  (Z : WeilTorus ((lattices π (R.twisted h)).dual continuousDual) ρ')

/-- The endoscopic relation in ambient torus coordinates, before restriction. -/
structure Relation where
  α : W → Dual (Lattice F K P.T)
  hy : ((lattices π (P.choice h).scToTorus).dual continuousDual).IsCycle (α, 1)
  s : Dual (Lattice F K P.T)
  t : W → Dual (Lattice F K P.T)
  relation : ∀ w, s = α w * (t w * (dualTwist K R.θ (t w))⁻¹) *
    KernelMap.action π P.T w s
  adjoint : dualMap (post F K (P.choice h).scToTorus) s = Z.s

variable {h R Z} (e : R.Relation h Z)
  {N : Type} [CommGroup N] [MulDistribMulAction W N]
  (c : Coefficients π N) (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {E : Type} [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
  [FiniteDimensional F E] [IsGalois F E]

namespace Relation

/-- Evaluate the ambient parameter on the abelianization of rational points. -/
def omega : rationalPoints G →* ℂˣ :=
  let _ : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  character K (P.choice h) (P.ambientPairing c phase h (identityMap _)) e.hy

variable {J Y : Type} [Group J] [MulAction (K ≃ₐ[F] K) Y] {H : TwistedSpace J Y}
  {ρ : GeometricLie.Points K C →* J}
  (U : PinnedTorus (GeometricIntegralForms.points K (R.twisted h)) H ρ)
  (hs : U.sc = (ambient K (P.choice h)).sc)
  (hE : IsSplitTorus (baseChanged F E T).toGrp)
  (onto : Function.Surjective ((AlgEquiv.restrictNormalHom E).comp π))
  (I : InflationInvariant ((AlgEquiv.restrictNormalHom E).comp π) (c.finite E)
    (finiteInvariant F E K) phase)
  (hχ : ∀ a : fixedDual (torusAction F K T),
    a.val = dualMap (post F K (P.intoPreimage A h f hsq)) Z.s →
      d.χ = descendedTate F K T A.torus a)

/-- Construct all three adjointness squares from a single geometric covering square. -/
def diagram : OrbitExpansion.CharacterDiagram (R.embedding A h f hsq U hs)
    (ambient K (P.choice h)) (B.abelianLift d) (rationalPoints.map i)
    (pairing c phase (R.twisted h) (P.choice h).scPreimage_isTorus R.torus continuousDual)
    (P.ambientPairing c phase h (regA := continuousDual) (identityMap _))
    (P.stabilizerPairing A c phase continuousDual)
    Z (e.omega c phase) where
  inc := (P.inclusion d h f hsq).val
  q := restriction (P := P) A h f hsq π
  ambient := P.ambient_natural A c phase h f hsq (identityMap _) (continuousDual_map _)
  lc := fun _ hz => hz
  r := dualMap (post F K (P.intoPreimage A h f hsq))
  eqv := (kernelLattice π (R.killed A h f hsq)).eqv continuousDual
  killed := (kernelLattice π (R.killed A h f hsq)).trivial_d continuousDual
  regular := continuousDual_one
  twisted := P.twisted_natural A c phase (P.choice h).scPreimage_isTorus R.torus
    (R.killed A h f hsq) continuousDual continuousDual_one
  fixedDual := LocalDuality.fixedDual (torusAction F K T)
  fixed := KernelMap.fixed hE onto
  β := descendedTate F K T A.torus
  lie := pairing_kernel c phase (P.choice h).scPreimage_isTorus R.torus
    (R.killed A h f hsq) continuousDual hE onto I A.torus
  α := e.α
  parameter := by
    have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
    exact (hasParameter_iff K (P.choice h) _ e.hy _).mpr rfl
  s := e.s
  θ := dualTwist K R.θ
  projection := R.invariant A h f hsq π
  t := e.t
  twist := fun w => KernelMap.action π P.T w e.s
  relation := e.relation
  weyl := fun w => (restriction (P := P) A h f hsq π).eq₀ w e.s
  adjoint := ((restriction (P := P) A h f hsq π).comm e.s).symm.trans
    (congrArg (dualMap (post F K (P.intoPreimage A h f hsq))) e.adjoint)
  lie_character := hχ

end Relation
end ShiftedClass.TorusPlacement.Twist
end Langlands.Endoscopy.Weighted
