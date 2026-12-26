import Langlands.Endoscopy.Weighted.ShiftedPinnedCharacter
import Langlands.Endoscopy.Weighted.CoveringLevi.MatchedExpansion

/-! # Matched pinnings on one shifted Lie chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open CentralProjection LocalDuality TwistedConjugacy Multiplicative TorusAbelianization
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open GeometricIntegralForms LatticeExponential CocharacterComplex TorusLogCup Tate
open groupCohomology ClassFieldTheory.Local GaloisCohomology.Local
open LocalGalois LocalGalois.Separable CharZeroLocalField CoveringLevi

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G C H : GroupScheme (Spec (CommRingCat.of F))}
  {i : B.n.group ⟶ G} (P : B.TorusPlacement i)
  {δ : H ⟶ G} {q : C ⟶ H} (h : IsSimplyConnectedDerivedCover δ q)

/-- The prime and root character conditions on the common pinned chart. -/
structure RootConditions where
  odd : 2 < residueChar F
  n : ℕ
  order : ¬residueChar F ∣ n
  torsion : L.target.m.ε ^ n = 1
  asymmetric : ∀ i, ¬L.target.R.Symmetric i → ∀ z, z ≠ 0 → L.target.q.χ i z = 1
  tame : ∀ i, TameRootCharacter (L.target.q.χ i)

/-- The same torus, parameter, splitting field and transfer roots on both sides. -/
def matchedRoots (r : L.RootConditions) : CoveringLevi.MatchedRoots F where
  D := L.target.D
  D' := L.target.D'
  E := M.datum
  A := L.target.A
  B := L.target.B
  H := L.target.H
  G := L.target.G
  T := L.target.T
  P := L.target.P
  C := L.target.C
  K := L.target.L
  S := L.target.S
  R := L.target.R
  m := L.target.m
  q := L.target.q
  h := L.target.h
  c := L.target.c
  odd := r.odd
  n := r.n
  order := r.order
  torsion := r.torsion
  roots := L.target.J.restriction
  asymmetric := r.asymmetric
  tame := r.tame

/-- A pair of tori and their parameters for a single twist over this chart. -/
structure Matching where
  a : L.AmbientCoordinates P
  f : M.group ⟶ C
  square : f ≫ q ≫ δ = B.D.f ≫ i
  R : P.Twist
  W : Type
  [weil : Group W]
  [top : TopologicalSpace W]
  π : W →* (SeparableClosure F ≃ₐ[F] SeparableClosure F)
  onto : Function.Surjective ((AlgEquiv.restrictNormalHom L.target.L).comp π)
  N : Type
  [coeff : CommGroup N]
  [coeffAction : MulDistribMulAction W N]
  c : Coefficients π N
  phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ
  inflation : InflationInvariant ((AlgEquiv.restrictNormalHom L.target.L).comp π) (c.finite L.target.L)
    (finiteInvariant F L.target.L (SeparableClosure F)) phase
  J : Type
  Y : Type
  [adj : Group J]
  [act : MulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) Y]
  D : TwistedSpace J Y
  ρ : GeometricLie.Points (SeparableClosure F) C →* J
  U : PinnedTorus (GeometricIntegralForms.points (SeparableClosure F) (R.twisted h)) D ρ
  hs : U.sc = (ambient (SeparableClosure F) (P.choice h)).sc
  ct : U.Conjugation
  J₁ : Type
  J₂ : Type
  [left : Group J₁]
  [right : Group J₂]
  [wl : MulDistribMulAction W J₁]
  [wr : MulDistribMulAction W J₂]
  ρ' : J₁ →* J₂
  Z : WeilTorus ((lattices π (R.twisted h)).dual continuousDual) ρ'
  e : R.Relation h Z
  param : ∀ y, e.s (ofAdd (a.l y)) = (L.target.q.s y).toMul

namespace Matching
attribute [instance] weil top coeff coeffAction adj act left right wl wr

variable {L P h} (m : L.Matching P h) (r : L.RootConditions)

/-- The matched pinning uses exactly the orbit of the chart. -/
def pinning : CoveringLevi.MatchedPinning (L.matchedRoots r) where
  W := m.W
  U := GeometricIntegralForms.Points F (SeparableClosure F) (P.choice h).scTorus
  V := GeometricIntegralForms.Points F (SeparableClosure F) m.R.V
  U' := Dual (Lattice F (SeparableClosure F) m.R.V)
  V' := Dual (Lattice F (SeparableClosure F) (P.choice h).scTorus)
  J := GeometricLie.Points (SeparableClosure F) C
  J' := m.J
  Y' := m.Y
  L := m.J₁
  M := m.J₂
  C := GeometricIntegralForms.points (SeparableClosure F) (m.R.twisted h)
  D := (lattices m.π (m.R.twisted h)).dual continuousDual
  B := m.D
  π := m.ρ
  ρ := m.ρ'
  Q := pairing m.c m.phase (m.R.twisted h) (P.choice h).scPreimage_isTorus m.R.torus continuousDual
  t := m.U
  Z := m.Z
  S := GeometricLie.Points (SeparableClosure F) M.group
  Y := Additive (M.group.lieKernel (SeparableClosure F))
  A := GeometricLie.Points (SeparableClosure F) T₀.toGrp
  x := extend (SeparableClosure F) M.group X
  p := L.target.Z.splitting
  χ := L.target.orbit.χ
  i := m.R.embedding m.a.A h m.f m.square m.U m.hs
  ct := m.ct
  regular := m.U.relative_lc _ _ L.target.Z.splitting.inverse_lc m.U.regular

/-- No change of transporter or base point is needed on the single chart. -/
def transport : LieOrbitFactor.Transport (m.pinning r).orbit L.target.orbit where
  group := MonoidHom.id _
  point := id
  rational _ _ := rfl
  fixed _ _ := rfl
  action _ _ := rfl
  origin := rfl

/-- Character diagram in the exact coordinates of `pinning`. -/
def characters : OrbitExpansion.CharacterDiagram (m.pinning r).i
    (ambient (SeparableClosure F) (P.choice h)) (B.abelianLift L.target.orbit) (rationalPoints.map i)
    (m.pinning r).Q (P.ambientPairing m.c m.phase h (regA := continuousDual) (identityMap _))
    (P.stabilizerPairing m.a.A m.c m.phase continuousDual) (m.pinning r).Z (m.e.omega m.c m.phase) :=
  m.a.diagram m.f m.square m.e m.param m.c m.phase m.U m.hs m.onto m.inflation

private def sourceTorus (L : B.PinnedChart T₀) :
    OrbitTorus F (SeparableClosure F) (GeometricLie.Points (SeparableClosure F) T₀.toGrp) T₀ where
  torus := L.target.Z.torus
  points := MulEquiv.refl _
  action _ _ := rfl

private theorem source_pairing (L : B.PinnedChart T₀) :
    (sourceTorus L).pairing = descendedTate F (SeparableClosure F) T₀ L.target.Z.torus := by
  apply MonoidHom.ext
  intro s
  apply MonoidHom.ext
  intro x
  obtain ⟨_, z, hz, rfl⟩ := x
  rfl

private theorem image_id (L : B.PinnedChart T₀) (x : Lattice F (SeparableClosure F) T₀) :
    L.target.dual.val (ofAdd x) =
      L.target.T.dualPoint L.target.q.s (ofAdd (L.target.image (𝟙 T₀) x)) := by
  rw [← L.target.dual_apply]
  unfold CoveringLevi.PinnedLieTarget.image
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun y => L.target.dual.val (ofAdd y)) (post_id x).symm

/-- Transport of the character uses the identity on the upper torus and
    the same projection as the comparison of the two complex pairings. -/
def characterTransport : L.target.CharacterTransport (m.pinning r) (m.transport r) where
  T := T₀
  source := sourceTorus L
  f := 𝟙 T₀
  realizes := by
    intro b
    change L.target.orbit.e b ≫ 𝟙 _ = L.target.orbit.e b
    exact Category.comp_id _
  act := KernelMap.action m.π T₀
  fixed := KernelMap.fixed L.target.Z.coord.split m.onto
  proj := dualMap (post F (SeparableClosure F) (P.intoPreimage m.a.A h m.f m.square))
  eqv := (kernelLattice m.π (m.R.killed m.a.A h m.f m.square)).eqv continuousDual
  killed := (kernelLattice m.π (m.R.killed m.a.A h m.f m.square)).trivial_d continuousDual
  natural := by
    erw [source_pairing L]
    exact pairing_kernel m.c m.phase (P.choice h).scPreimage_isTorus m.R.torus
      (m.R.killed m.a.A h m.f m.square) continuousDual L.target.Z.coord.split m.onto
      m.inflation L.target.Z.torus
  parameter x :=
    (DFunLike.congr_fun (m.a.projected m.f m.square m.e m.param).symm (ofAdd x)).trans
      (image_id L x)

end Matching
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
