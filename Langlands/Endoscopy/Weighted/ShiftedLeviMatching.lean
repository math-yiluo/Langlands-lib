import Langlands.Endoscopy.Weighted.ShiftedLeviPreimage
import Langlands.Endoscopy.Weighted.ShiftedKernelCharacter
import Langlands.Endoscopy.Weighted.ShiftedMatchedPinning

/-! # A matched pinning on the preimage Levi -/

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
  {M₀ : GroupScheme (Spec (CommRingCat.of F))} {m : M₀ ⟶ G}
  {t : P.T.toGrp ⟶ M₀} (ht : t ≫ m = P.t)

/-- The pinning receives the preimage Levi through its projection to the original Levi. -/
def leviProjection (c : C ⟶ G) (m : M₀ ⟶ G) {J : Type} [Group J]
    (ad : GeometricLie.Points (SeparableClosure F) M₀ →* J) :
    GeometricLie.Points (SeparableClosure F) (subgroupIntersection c m) →* J :=
  ad.comp (GroupScheme.affinePointsTarget _ (subgroupIntersectionSnd c m)
    (CommAlgCat.of F (SeparableClosure F)))

/-- Ambient torus data and a group pinning on the preimage of the Levi.
    The endoscopic relation is imposed before restriction to the lower group. -/
structure LeviMatching where
  a : L.AmbientCoordinates P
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
  ad : GeometricLie.Points (SeparableClosure F) M₀ →* J
  U : PinnedTorus (GeometricIntegralForms.points (SeparableClosure F) (R.twisted h)) D
    (leviProjection (q ≫ δ) m ad)
  hs : U.sc = GroupScheme.affinePointsTarget _ (TorusPlacement.leviTorus h ht)
    (CommAlgCat.of F (SeparableClosure F))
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

namespace LeviMatching
attribute [instance] weil top coeff coeffAction adj act left right wl wr

variable {L P h ht} (b : L.LeviMatching P h ht)
  (f : M.group ⟶ C) (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  {j : B.n.group ⟶ M₀} (hj : j ≫ m = i) (hm : IsClosedSubgroup m) (r : L.RootConditions)

/-- Realize the chart orbit on the same upper group, now embedded into the preimage Levi. -/
def pinning : CoveringLevi.MatchedPinning (L.matchedRoots r) where
  W := b.W
  U := GeometricIntegralForms.Points F (SeparableClosure F) (P.choice h).scTorus
  V := GeometricIntegralForms.Points F (SeparableClosure F) b.R.V
  U' := Dual (Lattice F (SeparableClosure F) b.R.V)
  V' := Dual (Lattice F (SeparableClosure F) (P.choice h).scTorus)
  J := GeometricLie.Points (SeparableClosure F) (subgroupIntersection (q ≫ δ) m)
  J' := b.J
  Y' := b.Y
  L := b.J₁
  M := b.J₂
  C := GeometricIntegralForms.points (SeparableClosure F) (b.R.twisted h)
  D := (lattices b.π (b.R.twisted h)).dual continuousDual
  B := b.D
  π := leviProjection (q ≫ δ) m b.ad
  ρ := b.ρ'
  Q := AmbientCoordinates.twistedForm b.c b.phase b.R h
  t := b.U
  Z := b.Z
  S := GeometricLie.Points (SeparableClosure F) M.group
  Y := Additive (M.group.lieKernel (SeparableClosure F))
  A := GeometricLie.Points (SeparableClosure F) T₀.toGrp
  x := extend (SeparableClosure F) M.group X
  p := L.target.Z.splitting
  χ := L.target.orbit.χ
  i := b.R.leviEmbedding b.a.A h f hsq hj ht b.U b.hs hm
  ct := b.ct
  regular := b.U.relative_lc _ _ L.target.Z.splitting.inverse_lc b.U.regular

/-- The projection of the orbit embedding is the original map into the Levi. -/
theorem projection (g : GeometricLie.Points (SeparableClosure F) M.group) :
    (b.pinning f hsq hj hm r).π ((b.pinning f hsq hj hm r).i.incl g) =
      b.ad (M.group.affinePointsTarget (B.D.f ≫ j) (CommAlgCat.of F (SeparableClosure F)) g) := by
  apply congrArg b.ad
  change (g ≫ (TorusPlacement.leviLift f hsq hj).hom.hom) ≫
    (subgroupIntersectionSnd (q ≫ δ) m).hom.hom = g ≫ (B.D.f ≫ j).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, TorusPlacement.leviLift_snd]

theorem restriction : (b.pinning f hsq hj hm r).i.j.character (b.pinning f hsq hj hm r).Q
    (b.pinning f hsq hj hm r).Z.cycle = L.target.orbit.χ :=
  b.a.kernel_character f hsq b.e b.param b.c b.phase b.onto b.inflation

include hsq in
theorem weight : L.weight = (b.e.omega b.c b.phase).comp (rationalPoints.map i) :=
  b.a.weight_restrict f hsq b.e b.param b.c b.phase b.onto b.inflation

end LeviMatching
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
