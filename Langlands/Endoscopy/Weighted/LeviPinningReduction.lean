import Langlands.Endoscopy.Weighted.LeviDualQuotient
import Langlands.Endoscopy.Weighted.LeviPinningPullback
import Langlands.Endoscopy.Weighted.DerivedLieSplitting
import Langlands.Endoscopy.Weighted.LieRankOneWords
import Langlands.Endoscopy.Weighted.RestrictedMatchedPinning
import Langlands.Endoscopy.Weighted.ShiftedLeviMatching

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart.LeviMatching
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GeometricLie RationalLie Nonstandard Principal StableOrbit LieOrbitFactor LieTorusTwist
open CentralProjection LocalDuality TwistedConjugacy TorusAbelianization
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
open GeometricIntegralForms LatticeExponential LocalGalois LocalGalois.Separable CharZeroLocalField
open CoveringLevi GaloisPointComparison LeviCoverIndexProof

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 2800000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  {L : B.PinnedChart T₀} {G C H : GroupScheme (Spec (CommRingCat.of F))}
  {i : B.n.group ⟶ G} {P : B.TorusPlacement i}
  {δ : H ⟶ G} {q : C ⟶ H} {h : IsSimplyConnectedDerivedCover δ q}
  {M₀ : GroupScheme (Spec (CommRingCat.of F))} {m : M₀ ⟶ G}
  {t : P.T.toGrp ⟶ M₀} {ht : t ≫ m = P.t} (b : L.LeviMatching P h ht)

local notation "Ω" => SeparableClosure F

/-- Data identifying the given ambient pinning as the extension of a Levi
pinning, together with root groups on the dual side and rank one words
for the Lie splitting on the covering centralizer. -/
structure Reduction where
  a : AlgebraicFundamentalGroup.Choice F M₀
  R : LeviPinningSquare a (P.choice h) m
  ha : a.inclusion = CommGroupScheme.groupHom R.i.hom ≫ t
  u : PinnedTorus (GeometricIntegralForms.points Ω
    (a.scToTorus ≫ R.i.hom ≫ (𝟙 P.T - b.R.θ.hom) ≫ b.R.ad)) b.D
    (b.ad.comp (TorusAbelianization.projection Ω a))
  hs : u.sc = (ambient Ω a).sc
  hv : ∀ x, u.ad (push F Ω b.R.ad x) = b.ad (affinePointsTarget _ t (CommAlgCat.of F Ω) x)
  he : ∀ x, b.D.ad u.e (u.ad (push F Ω b.R.ad x)) = u.ad (push F Ω b.R.ad (push F Ω b.R.θ.hom x))
  pin : b.U = (R.extension b.R.θ b.R.ad b.ad u ht ha hs hv he).pinning
  roots : b.Z.DualRootGroups (post F Ω R.torus)
  c : AlgebraicFundamentalGroup.Choice F M.group
  sc : IsSimplyConnected c.derived
  I : Type
  words : L.target.Z.splitting.RankOneWords Ω I

namespace Reduction
variable {b} (A : b.Reduction)
  (f : M.group ⟶ C) (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  {j : B.n.group ⟶ M₀} (hj : j ≫ m = i) (hm : IsClosedSubgroup m) (r : L.RootConditions)

local notation "E" => A.R.extension b.R.θ b.R.ad b.ad A.u ht A.ha A.hs A.hv A.he
local notation "d₀" => (𝟙 P.T - b.R.θ.hom) ≫ b.R.ad
local notation "p" => L.target.Z.splitting
local notation "D" => L.target.Z.splitting.restrictDerived A.c A.sc A.words.coroot_mem A.words.word_mem
local notation "Q" => pairing b.c b.phase (A.a.scToTorus ≫ A.R.i.hom ≫ d₀) A.a.scPreimage_isTorus b.R.torus continuousDual

def quotient := A.R.dualQuotient (d := d₀) b.Z A.roots

theorem conjugation : (E).pinning.Conjugation := A.pin ▸ b.ct

def embedding : OrbitEmbedding L.target.orbit (E).pinning :=
  b.R.leviEmbedding b.a.A h f hsq hj ht _ rfl hm

/-- Restrict the geometric orbit embedding by the canonical map of derived covers. -/
def pull :=
  letI := LieSplitting.derivedAction (K := Ω) A.c
  letI := LieSplitting.derivedCompatible (K := Ω) A.c
  A.R.pullback ht A.ha b.R.θ b.R.ad b.ad A.u A.hs A.hv A.he A.c D rfl
    (A.embedding f hsq hj hm) (TorusPlacement.leviLift f hsq hj) rfl

/-- Move from the preimage Levi to the simply connected derived cover,
retaining the root chart and the Lie point. -/
def reduced : CoveringLevi.MatchedPinning (L.matchedRoots r) :=
  letI := LieSplitting.derivedAction (K := Ω) A.c
  letI := LieSplitting.derivedCompatible (K := Ω) A.c
  (A.pull f hsq hj hm).reduced A.quotient.comparison Q (L.matchedRoots r) (fun _ h => h)
    A.conjugation A.u.regular

def reducedWords : (A.reduced f hsq hj hm r).p.RankOneWords Ω A.I :=
  letI := LieSplitting.derivedAction (K := Ω) A.c
  letI := LieSplitting.derivedCompatible (K := Ω) A.c
  A.words.restricted D (commutator_le_projection A.c Ω A.sc)

theorem relative : (b.pinning f hsq hj hm r).relative = (A.reduced f hsq hj hm r).relative := by
  let := LieSplitting.derivedAction (K := Ω) A.c
  let := LieSplitting.derivedCompatible (K := Ω) A.c
  let k := (A.embedding f hsq hj hm).j
  let Q₁ := AmbientCoordinates.twistedForm b.c b.phase b.R h
  change (L.matchedRoots r).q.relativeConstant Q₁ b.U b.Z p (L.matchedRoots r).m.ε k = _
  rw [A.pin]
  exact (A.pull f hsq hj hm).relative A.conjugation A.u.regular A.quotient.comparison Q Q₁
    (A.R.natural Ω (d₀) b.π b.c b.phase b.R.torus) (L.matchedRoots r) (fun _ h => h)
    ((E).pinning.relative_lc _ _ (p).inverse_lc (E).pinning.regular)

theorem normalized (ref : CoveringLevi.MatchedPinning.Reference F)
    (U : (A.reduced f hsq hj hm r).Realization)
    (e : U.model.bundle = ref.realization.model.bundle) :
    (b.pinning f hsq hj hm r).relative = 1 :=
  (A.relative f hsq hj hm r).trans (ref.normalized U e)

theorem of_frobenius (test : (A.reduced f hsq hj hm r).FrobeniusTest) :
    (b.pinning f hsq hj hm r).relative = 1 :=
  (A.relative f hsq hj hm r).trans ((A.reduced f hsq hj hm r).relative_one test)

end Reduction
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart.LeviMatching
