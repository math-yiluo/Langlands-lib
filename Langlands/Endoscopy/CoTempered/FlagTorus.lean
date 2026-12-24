import Langlands.Endoscopy.CoTempered.FlagRanks
import Langlands.Endoscopy.CoTempered.FlagWeights
import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.GroupScheme.Rational.ParabolicGalleryAvoidingProof

/-! # Actual flag parabolics with one fixed Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open BlockOrders

universe u
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k}
  {s t : Fin N → ℤ} {ρ : MatrixRepresentation G (Fin N)}

/-- The diagonal split component and the cocharacters scaling the
blocks. A repeated signed label has the same torus weight. -/
structure FlagTorus (a : A.toGrp ⟶ M) (j : M ⟶ G) (labels : Fin N → Coordinate b k)
    (ρ : MatrixRepresentation G (Fin N)) where
  split : IsSplitComponent a
  central : (torusCentralizer (a ≫ j)).IsRepresentedBy j
  f : A ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin N))
  diag : (a ≫ j) ≫ ρ = CommGroupScheme.groupHom f ≫
    GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)
  axis : Index b k → cocharacterLattice A
  pairs : ∀ i d, latticePairing A (matrixWeight f i) (axis d) = Valuations.coefficient (labels i) d
  same : ∀ i h, labels i = labels h → matrixWeight f i = matrixWeight f h

namespace FlagTorus

variable (B : FlagTorus a j labels ρ) (hG : IsConnectedReductive G) (R : FlagRanks labels s)

omit [IsAffineHom G.X.hom] in
include hG in
/-- One supplied rational parabolic and Levi already give the required
representation of the full centralizer of the split component. -/
theorem central_of_levi {p : P ⟶ G} {l : M ⟶ P}
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l) (ha : IsSplitComponent a) :
    (torusCentralizer (a ≫ l ≫ p)).IsRepresentedBy (l ≫ p) := by
  have h : IsRationalParabolicWithLevi (l ≫ p) (SubgroupFunctor.range p) :=
    ⟨P, p, l, hp, hl, rfl, rfl⟩
  have := (hl.isClosedSubgroup.comp hp.isClosedSubgroup).mono
  exact ⟨Over.mono_of_mono_left _,
    (RationalCocharacter.torusCentralizer_eq_range_of_isRationalParabolicWithLevi hG ha h).symm⟩

/-- Integral linear combination of the block dilations for this order. -/
def direction : cocharacterLattice A := ∑ d, R.values d • B.axis d

omit [IsAffineHom G.X.hom] in
theorem direction_pair (i : Fin N) :
    latticePairing A (matrixWeight B.f i) (B.direction R) = -s i := by
  unfold direction
  simp only [map_sum, map_zsmul, B.pairs, zsmul_eq_mul, Int.cast_id, R.weight]

variable [Mono ρ.hom.hom]

theorem generic : IsGenericCocharacter (a ≫ j) (B.direction R) := by
  intro α hα
  obtain ⟨i, h, rfl⟩ := exists_weight_difference B.f (a ≫ j)
    B.split.1.isSplitSubtorus.1 ρ B.diag hα
  rw [map_sub, LinearMap.sub_apply, direction_pair, direction_pair, sub_ne_zero, Ne, neg_inj]
  intro eq
  exact (mem_relativeRoots.mp hα).1 (sub_eq_zero.mpr (B.same i h (R.separates i h eq)))

include hG in
theorem centralizer :
    (Dynamic.centralizer (CommGroupScheme.groupHom (B.direction R) ≫ a ≫ j)).IsRepresentedBy j := by
  have := hG.smooth
  have := hG.connectedSpace
  rw [B.split.1.isSplitSubtorus.1.dynamicCentralizer_eq_torusCentralizer _ _ (B.generic R)]
  exact B.central

/-- A parabolic and a rational Levi inclusion with prescribed ambient
composite, for each of the integral orders. -/
def model : FixedLeviParabolicModel j (CommGroupScheme.groupHom (B.direction R) ≫ a ≫ j) :=
  fixedLeviParabolicModel hG _ (B.centralizer hG R)

local notation "D₀" => B.model hG R

theorem realizes : SubgroupFunctor.range (D₀).p = Dynamic.parabolic
    (CommGroupScheme.groupHom (B.direction R) ≫ a ≫ (D₀).l ≫ (D₀).p) := by
  rw [(D₀).comp]
  exact (D₀).parabolic_rep.2

def order : FlagOrder (D₀).p (D₀).l a B.f s :=
  FlagOrder.ofAffine _ _ (B.direction R) (B.realizes hG R) 0 1 zero_lt_one
    (fun i => by rw [one_mul, zero_sub, direction_pair])

def presentation : ParabolicRootPresentation (D₀).p (D₀).l a :=
  Classical.choice (parabolicRootPresentationExistence F G hG _ M A (D₀).p (D₀).l a
    (D₀).parabolic (D₀).levi B.split)

theorem common (S : FlagRanks labels t) :
    (D₀).l ≫ (D₀).p = (B.model hG S).l ≫ (B.model hG S).p :=
  (D₀).comp.trans (B.model hG S).comp.symm

theorem diagonal : (a ≫ (D₀).l ≫ (D₀).p) ≫ ρ = CommGroupScheme.groupHom B.f ≫
    GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F) := by
  rw [(D₀).comp]
  exact B.diag

section Pullback

variable {M' P' : GroupScheme (Spec (CommRingCat.of F))} {p' : P' ⟶ G} {l' : M' ⟶ P'}

/-- A root presentation of any flag pulled back by a representative and
reparametrized by a Levi isomorphism. For the source split component no
compatibility with the target's choice of split component is required. -/
def pullbackPresentation (ha : IsSplitComponent a) (hp : IsParabolicSubgroup p')
    (hl : IsRationalLeviSubgroup l') (g : rationalPoints G) (i : M ≅ M') :
    ParabolicRootPresentation (p' ≫ (G.innerIso g).inv) (i.hom ≫ l') a :=
  Classical.choice (parabolicRootPresentationExistence F G hG P' M A _ _ a
    (hp.comp_iso (G.innerIso g).symm) (hl.iso_comp i) ha)

end Pullback
end FlagTorus
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
