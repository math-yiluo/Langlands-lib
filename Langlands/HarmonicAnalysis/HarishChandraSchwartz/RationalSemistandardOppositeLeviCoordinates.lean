import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakJacquetCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylOrbits
import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints

/-! # Levi points and character coordinates for opposite presentations -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean modelAffine modelTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p q : SemistandardSpectralIndex i}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- Negating the presenting cocharacter gives the dynamic inverse
cocharacter of the original presentation. -/
theorem CocharacterPresentation.oppositePresentation_hom (r : CocharacterPresentation hG q) :
    r.oppositePresentation.hom = Dynamic.inverseCocharacter r.hom :=
  WavePacketPairing.groupHom_neg_cocharacter_comp r

/-- The two semistandard indices have the same all-test Levi. -/
theorem CocharacterPresentation.oppositeIndex_levi_functor_eq (r : CocharacterPresentation hG q) :
    r.oppositeIndex.levi = q.levi := by
  rw [← r.oppositePresentation.levi_eq, r.oppositePresentation_hom,
    Dynamic.centralizer_inverseCocharacter, r.levi_eq]

variable (m : LeviModel q) (h : p.levi = q.levi)

/-- A model of either presentation of the same Levi represents the other
presentation using the same closed inclusion. -/
def LeviModel.reindex : LeviModel p where
  scheme := m.scheme
  inclusion := m.inclusion
  represents := h.symm ▸ m.represents
  closed := m.closed
  reductive := m.reductive

set_option hygiene false in
local notation "e" => subgroupCongrContinuous (congrArg SubgroupFunctor.rationalPointSubgroup h)
set_option hygiene false in
local notation "norms" => fun c => (rationalNormCharacters m.scheme c).toMul
set_option hygiene false in
local notation "cp" => unitaryUnramifiedCharactersHomeomorph (m.reindex h).pointHomeomorph norms
set_option hygiene false in
local notation "cq" => unitaryUnramifiedCharactersHomeomorph m.pointHomeomorph norms

/-- Reindex the character group via its common representing model. -/
def LeviModel.unitaryCharacterReindex :
    unitaryUnramifiedCharacters (m.reindex h).normCharacters ≃ₜ*
      unitaryUnramifiedCharacters m.normCharacters :=
  (cp).symm.trans (cq)

/-- The reindexing keeps the circle coordinate of every character. -/
theorem LeviModel.unitaryCoordinates_unitaryCharacterReindex
    (z : unitaryUnramifiedCharacters (m.reindex h).normCharacters) :
    m.unitaryCoordinates (m.unitaryCharacterReindex h z) = (m.reindex h).unitaryCoordinates z := by
  let c := rationalCanonicalUnitaryUnramifiedCharacterCoordinates m.scheme m.reductive
  change c ((cq).symm ((cq) ((cp).symm z))) = c ((cp).symm z)
  exact congrArg c ((cq).symm_apply_apply ((cp).symm z))

/-- The two literal characters evaluate equally at corresponding Levi
points. -/
theorem LeviModel.unitaryCharacterReindex_eval
    (z : unitaryUnramifiedCharacters (m.reindex h).normCharacters) (x : levi p) :
    (m.unitaryCharacterReindex h z).val ((e) x) = z.val x := by
  let w := (cp).symm z
  have hx : m.pointHomeomorph.symm ((e) x) = (m.reindex h).pointHomeomorph.symm x := by
    apply m.pointHomeomorph.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Subtype.ext
    have hh := congrArg Subtype.val
      ((m.reindex h).pointHomeomorph.apply_symm_apply x)
    rw [(m.reindex h).pointHomeomorph_coe] at hh
    change (x : rationalPoints G) = rationalPoints.map m.inclusion ((m.reindex h).pointHomeomorph.symm x)
    exact hh.symm
  change w.val (m.pointHomeomorph.symm ((e) x)) = z.val x
  rw [hx]
  exact congrArg (fun u : unitaryUnramifiedCharacters (m.reindex h).normCharacters => u.val x)
    ((cp).apply_symm_apply z)

namespace WeylOrbits

variable {p₀ : SemistandardSpectralIndex i} (hP : torusCentralizer i ≤ p₀.levi)
  (K : OpenSubgroup (rationalPoints G)) (n : CompactLift (p := p₀) (q := p) hP K)

/-- A compact lift for a second parabolic with the same target Levi is the
same point of the ambient normalizer. -/
def compactLiftReindexTarget : CompactLift (p := p₀) (q := q) hP K :=
  ⟨n.val, n.property.1, (mk_mem_semistandardWeylConjugacySet_iff i p₀.toLevi q.toLevi
    hP n.val).mpr ((conjugateLevi_eq hP K n).trans h)⟩

/-- Inverse conjugation at the reindexed lift agrees under the literal
Levi point identification. -/
theorem leviPullback_compactLiftReindexTarget (x : levi q) :
    leviPullback hP K (compactLiftReindexTarget h hP K n) x =
      leviPullback hP K n ((e).symm x) :=
  Subtype.ext rfl

end WeylOrbits

end Langlands.HarishChandraSchwartz.RationalSemistandard
