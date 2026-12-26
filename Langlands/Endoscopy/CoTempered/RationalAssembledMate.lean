import Langlands.Endoscopy.CoTempered.RationalAssembledIso
import Langlands.Endoscopy.CoTempered.RationalAssignedMate

/-! # The signed opposite-induction comparison on finite-length coefficients -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

private def changeDomain {B X : Type*} [Category* B] [Category* X] {S : ObjectProperty B}
    {I J : B ⥤ X} {C T : X ⥤ X} {W : B ⥤ B}
    (f : S.ι ⋙ I ⋙ C ≅ S.ι ⋙ W ⋙ J ⋙ T)
    (S' : ObjectProperty B) (C' T' : X ⥤ X) (W' : B ⥤ B)
    (hS : ∀ A, S' A → S A) (hc : C = C') (ht : T = T') (hw : W = W') :
    S'.ι ⋙ I ⋙ C' ≅ S'.ι ⋙ W' ⋙ J ⋙ T' := by
  subst C' T' W'
  exact Functor.isoWhiskerLeft (S.lift S'.ι (fun X => hS X.obj X.property)) f

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G} {M : Subgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) {D : IndexTwo K.toSubgroup} (hε : D.ε ∈ M)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots} (l : P.pairLevi.Matches W.family)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)] in
/-- The rank bound holds for each index, even at a zero coefficient block. -/
theorem index_le (i : P.pairLevi.RankIndex) : i.val ≤ P.s.card :=
  (Nat.le_of_lt_succ i.isLt).trans (le_of_eq P.data.levi_card)

/-- Use the same support cardinality in the ambient group. -/
def ambientIndex (i : P.pairLevi.RankIndex) : E.RankIndex :=
  ⟨i.val, Nat.lt_succ_of_le ((P.index_le i).trans (Finset.card_le_univ P.s))⟩

private def assemble (z : ℂ)
    (f : ∀ i : P.pairLevi.RankIndex,
      (P.pairLevi.restrictionRank.{u,v} i.val).ι ⋙ normalizedInductionFunctor Q.dec Q.closed ⋙
          rankTerminal.{u,v} C (P.ambientIndex i) ≅
        (P.pairLevi.restrictionRank.{u,v} i.val).ι ⋙ rankTerminal.{u,v} W i ⋙
          normalizedInductionFunctor R.dec R.closed ⋙ D.signTwist z C.isOpen) :
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙
        normalizedInductionFunctor Q.dec Q.closed ⋙ m.assembled.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ l.assembled.{u,v} ⋙
        normalizedInductionFunctor R.dec R.closed ⋙ D.signTwist z C.isOpen := by
  let : (D.signTwist.{u,max (u+1) v} z C.isOpen).Additive := ⟨by intros; rfl⟩
  exact m.assembledInduction.{u,v} l (normalizedInductionFunctor Q.dec Q.closed)
    (normalizedInductionFunctor R.dec R.closed ⋙ D.signTwist z C.isOpen)
    P.ambientIndex (fun _ _ h => (P.oppositeRestrictionRank.{u,v} h hε).2) f

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology

/-- Opposite induction followed by assembled Aubert duality is standard
induction of the assembled Levi dual twisted by the exterior character. -/
def assembledMate :
    letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
    letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
    letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
    letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
    letI := canonicalWeylFintype hG i₀ hi ν₀ hν
    letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
    letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
    ∀ (n : Group.RelativeWeyl.normalizer (torusPoints i₀))
      (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i₀ hi ν₀ hν) P.s)
      (H : rationalFaceAction hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard)
      (_g : C.action.a = H.outer.a) (_w : W.action.a = H.inner.a)
      (_vP : LeviCompatibility (parabolic i₀ ν₀ P.s) (unipotent i₀ ν₀ P.s) bK H.outer.θ H.inner.θ)
      (_hθ : ∀ x, E.equiv (H.outer.θ x) = D.conjugation (E.equiv x)),
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙
        normalizedInductionFunctor Q.dec Q.closed ⋙ m.assembled.{u,v} ≅
      (SmoothRep.finiteLengthProperty.{u,max (u+1) v} M).ι ⋙ l.assembled.{u,v} ⋙
        normalizedInductionFunctor R.dec R.closed ⋙
        D.signTwist (rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H) C.isOpen := by
  letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
  letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  intro n hn H g w vP hθ
  refine P.assemble.{u,v} hε m l
    (rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H) ?_
  intro i
  have ht := P.index_le i
  have hex := rationalAubertExact.{u,v}
  have hs := fun X hX => rationalAubertFace_length.{u,v} hG i₀ ν₀ hi hν P.s P.ζ P.standard hex
    (fun K' _ _ _ _ ζ' hζ' => rationalAubertFace_exists.{u,v} hG i₀ ν₀ hi hν K' ζ' hζ') X hX
  let action := rationalFullRankInductionIso.{u,v} hG i₀ ν₀ hi hν P.s P.ζ P.standard n hn hex hs i.val ht H
    D R Q hε E.equiv P.pointP P.pointM P.pointU P.pointQ P.pointV C W
  let f := action ⟨m.parabolic, m.levi, m.radical, g⟩ ⟨l.parabolic, l.levi, l.radical, w⟩ vP hθ
  let step := changeDomain f (P.pairLevi.restrictionRank.{u,v} i.val)
    (rankTerminal.{u,v} C (P.ambientIndex i))
    (D.signTwist (rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H) C.isOpen)
    (rankTerminal.{u,v} W i)
  with_reducible refine step ?_ ?_ ?_ ?_
  · intro A hA
    as_aux_lemma => exact (P.pairLevi.restrictionRank_iff_chart.{u,v} i.val A).mp hA
  · as_aux_lemma => rfl
  · as_aux_lemma => rfl
  · as_aux_lemma => rfl

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
