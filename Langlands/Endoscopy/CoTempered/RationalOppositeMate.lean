import Langlands.Endoscopy.CoTempered.RationalOppositeRank
import Langlands.Endoscopy.CoTempered.RationalCharacterImages
import Langlands.Representation.Aubert.Twisted.FullRankMate
import Langlands.Representation.Aubert.General.RationalJacquetLength

/-! # The full comparison in the rational realization of the two inductions -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

private def component {B X : Type*} [Category* B] [Category* X] {S : ObjectProperty B}
    {I J : B ⥤ X} {C T : X ⥤ X} {W : B ⥤ B}
    (f : S.ι ⋙ I ⋙ C ≅ S.ι ⋙ W ⋙ J ⋙ T) (A : B) (hA : S A)
    (C' T' : X ⥤ X) (W' : B ⥤ B) (hc : C = C') (ht : T = T') (hw : W = W') :
    C'.obj (I.obj A) ≅ T'.obj (J.obj (W'.obj A)) := by
  subst C' T' W'
  exact f.app ⟨A, hA⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G} {M : Subgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) {D : IndexTwo K.toSubgroup} (hε : D.ε ∈ M)
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots} (l : P.pairLevi.Matches W.family)
    (hex : RationalAubertExactStatement.{u,v}) (t : ℕ)
    (A : SmoothRep.{0,u,max (u+1) v} ℂ M) [Nontrivial A]
    (hA : P.pairLevi.restrictionRank.{u,v} t A)

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology

/-- On a nonzero coefficient of fixed rank, compare the full terminal of
opposite induction with standard induction of the Levi terminal, retaining
the exterior character. -/
def fullMate :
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
    E.FullComparison.{u,v} C t (Q.ind A)
      ((D.signTwist (rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H) C.isOpen).obj
        (R.ind ((W.fullFunctor.{u,u,max (u+1) v} (Fintype.card P.pairLevi.chart.Roots - t)).obj A))) := by
  letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
  letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  intro n hn H g w vP hθ
  have ht := P.rank_le.{u,v} hA
  have hs := fun X hX => rationalAubertFace_length.{u,v} hG i₀ ν₀ hi hν P.s P.ζ P.standard hex
    (fun K' _ _ _ _ ζ' hζ' => rationalAubertFace_exists.{u,v} hG i₀ ν₀ hi hν K' ζ' hζ') X hX
  let action := rationalFullRankInductionIso.{u,v} hG i₀ ν₀ hi hν P.s P.ζ P.standard n hn hex hs t ht H
    D R Q hε E.equiv P.pointP P.pointM P.pointU P.pointQ P.pointV C W
  let f := action ⟨m.parabolic, m.levi, m.radical, g⟩ ⟨l.parabolic, l.levi, l.radical, w⟩ vP hθ
  have a := (P.pairLevi.restrictionRank_iff_chart.{u,v} t A).mp hA
  let step := component f A a
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t))
    (D.signTwist (rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H) C.isOpen)
    (W.fullFunctor.{u,u,max (u+1) v} (Fintype.card P.pairLevi.chart.Roots - t))
  refine P.oppositeComparison.{u,v} hA hε m ?_
  with_reducible refine step ?_ ?_ ?_
  · as_aux_lemma => rfl
  · as_aux_lemma => rfl
  · as_aux_lemma => rfl

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
