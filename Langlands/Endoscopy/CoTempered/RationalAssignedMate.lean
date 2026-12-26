import Langlands.Endoscopy.CoTempered.RationalComponentRank
import Langlands.Endoscopy.CoTempered.RationalOppositeMate
import Langlands.Endoscopy.CoTempered.RationalInducedSupport
import Langlands.Endoscopy.CoTempered.RationalAubertActionExact
import Langlands.Representation.Aubert.Twisted.InductionCharacter
import Langlands.Representation.Aubert.General.RationalAubertOppositeInductionProof

/-! # Opposite comparison with an assigned full Levi dual -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {K : OpenSubgroup G} {M : Subgroup G}
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    {D : IndexTwo K.toSubgroup} {C : D.TerminalData E.chart.Roots}

namespace FullComparison
variable {t : ℕ} {T : SmoothRep.{0,u,max (u+1) v} ℂ G}
    {B Y : SmoothRep.{0,u,max (u+1) v} ℂ M} (z : ℂ)
    (J : E.FullComparison.{u,v} C t T ((D.signTwist z C.isOpen).obj (R.ind B)))
    (hε : D.ε ∈ M) (δ : M →* ℂˣ) (hδ : K.toSubgroup.subgroupOf M ≤ δ.ker)
    (e : B.representation.Equiv (twist δ Y.representation))

/-- Replace the terminal coefficient by its assigned full model and move
the two changes of component action to a common character. -/
def assignLevi :
    E.FullComparison.{u,v} C t T (SmoothRep.twist (D.comparisonCharacter hε δ z)
      (D.comparisonCharacter_open hε δ z) (R.ind Y)) :=
  ⟨J.matchesFamily, J.rank, J.iso ≪≫ R.indAssignedIso D hε δ hδ z e⟩

theorem assignLevi_apply
    (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj T) :
    SmoothRep.equivOfIso (J.assignLevi z hε δ hδ e).iso x =
      R.indAssigned D hε δ hδ e (SmoothRep.equivOfIso J.iso x) := rfl

end FullComparison

namespace OppositeChart
variable (P : E.OppositeChart R Q) (m : E.Matches C.family)
    {A Y : SmoothRep.{0,u,max (u+1) v} ℂ M}

/-- Connected Levi, with the two supports of the full induction. -/
def insideDual (hM : M ≤ K.toSubgroup) (d : (P.insideLevi hM).IsAubertDual A Y) :
    Σ t, E.FullComparison.{u,v} C t (R.ind A) (Q.ind Y) :=
  P.insideComparison m rationalAubertOppositeInduction.{u,v} hM d

variable (hε : D.ε ∈ M)

/-- Exchanged supports, with a connected assignment on one of them. -/
def exchangedDual (hA : A.IsIrreducible) (hY : Y.IsIrreducible)
    (S : Subrepresentation (A.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (hn : S ≠ ⊥) (hp : S ≠ ⊤)
    (U : Subrepresentation (Y.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (un : U ≠ ⊥) (up : U ≠ ⊤)
    (d : P.pairLevi.IsAubertDual (firstObject (A := A) S) (firstObject (A := Y) U)) :
    Σ t, E.FullComparison.{u,v} C t (R.ind A) (Q.ind Y) :=
  P.restrictionComparison m rationalAubertOppositeInduction.{u,v} hε hA hY S hn hp U un up d

variable [LocallyCompactSpace (K.toSubgroup.subgroupOf M)]
    [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots}
    (l : P.pairLevi.Matches W.family)

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology

/-- An irreducible coefficient fixes the degree, including in the split
restriction case. The target uses the assigned Levi extension. -/
def assignedMate (hA : A.IsIrreducible) (δ : M →* ℂˣ)
    (hδ : K.toSubgroup.subgroupOf M ≤ δ.ker)
    (e : ((W.fullFunctor.{u,u,max (u+1) v}
      (Fintype.card P.pairLevi.chart.Roots - (l.irreducibleRank.{u,v} hA).val)).obj A).representation.Equiv
        (twist δ Y.representation)) :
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
    let z := rationalExteriorSign hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard H
    E.FullComparison.{u,v} C (l.irreducibleRank.{u,v} hA).val (Q.ind A)
      (SmoothRep.twist (D.comparisonCharacter hε δ z)
        (D.comparisonCharacter_open hε δ z) (R.ind Y)) := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule A.representation).mp hA
  letI : Nontrivial A := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) A.representation.asModule
  let t := l.irreducibleRank.{u,v} hA
  let f := P.fullMate.{u,v} hε m l rationalAubertExact.{u,v} t.val A t.property
  intro n hn H g w vP hθ z
  let J := f n hn H g w vP hθ
  exact FullComparison.assignLevi.{u,v} (R := R) (Y := Y) z J hε δ hδ e

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
