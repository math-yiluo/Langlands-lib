import Langlands.Endoscopy.CoTempered.RationalAssembledInside

/-! # The center character on both assembled induction comparisons -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
universe u v

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

variable {G : Type u} [Group G] [TopologicalSpace G] {K : OpenSubgroup G} {M : Subgroup G}

namespace RationalRealization
open scoped CategoryTheory.MonObj
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} {D : IndexTwo K.toSubgroup}
    {C : D.TerminalData E.chart.Roots}

/-- Express the quotient character in terms of the center without altering
the comparison on vectors. -/
def AssembledComparison.atCenter {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    {χ : G →* ℂˣ} (J : E.AssembledComparison.{u,v} C χ A X)
    (Z : CenterRanks) (h : χ = Z.correction D) :
    E.AssembledComparison.{u,v} C (Z.correction D) A X where
  matchesFamily := J.matchesFamily
  source := J.source
  trivial := Z.trivial_on D
  openKernel := Z.correction_open D
  iso := J.iso ≪≫ SmoothRep.mkIso
    (equivOfRepresentationEq (congrArg (fun ψ => twist ψ X.representation) h))

theorem AssembledComparison.atCenter_apply {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    {χ : G →* ℂˣ} (J : E.AssembledComparison.{u,v} C χ A X)
    (Z : CenterRanks) (h : χ = Z.correction D) (x : J.matchesFamily.assembled.{u,v}.obj A) :
    SmoothRep.equivOfIso (J.atCenter Z h).iso x = SmoothRep.equivOfIso J.iso x := rfl

namespace OppositeChart
variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    (m : E.Matches C.family) (hε : D.ε ∈ M)
    [LocallyCompactSpace (K.toSubgroup.subgroupOf M)]
    [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots}
    (l : P.pairLevi.Matches W.family)
    {A Y : SmoothRep.{0,u,max (u+1) v} ℂ M}

/-- A connected parabolic allows any component character through the two
supports of its opposite induction. -/
def assembledInsideTwist (hM : M ≤ K.toSubgroup) (hA : A.HasFiniteLength)
    (e : (P.insideLevi hM).aubertFunctor.{u,v}.obj A ≅ Y)
    (χ : G →* ℂˣ) (hχ : K.toSubgroup ≤ χ.ker) :
    E.AssembledComparison.{u,v} C χ (R.ind A) (Q.ind Y) where
  matchesFamily := m
  source := P.standardFinite D hA
  trivial := hχ
  openKernel := by
    rcases D.character_eq_or χ hχ with h | h
    · simp [h]
    · rw [h]
      exact D.open_character K.isOpen
  iso := (P.assembledInside m hM).app ⟨A,hA⟩ ≪≫
    (normalizedInductionFunctor Q.dec Q.closed).mapIso e ≪≫
    SmoothRep.mkIso ((Q.inducedInside D hM Y).proj.twistBy χ hχ)

/-- Transport the specified connected Levi dual with the ambient center correction. -/
def assembledCenterInside (hM : M ≤ K.toSubgroup) (hA : A.HasFiniteLength)
    (e : (P.insideLevi hM).aubertFunctor.{u,v}.obj A ≅ Y) (Z : CenterRanks) :
    E.AssembledComparison.{u,v} C (Z.correction D) (R.ind A) (Q.ind Y) :=
  P.assembledInsideTwist m hM hA e _ (Z.trivial_on D)

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s

/-- For a Levi meeting the other component, the exterior sign times the
lifted Levi correction gives the same center correction on every rank. -/
def assembledCenterMate (hA : A.HasFiniteLength) (Z : CenterRanks) :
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
    let p := exteriorRoots (rationalFaceComparison hG i₀ ν₀ hi hν P.s n hn P.ζ P.standard).e
    ∀ (_e : (l.assembled.{u,v}.obj A).representation.Equiv
        (twist ((Z.levi C.action.a p).correction (D.levi M hε)) Y.representation)),
    E.AssembledComparison.{u,v} C (Z.correction D) (Q.ind A) (R.ind Y) := by
  letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
  letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  intro n hn H g w vP hθ p e
  let Z' := Z.levi C.action.a p
  let δ := Z'.correction (D.levi M hε)
  let f := P.assignedAssembledMate.{u,v} (A := A) (Y := Y) hε m l hA δ (Z'.trivial_on _) e n hn H g w vP hθ
  have hp : p.map C.action.a.toEmbedding = p := by
    rw [g]
    exact map_exteriorRoots _ H.inner.a H.outer.a H.roots
  refine f.atCenter Z (Z.comparisonCharacter_eq D hε C.action.a C.square p hp _ ?_)
  rw [g]
  rfl

end OppositeChart
end RationalRealization
end Langlands.Endoscopy.CoTempered
