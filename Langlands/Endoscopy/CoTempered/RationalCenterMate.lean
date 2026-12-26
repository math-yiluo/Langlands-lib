import Langlands.Endoscopy.CoTempered.RationalAssignedMate
import Langlands.Endoscopy.CoTempered.ComponentRanks

/-! # The split center correction of the opposite comparison -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
universe u v i

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Group.RelativeWeylIndexing Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo Langlands.AlgebraicGeometry.PointTopology

variable {G : Type u} [Group G] [TopologicalSpace G] {K : OpenSubgroup G} {M : Subgroup G}

namespace CenterRanks
variable (Z : CenterRanks) (D : IndexTwo K.toSubgroup) (hε : D.ε ∈ M)

theorem correction_open : IsOpen ((Z.correction D).ker : Set G) := by
  rcases D.character_eq_or _ (Z.trivial_on D) with h | h
  · simp [h]
  · rw [h]
    exact D.open_character K.isOpen

/-- The exterior sign times the lifted Levi correction is precisely the
ambient character, including when the cut has a nontrivial orbit. -/
theorem comparisonCharacter_eq {ι : Type i} [LinearOrder ι] (a : Equiv.Perm ι)
    (ha : Function.Involutive a) (p : Finset ι) (hp : p.map a.toEmbedding = p)
    (z : ℂ) (hz : z = orientationSign a p) :
    D.comparisonCharacter hε ((Z.levi a p).correction (D.levi M hε)) z = Z.correction D := by
  subst z
  let δ := (Z.levi a p).correction (D.levi M hε)
  let χ := D.comparisonCharacter hε δ (orientationSign a p)
  have e : χ D.ε = Z.correction D D.ε := by
    apply Units.ext
    exact (D.comparisonCharacter_outside hε δ _ (orientationSign_mul_self a p)).trans
      (Z.transfer D a p ha hp (D.levi M hε))
  have hin (x : G) (hx : x ∈ K.toSubgroup) : χ x = Z.correction D x :=
    (MonoidHom.mem_ker.mp (D.comparisonCharacter_trivial hε δ _ hx)).trans
      (MonoidHom.mem_ker.mp (Z.trivial_on D hx)).symm
  apply MonoidHom.ext
  intro x
  rcases D.mem_or x with h | h
  · exact hin x h
  · have eq := hin _ h
    rw [map_mul, map_mul, e] at eq
    exact mul_right_cancel eq

end CenterRanks

namespace RationalRealization
open scoped CategoryTheory.MonObj
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} {D : IndexTwo K.toSubgroup}
    {C : D.TerminalData E.chart.Roots}

/-- Reindex the target character without changing the comparison. -/
def FullComparison.atCenter {t : ℕ} {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    {χ : G →* ℂˣ} {ho : IsOpen (χ.ker : Set G)}
    (J : E.FullComparison.{u,v} C t A (SmoothRep.twist χ ho X))
    (Z : CenterRanks) (h : χ = Z.correction D) :
    E.FullComparison.{u,v} C t A (SmoothRep.twist (Z.correction D) (Z.correction_open D) X) :=
  ⟨J.matchesFamily, J.rank, J.iso ≪≫ SmoothRep.mkIso
    (equivOfRepresentationEq (congrArg (fun ψ => twist ψ X.representation) h))⟩

theorem FullComparison.atCenter_apply {t : ℕ} {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    {χ : G →* ℂˣ} {ho : IsOpen (χ.ker : Set G)}
    (J : E.FullComparison.{u,v} C t A (SmoothRep.twist χ ho X))
    (Z : CenterRanks) (h : χ = Z.correction D)
    (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) :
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

local notation "i₀" => E.chart.i
local notation "ν₀" => E.chart.ν
local notation "hG" => E.chart.reductive
local notation "hi" => E.chart.maximal
local notation "hν" => E.chart.generic
local notation "L" => Standard.leviScheme i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "iL" => Standard.leviTorusHom i₀ ν₀ (rootSet i₀ ν₀ P.s)
local notation "bK" => leviRationalPointHomeomorph i₀ ν₀ P.s
attribute [local instance] rationalFaceLeviAffine rationalFaceLeviTopology

/-- The signed mate with the split center convention at the two ends. -/
def centerMate (hA : A.IsIrreducible) (Z : CenterRanks) :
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
    let t := (l.irreducibleRank.{u,v} hA).val
    ∀ (_e : ((W.fullFunctor.{u,u,max (u+1) v}
      (Fintype.card P.pairLevi.chart.Roots - t)).obj A).representation.Equiv
        (twist ((Z.levi C.action.a p).correction (D.levi M hε)) Y.representation)),
    E.FullComparison.{u,v} C t (Q.ind A)
      (SmoothRep.twist (Z.correction D) (Z.correction_open D) (R.ind Y)) := by
  letI : IsAffineHom (L).X.hom := P.pairLevi.chart.affineHom
  letI : LinearOrder (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootOrder
  letI : LocallyCompactSpace (RationalPoint F (L).X) := P.pairLevi.chart.lc
  letI : NonarchimedeanGroup (RationalPoint F (L).X) := P.pairLevi.chart.nonarchimedean
  letI := canonicalWeylFintype hG i₀ hi ν₀ hν
  letI : Mono (iL).hom.hom.left := P.pairLevi.chart.mono
  letI : Fintype (SimpleRoot (iL) ν₀) := P.pairLevi.chart.rootFintype
  intro n hn H g w vP hθ p t e
  let Z' := Z.levi C.action.a p
  let δ := Z'.correction (D.levi M hε)
  let f := P.assignedMate.{u,v} (A := A) (Y := Y) m hε l hA δ (Z'.trivial_on _) e n hn H g w vP hθ
  have hp : p.map C.action.a.toEmbedding = p := by
    rw [g]
    exact map_exteriorRoots _ H.inner.a H.outer.a H.roots
  refine f.atCenter Z (Z.comparisonCharacter_eq D hε C.action.a C.square p hp _ ?_)
  rw [g]
  rfl

end OppositeChart
end RationalRealization
end Langlands.Endoscopy.CoTempered
