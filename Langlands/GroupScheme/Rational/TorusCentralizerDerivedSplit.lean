import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof
import Langlands.GroupScheme.Torus.SeparatedCentralizerModel
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Reductive.TitsKernelTorus
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Derived.RepresentabilityProof

/-! # Centralizers of subtori over a splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

section Split

variable {k : Type u} [Field k]
  {G M : GroupScheme (Spec (CommRingCat.of k))}
  {A : CommGroupScheme (Spec (CommRingCat.of k))}

/-- In a connected reductive group with a split maximal torus, a given split
subtorus extends to a split maximal torus of the group. -/
theorem exists_split_maximalTorus_extension (hG : IsConnectedReductive G)
    (hs : HasSplitMaximalTorus G) (a : A.toGrp ⟶ G) (ha : IsSplitSubtorus a) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G),
      IsSplitTorus T.toGrp ∧ IsMaximalTorus t ∧ ∃ f : A.toGrp ⟶ T.toGrp, f ≫ t = a := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨T, t, ht, f, hf⟩ := exists_maximalSplitTorus_extension G a ha
  obtain ⟨U, i, hU, hi⟩ := hs
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy k G hG).1 T U t i ht
    (hi.isMaximalSplitTorus hU)
  have ht' : IsMaximalTorus (t ≫ (G.innerIso g).hom) := he.symm ▸ hi.iso_comp e
  exact ⟨T, t, ht.1.1, (IsMaximalTorus.comp_iso_iff t (G.innerIso g)).mp ht', f, hf⟩

/-- An actual centralizer of a split subtorus in a split reductive group has a
split maximal torus whose composite is also maximal in the ambient group. -/
theorem exists_split_maximalTorus_of_torusCentralizer (hG : IsConnectedReductive G)
    (hs : HasSplitMaximalTorus G) (a : A.toGrp ⟶ G) (ha : IsSplitSubtorus a)
    (j : M ⟶ G) (hj : (torusCentralizer a).IsRepresentedBy j) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ M),
      IsSplitTorus T.toGrp ∧ IsMaximalTorus t ∧ IsMaximalTorus (t ≫ j) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨T, t, hT, ht, f, hf⟩ := exists_split_maximalTorus_extension hG hs a ha
  let tM : T.toGrp ⟶ M := hj.factorHom t (range_le_torusCentralizer_of_factor a t f hf)
  have htM : tM ≫ j = t := hj.factorHom_comp _ _
  have hjc : IsClosedSubgroup j := ha.1.isClosedSubgroup_torusCentralizer a hj
  exact ⟨T, tM, hT, IsMaximalTorus.of_comp hjc (htM.symm ▸ ht), htM.symm ▸ ht⟩

/-- The actual derived subgroup of a connected reductive group with a split
maximal torus has a split maximal torus. -/
theorem HasSplitMaximalTorus.derived (hM : IsConnectedReductive M)
    (hs : HasSplitMaximalTorus M) {D : GroupScheme (Spec (CommRingCat.of k))}
    (d : D ⟶ M) (hd : IsDerivedSubgroup d) : HasSplitMaximalTorus D := by
  obtain ⟨T, t, hT, ht⟩ := hs
  let : IsClosedImmersion d.hom.hom.left := hd.1
  let : Mono d.hom.hom := Over.mono_of_mono_left _
  have hmax := isMaximalTorus_commutativeSubgroupIntersectionSnd_derived hM d hd t ht
  have hI := hmax.1.isSplitTorus_of_closed_in_split hT
    (Additive.ofMul (commutativeSubgroupIntersectionFst t d))
    (isClosedSubgroup_commutativeSubgroupIntersectionFst t d hd.1)
  exact ⟨_, _, hI, hmax⟩

private theorem torusCentralizerDerived_splitField
    (hG : IsSimplyConnected G) (hs : HasSplitMaximalTorus G)
    (a : A.toGrp ⟶ G) (ha : IsSplitSubtorus a)
    (j : M ⟶ G) (hj : (torusCentralizer a).IsRepresentedBy j)
    {D : GroupScheme (Spec (CommRingCat.of k))} (d : D ⟶ M) (hd : IsDerivedSubgroup d) :
    IsConnectedReductive M ∧ HasSplitMaximalTorus M ∧
      IsSimplyConnected D ∧ HasSplitMaximalTorus D := by
  have hM := splitTorusCentralizerReductive k G hG.isSemisimple.isConnectedReductive
    A a ha.1 M j hj
  have hD := splitTorusCentralizerDerivedSimplyConnected k G hG A a ha M j hj D d hd
  obtain ⟨T, t, hT, ht, _⟩ := exists_split_maximalTorus_of_torusCentralizer
    hG.isSemisimple.isConnectedReductive hs a ha j hj
  have hsM : HasSplitMaximalTorus M := ⟨T, t, hT, ht⟩
  exact ⟨hM, hsM, hD, hsM.derived hM d hd⟩

end Split

section Extension

variable (F L : Type u) [Field F] [Field L] [Algebra F L]
  {G M D : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F L
local notation "B" => GroupScheme.baseChange b
local notation "C" => CommGroupScheme.baseChange b

private theorem represents_torusCentralizer_baseChange
    (a : A.toGrp ⟶ G) (j : M ⟶ G)
    (hj : (torusCentralizer a).IsRepresentedBy j) :
    (torusCentralizer (T := (C).obj A) ((B).map a)).IsRepresentedBy ((B).map j) := by
  rw [torusCentralizer_baseChange b (T := A) a]
  exact hj.baseChange b

/-- The centralizer is reductive, and its actual derived subgroup is simply
connected and has a split maximal torus over the supplied field splitting the
ambient group and the subtorus. -/
theorem torusCentralizerDerived_split (hG : IsSimplyConnected G)
    (hs : HasSplitMaximalTorus ((B).obj G))
    (a : A.toGrp ⟶ G) (ha : IsClosedSubgroup a) (hA : IsSplitTorus ((C).obj A).toGrp)
    (j : M ⟶ G) (hj : (torusCentralizer a).IsRepresentedBy j) (hjc : IsClosedSubgroup j)
    (d : D ⟶ M) (hd : IsDerivedSubgroup d) :
    IsConnectedReductive M ∧ HasSplitMaximalTorus ((B).obj M) ∧
      IsSimplyConnected D ∧ HasSplitMaximalTorus ((B).obj D) := by
  have hGL : IsSimplyConnected ((B).obj G) :=
    isSimplyConnectedFieldExtension F L G hG
  have hjL := represents_torusCentralizer_baseChange F L a j hj
  let : IsAffineHom G.X.hom := hG.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffineHom M.X.hom := hjc.isAffineHom
  have hdL : IsDerivedSubgroup ((B).map d) :=
    hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b M)
  have hSL : IsSplitSubtorus (T := (C).obj A) ((B).map a) := ⟨hA, ha.baseChange b⟩
  have hdata :=
    torusCentralizerDerived_splitField (k := L) (G := (B).obj G) (M := (B).obj M)
      (D := (B).obj D) (A := (C).obj A) hGL hs ((B).map a) hSL ((B).map j) hjL ((B).map d) hdL
  exact ⟨IsConnectedReductive.of_fieldExtension (K := L) hdata.1, hdata.2.1,
    (isSimplyConnected_fieldExtension_iff (K := L) D).mp hdata.2.2.1, hdata.2.2.2⟩

/-- Actual closed representatives of the centralizer and its derived group
with their split and simply connected structures. -/
theorem exists_torusCentralizerDerived_split (hG : IsSimplyConnected G)
    (hs : HasSplitMaximalTorus ((B).obj G))
    (a : A.toGrp ⟶ G) (ha : IsClosedSubgroup a) (hA : IsSplitTorus ((C).obj A).toGrp) :
    ∃ (M : GroupScheme (Spec (CommRingCat.of F))) (j : M ⟶ G)
      (D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ M),
      (torusCentralizer a).IsRepresentedBy j ∧ IsClosedSubgroup j ∧ IsDerivedSubgroup d ∧
      IsConnectedReductive M ∧ HasSplitMaximalTorus ((B).obj M) ∧
      IsSimplyConnected D ∧ HasSplitMaximalTorus ((B).obj D) := by
  let : IsAffineHom G.X.hom := hG.isSemisimple.isConnectedReductive.isAffineHom
  have hAt : IsTorus A.toGrp := ⟨L, inferInstance, inferInstance, hA⟩
  let R := separatedRelativeTorusCentralizerModel a ((relativeTorus_iff_isTorus _).mpr hAt)
  let : IsAffineHom R.group.X.hom := R.closed.isAffineHom
  let : Smooth G.X.hom := hG.isSemisimple.isConnectedReductive.smooth
  let : LocallyOfFiniteType R.group.X.hom := R.closed.locallyOfFiniteType
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F R.group
  exact ⟨R.group, R.hom, D, d, R.represents, R.closed, hd,
    torusCentralizerDerived_split F L hG hs a ha hA R.hom R.represents R.closed d hd⟩

end Extension

/-- A split-field form of the centralizer and derived subgroup step. -/
def TorusCentralizerDerivedSplitStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L]
    (G : GroupScheme (Spec (CommRingCat.of F))) (A : CommGroupScheme (Spec (CommRingCat.of F)))
    (a : A.toGrp ⟶ G),
    let b := algebraBaseMap F L
    let B := GroupScheme.baseChange b
    IsSimplyConnected G → HasSplitMaximalTorus (B.obj G) →
    IsClosedSubgroup a → IsSplitTorus ((CommGroupScheme.baseChange b).obj A).toGrp →
    ∃ (M : GroupScheme (Spec (CommRingCat.of F))) (j : M ⟶ G)
      (D : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ M),
      (torusCentralizer a).IsRepresentedBy j ∧ IsClosedSubgroup j ∧ IsDerivedSubgroup d ∧
      IsConnectedReductive M ∧ HasSplitMaximalTorus (B.obj M) ∧
      IsSimplyConnected D ∧ HasSplitMaximalTorus (B.obj D)

/-- The split-field form with the centralizer and derived representatives constructed. -/
theorem torusCentralizerDerivedSplit : TorusCentralizerDerivedSplitStatement.{u} := by
  intro F L _ _ _ G A a b B hG hs ha hA
  exact exists_torusCentralizerDerived_split F L hG hs a ha hA

end Langlands.GroupScheme
