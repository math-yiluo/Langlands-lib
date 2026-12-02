import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalInducedCoefficients
import Langlands.Representation.Geometric.IsomorphicLeviPiece
import Langlands.Representation.Exponents.TemperedGeometricLengthBound
import Langlands.GroupScheme.Rational.SemistandardProperLeviRank
import Langlands.GroupScheme.Rational.SemistandardWeylTransporters
import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisExactnessProof

/-! # A Weyl bound for weak Jacquet length along a common Levi -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Langlands.Aubert.General.RepresentedParabolic

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

section Represented

variable (p q : SemistandardSpectralIndex i)
  {P M N Q L U : GroupScheme (Spec (CommRingCat.of F))}
  (pp : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
  (hp : IsParabolicSubgroup pp) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
  (qq : Q ⟶ G) (lQ : L ⟶ Q) (rQ : U ⟶ Q)
  (hq : IsParabolicSubgroup qq) (hlQ : IsRationalLeviSubgroup lQ)
  (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
  (hmulQ : IsIso (subgroupMultiplication lQ rQ))
  (hM : p.levi.IsRepresentedBy (l ≫ pp)) (hL : q.levi.IsRepresentedBy (lQ ≫ qq))
  (hEq : q.levi = p.levi)

set_option hygiene false in
local notation "Datum" z:max =>
  GeometricLemmaIntersectionDatum pp l r hp hr hl hmul qq lQ rQ hq hrQ hlQ hmulQ z

omit [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hM hL hEq in
set_option maxHeartbeats 1000000 in
private theorem exists_commonLevi_fullPiece_normalizer (hi : IsMaximalSplitTorus i)
    {z : rationalPoints G} (D : Datum z) [IsIso D.p'] :
    ∃ n : normalizerPoints i,
      p.levi.comap (G.innerIso (n : rationalPoints G)).inv = q.levi ∧
      DoubleCoset.mk (pointImage pp) (pointImage qq) ((n : rationalPoints G)⁻¹) =
        DoubleCoset.mk (pointImage pp) (pointImage qq) z := by
  let e := (show p.levi.IsRepresentedBy (lQ ≫ qq) from hEq ▸ hL).isoOfIsRepresentedBy hM
  let iM := semistandardLeviSplitTorus p hM
  let iL := semistandardLeviSplitTorus q hL
  obtain ⟨m, t, n, hn⟩ := D.exists_normalizerPoint_of_torus i hi iM
    (by simpa only [Category.assoc] using semistandardLeviSplitTorus_comp p hM)
    iL (by simpa only [Category.assoc] using semistandardLeviSplitTorus_comp q hL)
  let s := rationalPoints.map (l ≫ pp) m
  let t' := rationalPoints.map (lQ ≫ qq) t
  have hs : s ∈ p.levi.rationalPoints := by
    rw [← hM.2]
    exact ⟨m, rfl⟩
  have ht : t' ∈ q.levi.rationalPoints := by
    rw [← hL.2]
    exact ⟨t, rfl⟩
  have hz : q.levi.comap (G.innerIso z).inv = p.levi := by
    calc
      _ = SubgroupFunctor.range ((lQ ≫ qq) ≫ (G.innerIso z).hom) := by
        rw [MultiplicativeTypeGaloisExactness.range_comp_iso_hom, hL.2]
      _ = SubgroupFunctor.range ((D.fullPieceLeviIso e).hom ≫ (l ≫ pp)) := by
        rw [Category.assoc lQ, ← D.fullPieceLeviIso_comp e]
      _ = _ := by rw [SubgroupFunctor.range_iso_comp, hM.2]
  have hz' : p.levi.comap (G.innerIso z).hom = q.levi := by
    rw [← hz, ← SubgroupFunctor.comap_comp, Iso.hom_inv_id, SubgroupFunctor.comap_id]
  refine ⟨n⁻¹, ?_, ?_⟩
  · rw [← G.innerIso_inv_hom, Subgroup.coe_inv, inv_inv, hn,
      G.innerIso_mul_hom, G.innerIso_mul_hom, SubgroupFunctor.comap_comp,
      SubgroupFunctor.comap_comp, SubgroupFunctor.comap_innerIso_hom_eq_of_mem _ hs,
      hz', SubgroupFunctor.comap_innerIso_hom_eq_of_mem _ (inv_mem ht)]
  · symm
    rw [Subgroup.coe_inv, inv_inv, DoubleCoset.eq]
    exact ⟨s, levi_pointImage_le pp l ⟨m, rfl⟩, t'⁻¹,
      inv_mem (levi_pointImage_le qq lQ ⟨t, rfl⟩), hn⟩

variable (hi : IsMaximalSplitTorus i)
  (hpZ : torusCentralizer i ≤ p.levi) (hqZ : torusCentralizer i ≤ q.levi)

set_option hygiene false in
local notation "W" => SemistandardWeylConjugacyQuotient i p.toLevi q.toLevi hpZ

/-- The full cosets of the common-Levi geometric lemma inject into the Weyl
quotient of elements carrying the source Levi onto the target Levi. -/
def commonLeviFullPiecesEmbedding {m : ℕ} (z : Fin m → rationalPoints G)
    (D : ∀ j, Datum (z j))
    (hz : Function.Injective (fun j => DoubleCoset.mk (pointImage pp) (pointImage qq) (z j))) :
    {j : Fin m // IsIso (D j).p'} ↪ W := by
  let J := {j : Fin m // IsIso (D j).p'}
  have h (j : J) : ∃ n : normalizerPoints i,
      p.levi.comap (G.innerIso (n : rationalPoints G)).inv = q.levi ∧
      DoubleCoset.mk (pointImage pp) (pointImage qq) ((n : rationalPoints G)⁻¹) =
        DoubleCoset.mk (pointImage pp) (pointImage qq) (z j) := by
    have := j.2
    exact exists_commonLevi_fullPiece_normalizer p q pp l r hp hl hr hmul qq lQ rQ
      hq hlQ hrQ hmulQ hM hL hEq hi (D j)
  choose n hn hc using h
  let w (j : J) : semistandardWeylConjugacySet i p.toLevi q.toLevi hpZ :=
    ⟨QuotientGroup.mk (n j), (mk_mem_semistandardWeylConjugacySet_iff
      i p.toLevi q.toLevi hpZ _).mpr (hn j)⟩
  let f (j : J) : W := Quotient.mk _ (w j)
  have hf : Function.Injective f := by
    intro j k hjk
    have he :=
      (semistandardWeylConjugacyQuotient_mk_eq_iff i p.toLevi q.toLevi hpZ (w j) (w k)).mp hjk
    change (QuotientGroup.mk (n k) : relativeWeylGroup i) * (QuotientGroup.mk (n j))⁻¹ ∈
      semistandardLeviRelativeWeylSubgroup i q.toLevi at he
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at he
    have hmem := (mk_mem_semistandardLeviRelativeWeylSubgroup_iff i q.toLevi hqZ _).mp he
    have hk : (n k : rationalPoints G) * (n j : rationalPoints G)⁻¹ ∈ pointImage qq := by
      apply levi_pointImage_le qq lQ
      rw [pointImage_eq_range_carrier, hL.2]
      exact hmem
    have hcoset :
        DoubleCoset.mk (pointImage pp) (pointImage qq) ((n j : rationalPoints G)⁻¹) =
          DoubleCoset.mk (pointImage pp) (pointImage qq) ((n k : rationalPoints G)⁻¹) := by
      symm
      rw [DoubleCoset.eq]
      refine ⟨1, one_mem _, _, hk, ?_⟩
      group
    exact Subtype.ext (hz ((hc j).symm.trans (hcoset.trans (hc k))))
  exact ⟨f, hf⟩

variable (hG : IsConnectedReductive G)

open scoped Classical in
include hM hL hEq hG hi hqZ in
set_option maxHeartbeats 1700000 in
/-- For represented parabolics with the same literal Levi, the unitary part
of the Jacquet module of an induced discrete series has length bounded by
the cardinality of the common-Levi Weyl quotient. -/
theorem repLength_leviUnitaryJacquetModule_le_card_commonLevi
    {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (aL : A.toGrp ⟶ L) (haL : IsSplitComponent aL) :
    letI := leviPointTopology l hl
    haveI := leviPoints_nonarchimedeanGroup pp l hp hl
    ∀ [MeasurableSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      [BorelSpace (rationalPoints M ⧸ Subgroup.center (rationalPoints M))]
      (haarM : Measure (rationalPoints M ⧸ Subgroup.center (rationalPoints M)))
      [haarM.IsHaarMeasure] (ρ : SmoothRep.{0, u, uV} ℂ (rationalPoints M)),
      ρ.representation.IsIrreducible →
      IsSquareIntegrableModCenter ρ.representation haarM →
      letI := leviPointTopology lQ hlQ
      repLength (leviUnitaryJacquetModule qq lQ rQ hq hlQ hrQ hmulQ haL
        ((leviInductionFunctor pp l r hp hr hl hmul).obj ρ)).representation ≤ (Nat.card W : ℕ∞) := by
  let := leviPointTopology l hl
  have := leviPoints_nonarchimedeanGroup pp l hp hl
  intro _ _ haarM _ ρ hρ hsq
  let := leviPointTopology lQ hlQ
  obtain ⟨m, c, z, hz, D, hle⟩ := repLength_leviUnitaryJacquetModule_le_sum_fullPieces
    F G hG _ _ _ _ _ _ pp l r hp hl hr hmul qq lQ rQ hq hlQ hrQ hmulQ A aL haL haarM ρ hsq
  let e := (show p.levi.IsRepresentedBy (lQ ≫ qq) from hEq ▸ hL).isoOfIsRepresentedBy hM
  have hpiece : ∀ j ∈ Finset.univ.filter (fun j => IsIso (D j).p'),
      repLength ((D j).pieceFunctor.obj ρ).ρ = 1 := by
    intro j hj
    have : IsIso (D j).p' := (Finset.mem_filter.mp hj).2
    exact (D j).repLength_fullPiece_eq_one e ρ hρ
  let f := commonLeviFullPiecesEmbedding p q pp l r hp hl hr hmul qq lQ rQ
    hq hlQ hrQ hmulQ hM hL hEq hi hpZ hqZ z D
    (fun j k h => c.injective ((hz j).symm.trans (h.trans (hz k))))
  let : Finite W := (finite_semistandardWeylQuotients i hG hi p.toLevi q.toLevi hpZ).2
  have hcard : Fintype.card {j : Fin m // IsIso (D j).p'} ≤ Nat.card W := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f f.injective
  refine hle.trans ?_
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype] at hcard
  exact_mod_cast hcard

end Represented

end Langlands.HarishChandraSchwartz.RationalSemistandard
