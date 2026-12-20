import Langlands.Endoscopy.SimultaneousTransfer.RegularDetection
import Langlands.Endoscopy.SimultaneousTransfer.OrbitWeights
import Langlands.Endoscopy.SimultaneousTransfer.RowRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace LeviMatching

/-- Reindex a row of individual evaluations, keeping the multiplier on
each term in the change of coefficients. -/
theorem reindex {I J X Y : Type u} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (U : I → X →ₗ[ℂ] ℂ) (V : J → Y →ₗ[ℂ] ℂ) (c : X →ₗ[ℂ] Y)
    (s : Finset I) (t : Finset J) (a : I → ℂ) (b : J → ℂ)
    (e : ↥t ≃ ↥s) (d : ↥t → ℂ)
    (ev : ∀ j x, U (e j).val x = d j * V j.val (c x))
    (wt : ∀ j, b j.val = a (e j).val * d j) :
    ∃ w : I → J →₀ ℂ,
      (∀ i ∈ (∑ i ∈ s, Finsupp.single i (a i)).support, ∀ x,
        U i x = Finsupp.linearCombination ℂ V (w i) (c x)) ∧
      (∑ j ∈ t, Finsupp.single j (b j)) =
        Finsupp.linearCombination ℂ w (∑ i ∈ s, Finsupp.single i (a i)) := by
  classical
  let w (i : I) : J →₀ ℂ := if hi : i ∈ s then
      Finsupp.single (e.symm ⟨i, hi⟩).val (d (e.symm ⟨i, hi⟩)) else 0
  have single (j : ↥t) : w (e j).val = Finsupp.single j.val (d j) := by
    simp [w, (e j).property]
  refine ⟨w, ?_, ?_⟩
  · intro i hi x
    have mem : i ∈ s := by
      by_contra h
      apply Finsupp.mem_support_iff.mp hi
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne (by rintro rfl; exact h hk)
    obtain ⟨j, hj⟩ := e.surjective ⟨i, mem⟩
    have eq : (e j).val = i := congrArg Subtype.val hj
    rw [← eq, single, Finsupp.linearCombination_single]
    exact ev j x
  · rw [map_sum, ← Finset.sum_attach, ← Finset.sum_attach s]
    apply Finset.sum_equiv e (by simp)
    intro j _
    rw [Finsupp.linearCombination_single, single, wt, Finsupp.smul_single, smul_eq_mul]

variable {F : Type u} [Field F] {G M H K J V : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ}
  {N : NormData α θ} {n : NormData β σ} {D : Source α} {R : Source β}
  {S : Stable E} {T : Stable B} (L : LeviCoordinates α β) (W : AuxiliaryLevi E B)
  (A : Factors N D S) (a : Factors n R T)

/-- The two matching pairs are related by the two twisted Levi inclusions. -/
def ExtendsPair (p : n.Pairs B) (q : N.Pairs E) : Prop :=
  W.up.chart.j p.val.1.val = q.val.1.val ∧ L.chart.j p.val.2 = q.val.2

/-- Agreement of norm charts and normalized relative factors under restriction. -/
structure Compatible : Prop where
  det : N.det = n.det
  geometric : ∀ (p : W.up.regular), p.val ∈ n.rows B → W.up.ambient p ∈ N.rows E →
    ∃ y : Regular (geometricTwist β), InvariantClass β y.val ∧
      Nonempty (RegularModel (geometricTwist α) (L.geometricInclusion y.val)) ∧
      n.chart.Related (baseChangeBasePoint (toAlgebraicClosure F) K (B.project p.val.val)) y.val ∧
      N.chart.Related (baseChangeBasePoint (toAlgebraicClosure F) H
        (E.project (W.up.ambient p).val)) (L.geometricInclusion y.val)
  relative : ∀ p q, ExtendsPair L W (n := n) (N := N) p q →
    ∀ r s, ExtendsPair L W (n := n) (N := N) r s →
      a.relative.relative p r = A.relative.relative q s
  normalization : (∃ p q, ExtendsPair L W (n := n) (N := N) p q) →
    ∃ p q, ExtendsPair L W (n := n) (N := N) p q ∧ a.Δ p = A.Δ q

variable {L W A a}

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
/-- The relative identity and a single common normalization imply agreement
at every common pair, including those in other rows. -/
theorem Compatible.agree (h : Compatible L W A a) {p : n.Pairs B} {q : N.Pairs E}
    (pq : ExtendsPair L W p q) : a.Δ p = A.Δ q := by
  obtain ⟨r, s, rs, eq⟩ := h.normalization ⟨p, q, pq⟩
  have ratio := h.relative p q pq r s rs
  rw [← a.ratio, ← A.ratio, eq] at ratio
  exact mul_right_cancel ratio

variable [CharZero F]

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
/-- Comparison of the rational source orbits, without making a choice
of representatives on either side. -/
theorem Compatible.classes (h : Compatible L W A a) (unique : NormClassStatement.{u})
    (descent : LeviClassDescentStatement.{u}) (p : W.up.regular)
    (hp : p.val ∈ n.rows B) (hq : W.up.ambient p ∈ N.rows E) :
    L.Corresponds (n.locus B p.val) (N.locus E (W.up.ambient p)) := by
  obtain ⟨y, hy, reg, r, s⟩ := h.geometric p hp hq
  have left := NormData.locus_eq_fiber unique n B ⟨p.val, hp⟩ _ r
  have right := NormData.locus_eq_fiber unique N E ⟨W.up.ambient p, hq⟩ _ s
  rw [show n.locus B p.val = _ from left, show N.locus E (W.up.ambient p) = _ from right]
  exact descent G M α β L y reg hy

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
/-- The multiplier in the conjugated orbital form cancels the character
in the factor, with the same index and twist determinant. -/
theorem Compatible.weight (h : Compatible L W A a) (r : SourceRestriction L D R)
    (coh : D.Coherent) (full : LeviCentralizerStatement.{u}) (p : W.up.regular)
    (x : L.regular) (y : Regular α) (g : rationalPoints G)
    (eq : (rationalTwist α).conj g (L.ambient x).val = y.val)
    (hx : x.val.val ∈ n.locus B p.val) (hy : (L.ambient x).val ∈ N.locus E (W.up.ambient p)) :
    n.twistRoot * n.extend B a.Δ p.val x.val.val * (R.index x.val : ℂ)⁻¹ =
      N.twistRoot * N.extend E A.Δ (W.up.ambient p) y.val * (D.index y : ℂ)⁻¹ *
        ((D.ω g)⁻¹ : ℂˣ).val := by
  have diagonal : geometricConjugate φ
      (E.includeCenter 1 * (W.up.ambient p).val) (W.up.ambient p).val := by
    rw [map_one, one_mul]
    exact ⟨1, ((rationalTwist _).centralizer _).one_mem⟩
  have law := A.law _ _ 1 diagonal g (L.ambient x).val
  rw [eq, map_one, inv_one, Units.val_one, one_mul] at law
  have pair : ExtendsPair L W (n := n) (N := N) ⟨(p.val, x.val.val), hx⟩
      ⟨(W.up.ambient p, (L.ambient x).val), hy⟩ := ⟨rfl, rfl⟩
  have fac : n.extend B a.Δ p.val x.val.val =
      N.extend E A.Δ (W.up.ambient p) (L.ambient x).val := by
    unfold NormData.extend
    rw [dite_eq_left hx, dite_eq_left hy]
    exact congrArg Units.val (h.agree pair)
  have det : N.twistRoot = n.twistRoot := by unfold NormData.twistRoot; rw [h.det]
  rw [law, fac, det, Source.index_conj coh _ _ _ eq, r.index full]
  symm
  calc
    _ = n.twistRoot * N.extend E A.Δ (W.up.ambient p) (L.ambient x).val *
        (R.index x.val : ℂ)⁻¹ * ((D.ω g : ℂ) * ((D.ω g)⁻¹ : ℂˣ).val) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

variable (d : D.Converges) (s : S.Converges) (m : R.Converges) (t : T.Converges)
  (P : ∀ δ : N.rows E, N.Representatives E δ.val)
  (Q : ∀ δ : n.rows B, n.Representatives B δ.val)

omit [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom] in
/-- Compare the source evaluations and coefficient vectors at a prescribed common row. -/
theorem Compatible.sourceRow (h : Compatible L W A a) (r : SourceRestriction L D R)
    (coh : D.Coherent) (unique : NormClassStatement.{u}) (descent : LeviClassDescentStatement.{u})
    (full : LeviCentralizerStatement.{u}) (disc : DiscriminantConjugacyStatement.{u})
    (law : OrbitalCharacterStatement.{u,u}) (c : (D.tests d).Q →ₗ[ℂ] (R.tests m).Q)
    (cs : ∀ (p : L.regular) x, (R.tests m).eval p.val (c x) = (D.tests d).eval (L.ambient p) x)
    (p : W.up.regular) (hε : p.val ∈ n.rows B) (hδ : W.up.ambient p ∈ N.rows E)
    (P : N.Representatives E (W.up.ambient p)) (Q : n.Representatives B p.val) :
    ∃ w : Regular α → Regular β →₀ ℂ,
      (∀ i ∈ (A.coeff (W.up.ambient p) P).support, ∀ x,
        (D.tests d).eval i x = Finsupp.linearCombination ℂ (R.tests m).eval (w i) (c x)) ∧
      a.coeff p.val Q = Finsupp.linearCombination ℂ w (A.coeff (W.up.ambient p) P) := by
  have corr := h.classes unique descent p hε hδ
  obtain ⟨e, g, hg⟩ := corr.equiv Q.classes P.classes
  have lift (i : ↥Q.reps) : i.val ∈ L.regular :=
    (corr.image _ (Q.classes.mem i)).2.1
  let X (i : ↥Q.reps) : L.regular := ⟨i.val, lift i⟩
  have equiv (i : ↥Q.reps) (x : (D.tests d).Q) :
      (D.tests d).eval (e i).val x =
        ((D.ω (g i))⁻¹ : ℂˣ).val * (R.tests m).eval i.val (c x) :=
    (Source.eval_conj coh d disc law (L.ambient (X i)) (e i).val (g i) (hg i) x).trans
      (congrArg (fun z => ((D.ω (g i))⁻¹ : ℂˣ).val * z) (cs (X i) x).symm)
  exact reindex (I := Regular α) (J := Regular β)
    (D.tests d).eval (R.tests m).eval c P.reps Q.reps
    (fun y => N.twistRoot * N.extend E A.Δ (W.up.ambient p) y.val * (D.index y : ℂ)⁻¹)
    (fun y => n.twistRoot * n.extend B a.Δ p.val y.val * (R.index y : ℂ)⁻¹)
    e (fun i => ((D.ω (g i))⁻¹ : ℂˣ).val) equiv
    (fun i => h.weight r coh full p (X i) (e i).val (g i) (hg i)
      (Q.classes.mem i) (corr.image _ (Q.classes.mem i)))

/-- Concrete verification of row restriction on the common regular set. -/
theorem Compatible.restricts (h : Compatible L W A a) (r : SourceRestriction L D R)
    (coh : D.Coherent) (cohT : T.Coherent) (tor : T.TorusMeasures)
    (unique : NormClassStatement.{u}) (descent : LeviClassDescentStatement.{u})
    (full : LeviCentralizerStatement.{u}) (disc : DiscriminantConjugacyStatement.{u})
    (law : OrbitalCharacterStatement.{u,u}) (lc : StableLocalStatement.{u})
    (dense : CommonDensityStatement.{u})
    (c : (D.tests d).Q →ₗ[ℂ] (R.tests m).Q) (b : (S.tests s).Q →ₗ[ℂ] (T.tests t).Q)
    (cs : ∀ (p : L.regular) x, (R.tests m).eval p.val (c x) = (D.tests d).eval (L.ambient p) x)
    (bs : ∀ (p : W.up.regular) x,
      (T.tests t).eval p.val (b x) = (S.tests s).eval (W.up.ambient p) x) :
    (A.matching d s P).Restricts (a.matching m t Q) c b := by
  let common : Set (n.rows B) := {p | p.val ∈ W.commonRows N n}
  refine ⟨common, ?_, ?_⟩
  · intro x y he
    have hd := dense G M H K J V α β θ φ σ ψ E B W N n D.reductive R.reductive
      D.finiteOrder R.finiteOrder
    exact Stable.eq_of_dense t lc cohT tor hd fun p hp => he ⟨p, hp.1⟩ hp
  · intro ε hε
    change ε.val ∈ W.commonRows N n at hε
    obtain ⟨hε, reg, hδ⟩ := hε
    let p : W.up.regular := ⟨ε.val, reg⟩
    let δ : N.rows E := ⟨W.up.ambient p, hδ⟩
    obtain ⟨w, hw, wt⟩ := h.sourceRow d m r coh unique descent full disc law c cs p hε hδ
      (P δ) (Q ε)
    refine ⟨δ, 1, w, fun x => (bs p x).trans (one_mul _).symm, hw, ?_⟩
    rw [one_smul]
    exact wt

/-- One ambient endoscopic chart with a specified occurrence of the given
Levi chart and a compatible normalization of the transfer factors. -/
structure Occurrence (L : LeviCoordinates α β) (D : Source α) (a : Factors n R T) where
  H : GroupScheme (Spec (CommRingCat.of F))
  J : GroupScheme (Spec (CommRingCat.of F))
  [affH : IsAffine H.X.left]
  [affJ : IsAffine J.X.left]
  [finiteH : LocallyOfFiniteType H.X.hom]
  [finiteJ : LocallyOfFiniteType J.X.hom]
  [affine : IsAffineHom H.X.hom]
  θ : H ≅ H
  φ : J ≅ J
  N : NormData α θ
  E : Auxiliary θ φ
  S : Stable E
  s : S.Converges
  A : Factors N D S
  reps : ∀ δ : N.rows E, N.Representatives E δ.val
  W : AuxiliaryLevi E B
  measures : N.CompatibleMeasures D S
  character : W.SameCharacter S T
  common : W.Measures S T
  compatible : Compatible L W A a

attribute [instance] Occurrence.affH Occurrence.affJ Occurrence.finiteH
  Occurrence.finiteJ Occurrence.affine

namespace Occurrence
variable (O : Occurrence L D a)

abbrev tests := O.S.tests O.s

def matching : Matching (D.tests d) O.tests := O.A.matching d O.s O.reps

/-- Restriction on the stable quotient, with the test formula and the
coefficient identity for this occurrence. -/
def Restriction (c : (D.tests d).Q →ₗ[ℂ] (R.tests m).Q) (b : O.tests.Q →ₗ[ℂ] (T.tests t).Q) :
    Prop :=
  (∀ (p : O.W.up.regular) x,
    (T.tests t).eval p.val (b x) = O.tests.eval (O.W.up.ambient p) x) ∧
  (∀ f : O.E.testSpace O.S.χ, ∃ g : B.testSpace T.χ,
    (∀ y, g.val y = O.W.constant O.S f y) ∧ b (O.tests.classOf f) = (T.tests t).classOf g) ∧
  (O.matching d).Restricts (a.matching m t Q) c b

end Occurrence
end LeviMatching

open LeviMatching HarmonicAnalysis

/-- Shared Levi comparison for two occurrences, using a single normalization
of the auxiliary Levi chart. The inputs are geometric and analytic statements
and the three individual transfer equations. -/
def SharedLeviStatement : Prop :=
  LeviJacobianStatement.{u} → LeviDiscriminantStatement.{u} →
  ParabolicOrbitStatement.{u,u,u,u} → ParabolicTestStatement.{u,u,u,u} →
  LeviSeparationStatement.{u} → StableCovarianceStatement.{u} →
  StableClassRestrictionStatement.{u} → AuxiliaryTorusStatement.{u} →
  AuxiliaryOrbitStatement.{u} → AuxiliaryTestStatement.{u} → StableSeparationStatement.{u} →
  NormClassStatement.{u} → LeviClassDescentStatement.{u} → LeviCentralizerStatement.{u} →
  DiscriminantConjugacyStatement.{u} → OrbitalCharacterStatement.{u,u} →
  StableLocalStatement.{u} → CommonDensityStatement.{u} → RowRestrictionStatement.{u,u} →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M K V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom K.X.hom]
    (α : G ≅ G) (β : M ≅ M) (σ : K ≅ K) (ψ : V ≅ V)
    (D : Source α) (R : Source β) (L : LeviCoordinates α β)
    (B : Auxiliary σ ψ) (T : Stable B) (n : NormData β σ) (a : Factors n R T)
    (Q : ∀ δ : n.rows B, n.Representatives B δ.val)
    (d : D.Converges) (m : R.Converges) (t : T.Converges),
    SourceRestriction L D R → n.CompatibleMeasures R T → T.CentralMeasures → T.TorusMeasures →
    ∀ O P : Occurrence L D a,
    ∃ (c : (D.tests d).Q →ₗ[ℂ] (R.tests m).Q) (b : O.tests.Q →ₗ[ℂ] (T.tests t).Q)
      (b' : P.tests.Q →ₗ[ℂ] (T.tests t).Q),
      (∀ (p : L.regular) x, (R.tests m).eval p.val (c x) = (D.tests d).eval (L.ambient p) x) ∧
      (∀ f : SchwartzBruhat (rationalPoints G), ∃ g : SchwartzBruhat (rationalPoints M),
        (∀ y, g y = L.chart.constant D.ω f y) ∧ c ((D.tests d).classOf f) = (R.tests m).classOf g) ∧
      O.Restriction d m t Q c b ∧ P.Restriction d m t Q c b' ∧
      ∀ U U' Z, (O.matching d).IsTransfer U → (P.matching d).IsTransfer U' →
        (a.matching m t Q).IsTransfer Z → b.comp U = Z.comp c ∧ b'.comp U' = Z.comp c

end Langlands.Endoscopy.SimultaneousTransfer
