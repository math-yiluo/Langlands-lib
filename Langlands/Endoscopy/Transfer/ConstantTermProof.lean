import Langlands.Endoscopy.Transfer.ConstantTerm
import Langlands.Endoscopy.Transfer.MatchingProof
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer

/-! # Proof of the normalized constant-term statement for one matching pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u v

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F} {Y V : StableSpace F}

private theorem restrictStable (W : TargetLevi Y V) (p : W.W.up.regular) (g : Y.tests.Test) :
    V.tests.orbital p.val (targetConstant W g) = Y.tests.orbital (W.W.up.ambient p) g :=
  StableRestriction.evaluation W.W Y.s V.s Y.coherent stableCovariance stableClassRestriction
    p g (targetConstant W g) (fun r =>
      auxiliaryOrbit auxiliaryTorus leviJacobian leviDiscriminant Y.H Y.J V.H V.J
        Y.θ Y.φ V.θ V.φ Y.E V.E W.W Y.S V.S W.character W.measures Y.s V.s r g
        (targetConstant W g) (fun _ => rfl))

private theorem normalized (conversion : MatchingStatement.{u}) (B : LocalMatching X Y)
    (f : X.tests.Test) (g : Y.tests.Test) :
    Matches B.A f g ↔ ∀ p : B.N.rows Y.E,
      Y.tests.orbital p.val g = (B.A.matching X.d Y.s B.reps).row p f :=
  ((conversion X.G Y.H Y.J X.α Y.θ Y.φ B.N X.D Y.E Y.S B.A B.measures).2.2
    X.d Y.s B.reps).2.1 f g

private theorem sumRow (A B : Tests.{u,u}) (f : A.Test) (k : B.Test)
    (a : A.Index →₀ ℂ) (b : B.Index →₀ ℂ) (w : A.Index → B.Index →₀ ℂ)
    (c : A.Q →ₗ[ℂ] B.Q) (ck : c (A.classOf f) = B.classOf k)
    (hw : ∀ i ∈ a.support, ∀ x,
      A.eval i x = Finsupp.linearCombination ℂ B.eval (w i) (c x))
    (wt : b = Finsupp.linearCombination ℂ w a) :
    Finsupp.linearCombination ℂ A.orbital a f = Finsupp.linearCombination ℂ B.orbital b k := by
  have eq (T : Tests.{u,u}) (d : T.Index →₀ ℂ) (t : T.Test) :
      Finsupp.linearCombination ℂ T.orbital d t =
        Finsupp.linearCombination ℂ T.eval d (T.classOf t) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    rfl
  rw [eq, eq B, ← ck, wt, Finsupp.linearCombination_linearCombination,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hw i hi]

private theorem commonRow (conversion : MatchingStatement.{u}) {B : LocalMatching X Y}
    {f : X.tests.Test} {g : Y.tests.Test} (h : Matches B.A f g) (D : RelevantLevi B V)
    (p : Regular V.φ) (hp : p ∈ D.target.W.commonRows B.N D.lower.N) :
    V.tests.orbital p (targetConstant D.target g) = D.row f p hp.1 := by
  obtain ⟨hl, reg, ha⟩ := hp
  let q : D.target.W.up.regular := ⟨p, reg⟩
  let δ : B.N.rows Y.E := ⟨D.target.W.up.ambient q, ha⟩
  obtain ⟨c, ⟨ev, ct⟩, _⟩ := D.source.measures.descent X.d D.M.d
    leviJacobian leviDiscriminant parabolicOrbit parabolicTest leviSeparation
  obtain ⟨k, hk, ck⟩ := ct f
  have eq : k = sourceConstant D.source f := by
    ext y
    exact hk y
  rw [eq] at ck
  have disc : DiscriminantConjugacyStatement.{u} := by
    intro F _ _ _ _ _ G _ _ α x r
    exact sqrtDiscriminant_conj α x r
  obtain ⟨w, hw, wt⟩ := D.compatible.sourceRow X.d D.M.d D.source.measures B.measures.source
    normClass leviClassDescent leviCentralizer disc orbitalCharacter c ev q hl ha
    (B.reps δ) (D.lower.reps ⟨p, hl⟩)
  refine (restrictStable D.target q g).trans (((normalized conversion B f g).mp h δ).trans ?_)
  exact sumRow X.tests D.M.tests f (sourceConstant D.source f)
    (B.A.coeff δ.val (B.reps δ)) (D.lower.A.coeff q.val (D.lower.reps ⟨p, hl⟩)) w c ck hw wt

omit [CharZero F] in
private theorem classOf_dense {s : Set (Regular V.φ)} (hd : Dense s) (lc : StableLocal V)
    {f g : V.tests.Test} (h : ∀ p ∈ s, V.tests.orbital p f = V.tests.orbital p g) :
    V.tests.classOf f = V.tests.classOf g := by
  have eq : (fun p : Regular V.φ => V.tests.orbital p f) =
      (fun p : Regular V.φ => V.tests.orbital p g) :=
    Continuous.ext_on hd (lc f).continuous (lc g).continuous (fun p hp => h p hp)
  exact (V.tests.classOf_eq_iff f g).mpr (congrFun eq)

private theorem extendMatch (conversion : MatchingStatement.{u}) {B : LocalMatching X Y}
    {f : X.tests.Test} {g : Y.tests.Test} (h : Matches B.A f g) (D : RelevantLevi B V)
    (hd : Dense (D.target.W.commonRows B.N D.lower.N)) (lc : StableLocal V) :
    D.hasTransfer f ↔ Matches D.lower.A (sourceConstant D.source f)
      (targetConstant D.target g) := by
  refine ⟨?_, fun hm => ⟨_, hm⟩⟩
  rintro ⟨k, hk⟩
  have hk' := (normalized conversion D.lower _ _).mp hk
  have he : V.tests.classOf (targetConstant D.target g) = V.tests.classOf k :=
    classOf_dense hd lc fun p hp => (commonRow conversion h D p hp).trans (hk' ⟨p, hp.1⟩).symm
  apply (normalized conversion D.lower _ _).mpr
  exact fun p => ((V.tests.classOf_eq_iff _ _).mp he p.val).trans (hk' p)

private theorem emptyRow (conversion : MatchingStatement.{u}) {B : LocalMatching X Y}
    {f : X.tests.Test} {g : Y.tests.Test} (h : Matches B.A f g) (W : TargetLevi Y V)
    (empty : ∀ p : W.W.up.regular, W.W.up.ambient p ∈ B.N.rows Y.E →
      B.N.locus Y.E (W.W.up.ambient p) = ∅) :
    ∀ p ∈ W.W.ambientRows B.N, V.tests.orbital p (targetConstant W g) = 0 := by
  rintro p ⟨hp, ha⟩
  let q : W.W.up.regular := ⟨p, hp⟩
  let δ : B.N.rows Y.E := ⟨W.W.up.ambient q, ha⟩
  have hr : (B.reps δ).reps = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    have hm : r.val ∈ B.N.locus Y.E (W.W.up.ambient q) := (B.reps δ).classes.mem ⟨r, hr⟩
    rw [empty q ha] at hm
    exact hm
  refine (restrictStable W q g).trans (((normalized conversion B f g).mp h δ).trans ?_)
  have hz : (B.A.matching X.d Y.s B.reps).coeff δ = 0 := by
    change B.A.coeff δ.val (B.reps δ) = 0
    simp only [Factors.coeff, hr, Finset.sum_empty]
  have zero {A C : Tests.{u,u}} (m : Matching A C) (i : m.regular) (t : A.Test)
      (hi : m.coeff i = 0) : m.row i t = 0 := by
    rw [Matching.row, hi, map_zero, LinearMap.zero_apply]
  exact zero (B.A.matching X.d Y.s B.reps) δ f hz

end

/-- Constant terms of a single matching pair, using the comparison with normalized rows. -/
theorem constantTermOfMatching (conversion : MatchingStatement.{u}) :
    ConstantTermStatement.{u,v} := by
  intro F _ _ _ _ _ X Y V B f g h
  refine ⟨fun D => ⟨commonRow conversion h D, extendMatch conversion h D⟩, ?_, ?_⟩
  · intro I s D w lc hd hex p hp
    rw [map_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm := (extendMatch conversion h (D i.val) (hd _ i.property) lc).mp (hex _ i.property)
    have eq := (normalized conversion (D i.val).lower _ _).mp hm ⟨p, hp _ i.property⟩
    rw [map_smul, smul_eq_mul, eq]
    rfl
  · intro W empty
    have van := emptyRow conversion h W empty
    refine ⟨van, fun hd lc => ?_⟩
    rw [← map_zero V.tests.classOf]
    exact classOf_dense hd lc fun p hp => (van p hp).trans (map_zero _).symm

/-- Constant terms of a single matching pair: the common-row identity, the extension
criterion, the weighted sum and vanishing for empty ambient matching loci. -/
theorem constantTerm : ConstantTermStatement.{u,v} :=
  constantTermOfMatching matching

end Langlands.Endoscopy.Transfer
