import Langlands.Stabilization.Ordinary.HeightHecke
import Langlands.Stabilization.Geometric.AdmissibleReplacement
import Langlands.Stabilization.Geometric.AdmissiblePolynomialCutProof

/-! # Admissible representatives by separation of Weyl polynomials -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open CategoryTheory MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric GeometricTests
open Langlands.Stabilization.Ordinary.ProjectedTransfer
open Langlands.QuotientIntegration
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.HeightRows

attribute [local instance] Component.pointTopology
attribute [local instance high] Langlands.Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Langlands.Endoscopy.TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character} {T : TransferSetup R ζ}
  {V : Finset (Place F)} {D : TransferData T} {Ts : GeometricTests ζ V}
  {U : GeometricTests T.targetCharacter V}

/-- A multiplier preserving the target space, constant along the stable orbits in each
relevant row and equal to one on rows met by the source support. -/
structure Cut (D : TransferData T) (U : GeometricTests T.targetCharacter V) (X : Set (S.G.Points V)) where
  weight : T.aux.H.Points V → ℂ
  preserves : ∀ g : U.space, (fun y => weight (forgetHeight _ _ y) * g.val y) ∈ U.space
  constant : ∀ j ∈ relevant D V, ∀ r ∈ targetReps T V D.stable (rowTarget D V j),
    ∀ q, weight (targetConj T V r q) = weight (rowTarget D V j).points
  keep : ∀ j ∈ relevant D V, ∀ x ∈ sources D V j, ∀ q, sourceConj T V x q ∈ X →
    weight (rowTarget D V j).points = 1

namespace Cut

variable {X : Set (S.G.Points V)} (m : Cut D U X)

def apply (g : U.space) : U.space := ⟨_, m.preserves g⟩

theorem support (g : U.space) : U.support (m.apply g) ⊆ U.support g := by
  let _ := domainTopology T.central.torus V
  apply Set.image_mono
  apply closure_mono
  intro y hy he
  exact hy (show m.weight _ * g.val y = 0 by rw [he, mul_zero])

/-- The multiplier removes a Weyl fibre even from the topological support. -/
def Avoids (p : Polynomial F) : Prop :=
  let _ := domainTopology T.central.torus V
  ∀ y ∈ closure (Function.support (m.weight ∘ forgetHeight T.central.torus V)),
    T.aux.H.weylTuple V (forgetHeight _ _ y) ≠ localizePolynomial F V p

theorem avoids_support {p : Polynomial F} (hm : m.Avoids p) (g : U.space) :
    localizePolynomial F V p ∉ T.aux.H.weylTuple V '' U.support (m.apply g) := by
  let _ := domainTopology T.central.torus V
  rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
  refine hm y (closure_mono ?_ hy) he
  intro z hz hez
  change m.weight (forgetHeight _ _ z) = 0 at hez
  exact hz (show m.weight _ * g.val z = 0 by rw [hez, zero_mul])

def identity (D : TransferData T) (U : GeometricTests T.targetCharacter V) (X : Set (S.G.Points V)) :
    Cut D U X where
  weight := fun _ => 1
  preserves g := by simpa only [one_mul] using g.property
  constant _ _ _ _ _ := rfl
  keep _ _ _ _ _ _ := rfl

def product (n : Cut D U X) : Cut D U X where
  weight x := m.weight x * n.weight x
  preserves g := by simp only [mul_assoc]; exact m.preserves (n.apply g)
  constant j hj r hr q := by rw [m.constant j hj r hr q, n.constant j hj r hr q]
  keep j hj x hx q h := by rw [m.keep j hj x hx q h, n.keep j hj x hx q h, one_mul]

theorem avoids_product (n : Cut D U X) {p : Polynomial F} (h : m.Avoids p ∨ n.Avoids p) :
    (m.product n).Avoids p := by
  let _ := domainTopology T.central.torus V
  intro y hy
  rcases h with h | h
  · refine h y (closure_mono ?_ hy)
    intro z hz he
    exact hz (congrArg (· * n.weight (forgetHeight _ _ z)) he |>.trans (zero_mul _))
  · refine h y (closure_mono ?_ hy)
    intro z hz he
    exact hz (congrArg (m.weight (forgetHeight _ _ z) * ·) he |>.trans (mul_zero _))

theorem finite {E : Set (Polynomial F)} (hE : E.Finite)
    (h : ∀ p ∈ E, ∃ m : Cut D U X, m.Avoids p) : ∃ m : Cut D U X, ∀ p ∈ E, m.Avoids p := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨identity D U X, by simp⟩
  | @insert p E _ _ ih =>
    obtain ⟨m, hm⟩ := h p (Set.mem_insert _ _)
    obtain ⟨n, hn⟩ := ih fun q hq => h q (Set.mem_insert_of_mem _ hq)
    refine ⟨m.product n, fun q hq => m.avoids_product n ?_⟩
    rcases hq with rfl | hq
    · exact Or.inl hm
    · exact Or.inr (hn q hq)

theorem stable (g : U.space) {j : Row D V} (hj : j ∈ relevant D V) :
    targetStable T V D.stable (rowTarget D V j) (m.apply g).val =
      m.weight (rowTarget D V j).points * targetStable T V D.stable (rowTarget D V j) g.val := by
  unfold targetStable
  rw [mul_left_comm (m.weight _)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  unfold targetClassical
  rw [← integral_const_mul]
  congr 1
  funext q
  unfold extendDomain
  split_ifs with h
  · change m.weight (targetConj T V r q) * _ = _
    rw [m.constant j hj r hr q]
  · rw [mul_zero]

theorem orbital {f : Ts.space} (m : Cut D U (Ts.support f)) {g : U.space}
    (h : OrbitalEquations D V f.val g.val) : OrbitalEquations D V f.val (m.apply g).val := by
  intro j hj
  rw [m.stable g hj, h j hj]
  by_cases h1 : m.weight (rowTarget D V j).points = 1
  · rw [h1, one_mul]
  have hz : ∀ x ∈ sources D V j, sourceOrbital T V D.ordinary x f.val = 0 := by
    intro x hx
    have h0 : ∀ q, extendDomain Z V f.val (sourceConj T V x q) = 0 := by
      intro q
      unfold extendDomain
      split_ifs with hq
      · by_contra hne
        apply h1
        apply m.keep j hj x hx q
        let _ := domainTopology Z V
        exact ⟨_, subset_closure (show _ ∈ Function.support f.val from hne), rfl⟩
      · rfl
    simp [sourceOrbital, sourceClassical, h0]
  rw [Finset.sum_eq_zero (fun x hx => by rw [hz x hx, mul_zero]), mul_zero]

end Cut

/-- Geometric separation at the given set of places. A single obstruction to
admissibility can be excluded by a multiplier retaining the rows meeting an
admissible source support. -/
def Separates (D : TransferData T) (Ts : GeometricTests ζ V)
    (U : GeometricTests T.targetCharacter V) : Prop :=
  ∀ f ∈ Ts.adm, ∀ p : Polynomial F,
    p = 0 ∨ (IntegralOutside F V p ∧ ¬ UnitOutside F V p.trailingCoeff) →
    ∃ m : Cut D U (Ts.support f), m.Avoids p

private theorem degree_bound (G : GlobalKGroup F) (w : V) :
    ∃ d : ℕ, ∀ x : G.Points V, (G.weylTuple V x w).natDegree ≤ d := by
  let H := G.localGroup w.val
  let _ := H.finite
  let _ := Fintype.ofFinite H.Index
  let d (i : H.Index) := (weylPolynomial (H.component i).reductive 1).natDegree
  refine ⟨Finset.univ.sup d, fun x => ?_⟩
  apply Polynomial.natDegree_map_le.trans
  have h : ∀ (i : H.Index) (y : (H.component i).points),
      (weylPolynomial (H.component i).reductive y).natDegree = d i := by
    intro i y
    let _ := (H.component i).reductive.isAffineHom
    let _ := (H.component i).reductive.smooth
    unfold d weylPolynomial
    rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]
  exact (h (x.1 w) (x.2 w)).le.trans (Finset.le_sup (f := d) (Finset.mem_univ (x.1 w)))

private theorem bounds {G : GlobalKGroup F} {Y : GlobalCentralTorus G} {χ : Y.Character}
    {W : GeometricTests χ V} (hr : Y.WeylRegularity V) (ht : W.CompactModTorus) (g : W.space) :
    CompactCoefficientBounds F V (G.weylTuple V '' W.support g) := by
  let _ := domainTopology Y V
  obtain ⟨K, hk, hs⟩ := ht g
  intro n
  let c (y : Y.Domain V) (w : V) := (G.weylTuple V (forgetHeight Y V y) w).coeff n
  have hc : Continuous c := continuous_pi fun w => (continuous_apply n).comp (hr.1 w)
  refine ⟨c '' K, hk.image hc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, t, rfl⟩ := hs x hx
  rw [hr.2 y t]
  exact ⟨y, hy, rfl⟩

/-- Only finitely many obstructions to admissibility occur on the support of a given
auxiliary test. Removing them simultaneously preserves the orbital equations. -/
theorem admissible_equations (v : FinitePlace F) (hv : Sum.inr v ∈ V)
    (hr : T.central.torus.WeylRegularity V) (ht : U.CompactModTorus) (hs : Separates D Ts U)
    {f : Ts.space} (hf : f ∈ Ts.adm) {g : U.space} (hg : OnTarget T V g.val)
    (h : OrbitalEquations D V f.val g.val) :
    ∃ g' ∈ U.adm, OnTarget T V g'.val ∧ OrbitalEquations D V f.val g'.val := by
  let C := T.aux.H.weylTuple V '' U.support g
  let w : V := ⟨Sum.inr v, hv⟩
  obtain ⟨n, hn⟩ := degree_bound T.aux.H w
  have hb : ∃ d : ℕ, ∀ y ∈ C, (y w).natDegree ≤ d := by
    refine ⟨n, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hn x
  have hfin := (admissiblePolynomialCut F V U.arch v hv C (bounds hr ht g) hb).1
  let E : Set (Polynomial F) := insert 0 {p | (localizePolynomial F V p ∈ C ∧
    IntegralOutside F V p) ∧ ¬ UnitOutside F V p.trailingCoeff}
  have hE : E.Finite := (hfin.sep _).insert 0
  obtain ⟨m, hm⟩ := Cut.finite (D := D) (U := U) (X := Ts.support f) hE fun p hp =>
    hs f hf p (hp.imp id fun h => ⟨h.1.2, h.2⟩)
  refine ⟨m.apply g, ?_, ?_, m.orbital h⟩
  · refine ⟨U.arch, ?_, ?_⟩
    · have h0 := m.avoids_support (hm 0 (Set.mem_insert _ _)) g
      have he : localizePolynomial F V 0 = 0 := by
        funext i
        exact Polynomial.map_zero (algebraMap F (placeCompletion F i.val))
      rw [he] at h0
      exact h0
    · intro p hp hi
      by_contra hu
      have hc : localizePolynomial F V p ∈ C := Set.image_mono (m.support g) hp
      exact m.avoids_support (hm p (Or.inr ⟨⟨hc, hi⟩, hu⟩)) g hp
  · intro x hx
    change m.weight _ * g.val x = 0
    rw [hg x hx, mul_zero]

/-- One sufficient local separation criterion. For a given bad polynomial it suffices to
separate its coefficient sequence from the rows meeting the source support at one place
admitting Weyl cutoffs. The choice of place may vary with the obstruction. -/
theorem separates_of_clopen (hr : T.central.torus.WeylRegularity V)
    (hs : ∀ f ∈ Ts.adm, ∀ p : Polynomial F,
      p = 0 ∨ (IntegralOutside F V p ∧ ¬ UnitOutside F V p.trailingCoeff) →
      ∃ w : V, U.WeylCutoffs w ∧
        (∀ j ∈ relevant D V, ∀ r ∈ targetReps T V D.stable (rowTarget D V j), ∀ q,
          T.aux.H.weylCoefficients V w (targetConj T V r q) =
            T.aux.H.weylCoefficients V w (rowTarget D V j).points) ∧
        ∃ E : Set (ℕ → placeCompletion F w.val), IsClopen E ∧
          (fun n => (localizePolynomial F V p w).coeff n) ∉ E ∧
          ∀ j ∈ relevant D V, ∀ x ∈ sources D V j, ∀ q, sourceConj T V x q ∈ Ts.support f →
            T.aux.H.weylCoefficients V w (rowTarget D V j).points ∈ E) : Separates D Ts U := by
  intro f hf p hp
  obtain ⟨w, hcut, hconst, E, he, hbad, hkeep⟩ := hs f hf p hp
  let _ := domainTopology T.central.torus V
  let J := T.aux.H.weylCoefficients V w
  let Y := (J ∘ forgetHeight T.central.torus V) ⁻¹' E
  let m : Cut D U (Ts.support f) := {
    weight := fun x => if J x ∈ E then 1 else 0
    preserves := by
      intro g
      have h : (fun y => (if J (forgetHeight _ _ y) ∈ E then 1 else 0) * g.val y) =
          Y.indicator g.val := by
        funext y
        by_cases hy : J (forgetHeight _ _ y) ∈ E
        · rw [ite_eq_left hy, one_mul, Set.indicator_of_mem (show y ∈ Y from hy)]
        · rw [ite_eq_right hy, zero_mul, Set.indicator_of_notMem (show y ∉ Y from hy)]
      rw [h]
      exact hcut E he g
    constant := by
      intro j hj r hrep q
      unfold J
      rw [hconst j hj r hrep q]
    keep := fun j hj x hx q hq => ite_eq_left (hkeep j hj x hx q hq) }
  refine ⟨m, ?_⟩
  intro y hy hybad
  have hc : IsClosed Y := he.isClosed.preimage (hr.1 w)
  have hsub : Function.support (m.weight ∘ forgetHeight T.central.torus V) ⊆ Y := by
    intro z hz
    by_contra hn
    exact hz (ite_eq_right (show J (forgetHeight _ _ z) ∉ E from hn))
  have hmem : (fun n => (T.aux.H.weylTuple V (forgetHeight _ _ y) w).coeff n) ∈ E :=
    closure_minimal hsub hc hy
  rw [hybad] at hmem
  exact hbad hmem

section Application

variable {Db : DistributionBasis ζ V Ts} {c : ProperClass S V} (A : RealizedTransfer Db c)
  (harch : ∀ w, Sum.inl w ∈ V)

/-- Construction of admissible lifts from pointwise separation on the two height domains. -/
theorem admissibleLift (H : A.data.Hypotheses) (v : FinitePlace F) (hv : Sum.inr v ∈ V)
    (hr : A.setup.central.torus.WeylRegularity V) (ht : A.tests.CompactModTorus)
    (hs : Separates A.data Ts A.tests) (hl : Function.Surjective A.src)
    (htl : ∀ g : A.tests.space, OnTarget A.setup V g.val → g ∈ LinearMap.range A.tgt)
    (hrows : A.rows = relevant A.data V)
    (hsrc : ∀ a, (A.src a).val = sourceRealize A.setup V harch a)
    (htgt : ∀ b, (A.tgt b).val = targetRealize A.setup V harch b)
    (hS : SourceRowStatement) (hT : TargetRowStatement) (hc : ImageCompatible A.setup)
    (hσs : ∀ w : V, SigmaFiniteQuotients (A.data.ordinary.atPlace w.val).measures)
    (hσt : ∀ w : V, SigmaFiniteQuotients (A.data.stable.atPlace w.val).measures) :
    A.AdmissibleLift H := by
  intro f hf
  obtain ⟨a, rfl⟩ := hl f
  obtain ⟨b, hb⟩ := A.data.existsAt H A.good a
  have hg : OnTarget A.setup V (A.tgt b).val := by
    rw [htgt]
    exact targetRealize_onTarget _ _ _ _
  have he : OrbitalEquations A.data V (A.src a).val (A.tgt b).val := by
    rw [hsrc, htgt]
    exact equations_of_transfer A harch hS hT hc hσs hσt hb
  obtain ⟨g, hg', hOn, he'⟩ := admissible_equations v hv hr ht hs hf hg he
  obtain ⟨b', rfl⟩ := htl g hOn
  refine ⟨a, ⟨A.tgt b', hg', ?_⟩, rfl⟩
  rw [A.compatible.pull_match H hb, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub]
  apply A.compatible.target
  rw [hrows]
  intro j hj
  rw [map_sub, hT A.data V harch hσt j hj, hT A.data V harch hσt j hj,
    ← htgt, ← htgt, he' j hj, he j hj, sub_self]

/-- Both geometric existence conditions from transfer, lifting, separation and the row formulas. -/
theorem hasTransfer_of_separates (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F)) (H : A.data.Hypotheses)
    (v : FinitePlace F) (hv : Sum.inr v ∈ V) (hr : A.setup.central.torus.WeylRegularity V)
    (ht : A.tests.CompactModTorus) (hs : Separates A.data Ts A.tests)
    (hl : Function.Surjective A.src)
    (htl : ∀ g : A.tests.space, OnTarget A.setup V g.val → g ∈ LinearMap.range A.tgt)
    (hrows : A.rows = relevant A.data V)
    (hsrc : ∀ a, (A.src a).val = sourceRealize A.setup V harch a)
    (htgt : ∀ b, (A.tgt b).val = targetRealize A.setup V harch b)
    (hS : SourceRowStatement) (hT : TargetRowStatement) (hc : ImageCompatible A.setup)
    (hσs : ∀ w : V, SigmaFiniteQuotients (A.data.ordinary.atPlace w.val).measures)
    (hσt : ∀ w : V, SigmaFiniteQuotients (A.data.stable.atPlace w.val).measures) :
    (A.auxiliary hR hQ hP).HasTransfer :=
  hasTransfer A hR hQ hP H hl (admissibleLift A harch H v hv hr ht hs hl htl hrows hsrc htgt
    hS hT hc hσs hσt)

end Application
open RealizedTests in
/-- Application to the geometric Hecke maps with their lifting statements. -/
theorem HeckeModel.hasTransfer {c : ProperClass S V} (rep : S.RealizedRepresentative c.val.toEell)
    (setup : TransferSetup rep.realization ζ)
    (qs : IsQuasiSplit (setup.aux.H.component setup.aux.index).G)
    (data : TransferData setup) (good : data.exceptional ⊆ V) (harch : ∀ w, Sum.inl w ∈ V)
    (X : HeckeModel Z ζ setup.sourceLevels V harch)
    (Y : HeckeModel setup.central.torus setup.targetCharacter setup.targetLevels V harch)
    (Db : DistributionBasis ζ V X.tests)
    (basis : DistributionBasis setup.targetCharacter V Y.tests) (image : ↥basis.Δ → Option Db.ΔE)
    (hS : SourceRowStatement) (hT : TargetRowStatement)
    (hD : StableDetectionStatement) (N : basis.RegularNormalization) (hc : ImageCompatible setup)
    (hd : ∀ v : V, TorusDensity setup v.val)
    (hσs : ∀ v : V, SigmaFiniteQuotients (data.ordinary.atPlace v.val).measures)
    (hσt : ∀ v : V, SigmaFiniteQuotients (data.stable.atPlace v.val).measures)
    (htorus : ∀ v : V, TorusCoherent (data.stable.atPlace v.val).measures)
    (hN : StableNormalization setup V data.stable N)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F)) (H : data.Hypotheses)
    (v : FinitePlace F) (hv : Sum.inr v ∈ V) (hr : setup.central.torus.WeylRegularity V)
    (hs : Separates data X.tests Y.tests) (hl : LiftStatement F S.G Z ζ setup.sourceLevels V)
    (hl' : LiftStatement F setup.aux.H setup.central.torus setup.targetCharacter setup.targetLevels V) :
    ((transfer rep setup qs data good X Y Db basis image hS hT hD N hc hd hσs hσt htorus hN).auxiliary
      hR hQ hP).HasTransfer :=
  hasTransfer_of_separates
    (transfer rep setup qs data good X Y Db basis image hS hT hD N hc hd hσs hσt htorus hN)
    harch hR hQ hP H v hv hr
    (hecke_compactModTorus _ _ harch Y.center Y.K) hs (source_surjective X hl)
    (fun g hg => (mem_range_target Y hl' g).mpr hg) rfl (source_apply X) (target_apply Y)
    hS hT hc hσs hσt

end Langlands.Stabilization.Ordinary.HeightRows
