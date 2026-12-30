import Langlands.Stabilization.Geometric.LocalSourceMaps
import Langlands.Stabilization.Geometric.LocalStableAdaptation
import Langlands.Stabilization.Geometric.LocalParabolicFibre
import Langlands.Stabilization.Ordinary.Local.EllipticUnipotentGermComparison
import Langlands.Stabilization.Ordinary.Local.EllipticUnipotentStableGermSupport

/-! # Central top terms from the elliptic quotient of a unipotent fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.TranslatedUnipotent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {Z J K : Type} {T : TranslatedUnipotent X Z J} {laws : DescentLaws.{0}}
  (I : T.InductionTable laws K) (z : Z)

theorem InductionTable.parabolic_map :
    parabolicFibre (T.centre z) I.levi laws =
      (Submodule.span ℂ (T.basis z '' T.par)).map (T.centre z).distributions.subtype := by
  rw [I.parabolicFibre_eq, Submodule.map_span, image_image]
  rfl

theorem InductionTable.parabolic_span (x : (T.centre z).distributions)
    (hx : x.val ∈ parabolicFibre (T.centre z) I.levi laws) :
    x ∈ Submodule.span ℂ (T.basis z '' T.par) := by
  rw [I.parabolic_map] at hx
  obtain ⟨y, hy, he⟩ := hx
  exact (show y = x from Subtype.ext he) ▸ hy

omit [CharZero F] in
theorem rowGermCoord_eq_regularCoord (T : TranslatedUnipotent X Z J)
    {g : Dist M.tests →ₗ[ℂ] Dist X.tests}
    (h : LinearMap.range g ≤ supportedOn X.tests (T.centre z).index {(T.centre z).c})
    (i : M.tests.Index) (j : J) :
    rowGermCoord (T.basis z) (g (M.tests.eval i)) j =
      regularCoord (T.supportBasis z) h i j := by
  have hx : g (M.tests.eval i) ∈ (T.centre z).distributions := by
    rw [T.supported]
    exact h ⟨_, rfl⟩
  rw [rowGermCoord, dite_eq_left hx]
  rfl

variable [Fintype J]

/-- Indices allowed by stable support modulo induction, after adapting the
complementary vectors to the stable dual. -/
def stableLabels (T : TranslatedUnipotent X Z J) (R : StableSource X) (z : Z) : Set J :=
  T.par ∪ {j | ((T.adapt R).basis z j).val ∈ stableDual X.tests (sourceRows X R)}

theorem InductionTable.stable_span (R : StableSource X) (x : (T.centre z).distributions)
    (hx : x.val ∈ parabolicFibre (T.centre z) I.levi laws ⊔
      stableSourceOver X R ((T.centre z).param.fibre (T.centre z).c)) :
    x ∈ Submodule.span ℂ ((T.adapt R).basis z '' T.stableLabels R z) := by
  obtain ⟨y, hy, w, hw, he⟩ := Submodule.mem_sup.mp hx
  change y ∈ parabolicFibre ((T.adapt R).centre z) (I.adapt R).levi laws at hy
  rw [(I.adapt R).parabolic_map z] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  let b : ((T.adapt R).centre z).distributions := ⟨w, hw.1⟩
  let P := Submodule.span ℂ ((T.adapt R).basis z '' T.stableLabels R z)
  have ha' : a ∈ P := by
    apply Submodule.span_mono (image_mono (show (T.adapt R).par ⊆ T.stableLabels R z
      from subset_union_left)) ha
  have hb : b ∈ P := T.adapt_span R z b hw.2
  rw [← show a + b = x from Subtype.ext he]
  exact P.add_mem ha' hb

variable {t : LocalTriplet X} {L : SourceLevi X M} {D : GermCentre M}
  {H : Type} [Fintype H] {gE g : Dist M.tests →ₗ[ℂ] Dist X.tests}
  {N : Type} {Y : N → SourceSpace F} (A : ∀ i, SourceLevi M (Y i))
  [Finite K] {r : RowLaws.{0}} (B : T.InductionTable r.toDescentLaws K)

omit [Fintype J] in
set_option maxHeartbeats 800000 in
/-- Apply the elliptic comparison with germ selection restricted to strictly
earlier triplets. No comparison of all top coordinates is used. -/
theorem InductionTable.ordinaryTop_of_elliptic
    (cmp : EllipticUnipotentGermComparisonStatement)
    {P : ComparisonDomain} {Q : GermPairDomain} (C : ComparisonInputs t L)
    (proper : L.L.IsProper) (cm : M.D.Coherent) (cx : X.D.Coherent)
    (lm : M.LeviCover Y A) (lx : X.LeviCover B.M B.levi)
    (ind : ∀ i, HasInducedComparisonRows C P (A i))
    (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    (dev : OnPriorTriplets (PairedDevelopments P Q) t.kind t.dimSC)
    (reg : ∀ f ∈ X.elliptic, ∀ p ∈ L.L.regular, EllipticAt M.α p.val →
      weightedDefect C (M.tests.eval p) f = 0)
    (eqs : EquisingularExpansion L false M.tests.eval {C.E.integral C.stable, C.invariant.integral})
    (gen : D.distributions ≤ Submodule.span ℂ (cuspidalComparisonGenerators P C r.toDescentLaws))
    {m : H → GermPairTerm P Q t L D}
    (exp : PairedGermExpansion C (T.centre z) m gE g) :
    T.OrdinaryTop Q t L D gE g (T.centre z) := by
  have ig : OnPriorTriplets (GermPairAssertion Q) t.kind t.dimSC :=
    prior_germs_of_comparison ih.1 dev
  have hi : LocalInductionHypotheses (GermPairAssertion (priorPairs Q t.kind t.dimSC)) t L := by
    constructor
    · exact fun s hs L' C' D' U' gE' g' hc hq => ig s hs L' C' D' U' gE' g' hc hq.2
    · intro N L' _ C' D' U' gE' g' hc hq
      exact False.elim ((lt_irrefl _) (tripletRank_lt_of_tripletPrior hq.1))
  have he := (cmp C D (T.centre z) P (priorPairs Q t.kind t.dimSC) r A B.levi
    proper cm cx lm lx ind ih hi reg eqs gen H (fun i => priorPairTerm (m i)) gE g exp).2
  refine .central z exp.1.1 exp.2.1 ?_
  intro j hj
  filter_upwards [he] with i h
  rw [← T.rowGermCoord_eq_regularCoord z, ← T.rowGermCoord_eq_regularCoord z]
  exact h.2 J (T.basis z) T.par (B.parabolic_span z) j hj

set_option maxHeartbeats 800000 in
/-- Apply elliptic stable support on the regular stable rows. In the adapted
basis this kills every nonstable coordinate outside the parabolic set. -/
theorem InductionTable.principalTop_of_elliptic
    (supp : EllipticUnipotentStableGermSupportStatement)
    {P : StabilityDomain} {Q : StableGermDomain} (S : StableInputs t L) (W : LocalSystemB X)
    (proper : L.L.IsProper) (lm : M.LeviCover Y A) (lx : X.LeviCover B.M B.levi)
    (ind : ∀ i (u : (A i).L.regular), (A i).L.ambient u ∈ L.L.regular →
      Nonempty (StableRegularDescent S W r.toDescentLaws (A i) u))
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (dev : OnPriorTriplets (StableDevelopments P Q) t.kind t.dimSC)
    (reg : ∀ f ∈ X.elliptic ⊓ stableKernel X.tests (sourceRows X S.ambient),
      ∀ p ∈ L.L.regular, EllipticAt M.α p.val →
        S.integral W (sourceStableRow S.levi p).val f = 0)
    (eqs : S.Equisingular W)
    (gen : stableSourceOver M S.levi (D.param.fibre D.c) ≤
      Submodule.span ℂ (cuspidalStabilityGenerators P S W D r.toDescentLaws))
    {m : H → StableGermTerm P Q S D}
    (exp : PrincipalExpansion S W D (T.centre z) m g) :
    (T.adapt S.ambient).PrincipalTop Q S D g (T.centre z) := by
  have ig : OnPriorTriplets (StableGermAssertion Q) t.kind t.dimSC :=
    prior_stable_germs_of_stability ih.1 dev
  have hi : LocalInductionHypotheses (StableGermAssertion (priorStable Q t.kind t.dimSC)) t L := by
    constructor
    · exact fun s hs L' S' W' D' U' g' hc hq => ig s hs L' S' W' D' U' g' hc hq.2
    · intro N L' _ S' W' D' U' g' hc hq
      exact False.elim ((lt_irrefl _) (tripletRank_lt_of_tripletPrior hq.1))
  have he := (supp S W D (T.centre z) P (priorStable Q t.kind t.dimSC) r A B.levi
    proper lm lx ind ih hi reg eqs gen H (fun i => priorStableTerm (m i)) g exp).1
  have hg : ∀ x, g x ∈ (T.centre z).distributions := GermCentre.Expansion.mem exp
  refine .central z hg ?_
  intro j hj hn
  filter_upwards [he] with i h
  have hz := h.2 J ((T.adapt S.ambient).basis z) (T.stableLabels S.ambient z)
    (B.stable_span z S.ambient) j (fun h' => h'.elim hj hn)
  simp only [rowGermCoord, dite_eq_left (hg _)] at hz
  exact hz

end Langlands.Stabilization.Geometric.TranslatedUnipotent
