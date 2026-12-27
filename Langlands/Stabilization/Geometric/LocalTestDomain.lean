import Langlands.Stabilization.Geometric.LocalStableSourceGerms
import Langlands.Stabilization.Ordinary.Local.ParabolicTransferProof
import Langlands.Endoscopy.SimultaneousTransfer.TowerIncidence

/-! # Central translates and the domains of the local epsilon maps -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local.Weighted Ordinary.Local Ordinary.TestRestrictions
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {Z J : Type} {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The translated unipotent bases over the indicated central representatives.
The parabolic subset is common to all translates. -/
structure TranslatedUnipotent (X : SourceSpace F) (Z J : Type) where
  lift : Z → Subgroup.center (rationalPoints X.G)
  centre : Z → GermCentre X
  fibre : ∀ z, (centre z).param.fibre (centre z).c = {(lift z).val}
  basis : ∀ z, Module.Basis J ℂ (centre z).distributions
  par : Set J

namespace TranslatedUnipotent

variable (T : TranslatedUnipotent X Z J) (q : H →ₗ[ℂ] X.tests.Q)

/-- Evaluation of the translated basis on a test through its orbital class. -/
def orb (z : Z) (j : J) : H →ₗ[ℂ] ℂ := (T.basis z j).val.comp q

/-- The parabolic restriction on tests. -/
abbrev zeroSpace := localZero (T.orb q) T.par

/-- The restriction using the entire unipotent basis. -/
abbrev doubleZeroSpace := localDoubleZero (T.orb q)

/-- The domain for the principal stable difference. -/
def unsZeroSpace (R : StableSource X) : Submodule ℂ H :=
  T.zeroSpace q ⊓ (stableKernel X.tests (sourceRows X R)).comap q

theorem mem_zeroSpace {f : H} :
    f ∈ T.zeroSpace q ↔ ∀ z j, j ∈ T.par → (T.basis z j).val (q f) = 0 :=
  mem_unipotentKernel

theorem zeroSpace_comap :
    T.zeroSpace q = (T.zeroSpace LinearMap.id).comap q := by
  ext f
  rw [Submodule.mem_comap, T.mem_zeroSpace, T.mem_zeroSpace]
  rfl

theorem doubleZeroSpace_le : T.doubleZeroSpace q ≤ T.zeroSpace q :=
  localDoubleZero_le _ _

/-- Express the full restriction as local vanishing of regular orbital integrals,
independent of the choice of the translated bases. -/
theorem mem_doubleZeroSpace {f : H} :
    f ∈ T.doubleZeroSpace q ↔ ∀ z, ∀ᶠ i in classFilter (T.centre z).index (T.centre z).c,
      X.tests.eval i (q f) = 0 := by
  rw [doubleZeroSpace, mem_localDoubleZero]
  refine forall_congr' fun z => ?_
  change _ ↔ q f ∈ vanishing X.tests (classFilter (T.centre z).index (T.centre z).c)
  rw [← regularNear_singleton, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  change _ ↔ ∀ d ∈ geometricAt X.tests
    (regularNear X.tests (T.centre z).index {(T.centre z).c}), d (q f) = 0
  rw [← (T.centre z).distributions_eq]
  constructor
  · intro h d hd
    let e := (Module.Dual.eval ℂ X.tests.Q (q f)).comp (T.centre z).distributions.subtype
    have he : e = 0 := (T.basis z).ext fun j => h j
    exact LinearMap.congr_fun he ⟨d, hd⟩
  · exact fun h j => h _ (T.basis z j).property

theorem doubleZeroSpace_comap :
    T.doubleZeroSpace q = (T.doubleZeroSpace LinearMap.id).comap q := by
  ext f
  rw [Submodule.mem_comap, T.mem_doubleZeroSpace, T.mem_doubleZeroSpace]
  rfl

theorem unsZeroSpace_comap (R : StableSource X) :
    T.unsZeroSpace q R = (T.unsZeroSpace LinearMap.id R).comap q := by
  rw [unsZeroSpace, T.zeroSpace_comap]
  rfl

theorem supported (z : Z) : (T.centre z).distributions =
    supportedOn X.tests (T.centre z).index {(T.centre z).c} := by
  rw [(T.centre z).distributions_eq, regularNear_singleton]
  exact geometricAt_classFilter _ _ ordinaryShalikaLaws _

/-- The very same basis in the support submodule used for the ordinary top term. -/
def supportBasis (z : Z) :
    Module.Basis J ℂ (supportedOn X.tests (T.centre z).index {(T.centre z).c}) :=
  (T.basis z).map (LinearEquiv.ofEq _ _ (T.supported z))

section TopTerms

variable [Fintype J] [CharZero F] {t : LocalTriplet X} {L : SourceLevi X M}
  {D : GermCentre M} {gE g : Dist M.tests →ₗ[ℂ] Dist X.tests}

/-- The parabolic hypothesis of the ordinary central alternative on the larger
test space. Only elliptic germ comparisons have to be supplied. -/
theorem ordinaryCentral {Q : GermPairDomain} (z : Z)
    (hE : LinearMap.range gE ≤ supportedOn X.tests (T.centre z).index {(T.centre z).c})
    (h : LinearMap.range g ≤ supportedOn X.tests (T.centre z).index {(T.centre z).c})
    (hell : ∀ j ∉ T.par, ∀ᶠ i in sourceRegularNear L D,
      regularCoord (T.supportBasis z) hE i j = regularCoord (T.supportBasis z) h i j)
    {f : H} (hf : f ∈ T.zeroSpace q) :
    SourceTopTerms Q t L D (T.centre z) gE g (q f) := by
  refine .central (T.supportBasis z) hE h T.parᶜ hell ?_
  intro j hj
  rw [supportBasis, Module.Basis.map_apply]
  exact (T.mem_zeroSpace q).mp hf z j (not_not.mp hj)

/-- The central alternative for the principal stable term uses just the parabolic
restriction. Its application to stable coordinates also uses instability. -/
theorem stableCentral {Q : StableGermDomain} {S : StableInputs t L} (z : Z)
    (h : ∀ x, g x ∈ (T.centre z).distributions)
    (hell : ∀ j ∉ T.par, (T.basis z j).val ∉ stableDual X.tests (sourceRows X S.ambient) →
      ∀ᶠ i in sourceRegularNear L D,
        (T.basis z).repr ⟨g (sourceStableRow S.levi i).val, h _⟩ j = 0)
    {f : H} (hf : f ∈ T.unsZeroSpace q S.ambient) :
    StableSourceTopTerms Q S D (T.centre z) g (q f) ∧
      q f ∈ stableKernel X.tests (sourceRows X S.ambient) :=
  ⟨.central (T.basis z) h T.parᶜ hell
    (fun j hj => (T.mem_zeroSpace q).mp hf.1 z j (not_not.mp hj)), hf.2⟩

end TopTerms

variable [CharZero F] {laws : DescentLaws.{0}} {P : Type*}

/-- Compatibility of the ordinary bases with induction. Each parabolic label is
induced from an elliptic one, and induction of any lower basis vector is a linear
combination of parabolic labels. These are identities before restriction of tests. -/
structure InductionTable (T : TranslatedUnipotent X Z J) (laws : DescentLaws.{0})
    (P : Type*) where
  M : P → SourceSpace F
  levi : ∀ p, SourceLevi X (M p)
  proper : ∀ p, (levi p).L.IsProper
  K : P → Type
  lower : ∀ p, TranslatedUnipotent (M p) Z (K p)
  lifts : ∀ p z, (levi p).L.chart.j ((lower p).lift z).val = (T.lift z).val
  covers : ∀ j ∈ T.par, ∃ p k, k ∉ (lower p).par ∧ ∀ z, (T.basis z j).val =
    ((levi p).constant laws).dualMap ((lower p).basis z k).val
  induces : ∀ p z k, ((levi p).constant laws).dualMap ((lower p).basis z k).val ∈
    Submodule.span ℂ ((fun j => (T.basis z j).val) '' T.par)

namespace InductionTable

variable {T} (I : T.InductionTable laws P)

abbrev near (z : Z) (p : P) : Filter (I.M p).tests.Index :=
  classFilter ((I.lower p).centre z).index ((I.lower p).centre z).c

abbrev constant (p : P) : H →ₗ[ℂ] (I.M p).tests.Q :=
  ((I.levi p).constant laws).comp q

theorem spansInduced : SpansInduced (fun p => (I.M p).tests) (I.constant q) I.near
    (T.orb q) T.par := by
  intro z
  have eq (p : P) : geometricAt (I.M p).tests (I.near z p) =
      ((I.lower p).centre z).distributions := by
    rw [GermCentre.distributions_eq, regularNear_singleton]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨p, k, -, hk⟩ := I.covers j hj
    refine Submodule.mem_iSup_of_mem p ?_
    rw [eq]
    refine ⟨_, ((I.lower p).basis z k).property, ?_⟩
    rw [orb, hk]
    rfl
  · refine iSup_le fun p => ?_
    rw [eq]
    let B := ((I.lower p).centre z).distributions
    let e := (I.constant q p).dualMap.comp B.subtype
    have hb : ⊤ ≤ (Submodule.span ℂ (T.orb q z '' T.par)).comap e := by
      rw [← ((I.lower p).basis z).span_eq, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hk := Submodule.mem_map_of_mem (f := q.dualMap) (I.induces p z k)
      rw [Submodule.map_span, image_image] at hk
      exact hk
    rintro _ ⟨d, hd, rfl⟩
    exact hb (Submodule.mem_top (x := (⟨d, hd⟩ : B)))

/-- At each prescribed translate, all the proper constant terms have zero
ordinary germ exactly on the parabolically restricted tests. -/
theorem zero_iff {f : H} :
    f ∈ T.zeroSpace q ↔ ∀ z p, ∀ᶠ i in I.near z p,
      (I.M p).tests.eval i (I.constant q p f) = 0 :=
  (parabolicVanishing H Z J P _ _ _ _ _ (I.spansInduced q)).1 f

/-- Vanishing at a singular auxiliary class follows from regular matching of
the transferred constant term and the parabolic test restriction. -/
theorem singular_zero {f : H} (hf : f ∈ T.zeroSpace q) (z : Z) (p : P)
    {B : Tests.{0,0}} {G : Filter B.Index} {m : Matching (I.M p).tests B}
    {U : H →ₗ[ℂ] B.Q} (hr : RowsNear m (I.near z p) G) (hd : Detects B G m.regular)
    (hm : MatchesNear m G (I.constant q p) U) {δ : Dist B} (hδ : δ ∈ geometricAt B G) :
    δ (U f) = 0 :=
  (parabolicVanishing H Z J P _ _ _ _ _ (I.spansInduced q)).2
    f hf z p B G m U hr hd hm δ hδ

end InductionTable
end TranslatedUnipotent
end Langlands.Stabilization.Geometric
