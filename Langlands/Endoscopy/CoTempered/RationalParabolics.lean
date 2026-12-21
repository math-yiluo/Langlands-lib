import Langlands.Endoscopy.CoTempered.DynamicModel
import Langlands.GroupScheme.Rational.StandardParabolicClassificationProof
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # The classical system of rational parabolic point images -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open Aubert.General.RepresentedParabolic
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    (D : RationalRealization F G)
local notation "S" => Spec (CommRingCat.of F)
local notation "test" => Over.mk (𝟙 S)

/-- All parabolic point images, including the whole group. -/
def parabolics : Set (Subgroup G) :=
  {P | ∃ (Q : GroupScheme S) (p : Q ⟶ D.chart.G), IsParabolicSubgroup p ∧
    ∀ y, y ∈ pointImage p ↔ D.equiv y ∈ P}

/-- A rational conjugate of a standard parabolic in the concrete group. -/
def standardAt (I : Finset D.chart.Roots) (x : D.chart.X) : Subgroup G :=
  (parabolic D.chart.i D.chart.ν I).comap (D.conjugated x).symm.toMonoidHom

theorem mem_standardAt (I : Finset D.chart.Roots) (x y : D.chart.X) :
    D.conjugated x y ∈ D.standardAt I x ↔ y ∈ parabolic D.chart.i D.chart.ν I := by
  change (D.conjugated x).symm (D.conjugated x y) ∈ parabolic D.chart.i D.chart.ν I ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem standardAt_mono (x : D.chart.X) {I J : Finset D.chart.Roots} (h : I ⊆ J) :
    D.standardAt I x ≤ D.standardAt J x := by
  have hle := ((standardParabolicOrder F D.chart.G D.chart.reductive D.chart.T D.chart.i
    D.chart.maximal D.chart.ν D.chart.generic).1 _ _ (rootSet_subset D.chart.i D.chart.ν I)
    (rootSet_subset D.chart.i D.chart.ν J)).1.1
      ((rootSet_subset_iff D.chart.i D.chart.ν I J).2 h)
  exact Subgroup.comap_mono (hle test)

theorem standardAt_top (x : D.chart.X) : D.standardAt ⊤ x = ⊤ := by
  have htop : parabolic D.chart.i D.chart.ν (⊤ : Finset D.chart.Roots) = ⊤ := by
    change (standardParabolic D.chart.i D.chart.ν
      (rootSet D.chart.i D.chart.ν (Finset.univ : Finset D.chart.Roots))).carrier test = ⊤
    rw [rootSet_univ, (standardParabolicEndpoints F D.chart.G D.chart.reductive D.chart.T
      D.chart.i D.chart.maximal D.chart.ν D.chart.generic).2.2.1]
    rfl
  rw [standardAt, htop, Subgroup.comap_top]

theorem standardAt_mem (I : Finset D.chart.Roots) (x : D.chart.X) :
    D.standardAt I x ∈ D.parabolics := by
  obtain ⟨⟨ζ, hζ⟩, hcompare⟩ := standardCocharacter F D.chart.G D.chart.reductive
    D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic _
    (rootSet_subset D.chart.i D.chart.ν I)
  let χ := CommGroupScheme.groupHom ζ ≫ D.chart.i
  obtain ⟨Q, _, _, p, _, _, hp, _, _, _, he, _, _⟩ :=
    exists_dynamicParabolicDatum D.chart.reductive (χ ≫ (D.chart.G.innerIso x).hom)
  refine ⟨Q, p, hp, ?_⟩
  change ∀ y : D.chart.X, y ∈ (SubgroupFunctor.range p).carrier test ↔
    D.equiv y ∈ D.standardAt I x
  rw [he]
  intro z
  obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective z
  have h := Dynamic.mem_parabolic_conj χ x (x := y)
  rw [constantPoint_self] at h
  refine h.symm.trans (Iff.trans ?_ (D.mem_standardAt I x y).symm)
  change _ ↔ y ∈ (standardParabolic D.chart.i D.chart.ν
    (rootSet D.chart.i D.chart.ν I)).carrier test
  rw [(hcompare ζ hζ).1]

theorem exists_face (J : Set (characterLattice D.chart.T))
    (hJ : J ⊆ simpleRelativeRoots D.chart.i D.chart.ν) :
    ∃ I : Finset D.chart.Roots, rootSet D.chart.i D.chart.ν I = J := by
  refine ⟨Finset.univ.filter (fun a => a.val ∈ J), ?_⟩
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (Finset.mem_filter.mp hb).2
  · intro ha
    exact ⟨⟨a, hJ ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩

theorem mem_parabolics_iff (P : Subgroup G) :
    P ∈ D.parabolics ↔ ∃ (I : Finset D.chart.Roots) (x : D.chart.X), P = D.standardAt I x := by
  constructor
  · rintro ⟨Q, p, hp, hP⟩
    obtain ⟨χ, hχ⟩ := (parabolicDynamic F D.chart.G D.chart.reductive Q p
      hp.isClosedSubgroup).mp hp
    obtain ⟨J, ⟨g, hg⟩, _⟩ := (standardParabolicClassification F D.chart.G D.chart.reductive
      D.chart.T D.chart.i D.chart.maximal D.chart.ν D.chart.generic).2 χ
    obtain ⟨I, hI⟩ := D.exists_face J.val J.property
    rw [← hI] at hg
    refine ⟨I, g⁻¹, ?_⟩
    ext z
    obtain ⟨y, rfl⟩ := D.equiv.surjective z
    rw [← hP]
    change y ∈ (SubgroupFunctor.range p).carrier test ↔ _
    rw [hχ, hg]
    refine (SubgroupFunctor.mem_rationalPoints_comap_innerIso_hom _ g y).trans ?_
    change _ ↔ (g⁻¹)⁻¹ * D.equiv.symm (D.equiv y) * g⁻¹ ∈ parabolic D.chart.i D.chart.ν I
    rw [ContinuousMulEquiv.symm_apply_apply, inv_inv]
  · rintro ⟨I, x, rfl⟩
    exact D.standardAt_mem I x

variable (E : Type u) [Field E] [TopologicalSpace E] [Algebra F E]

/-- Data for the standard representative of one maximal type. -/
structure StandardModel (J : Finset D.chart.Roots) where
  P : Subgroup G
  proper : P ≠ ⊤
  L : ClassicalLevi E P
  model : L.DynamicModel D
  pointP : ∀ y, y ∈ parabolic D.chart.i D.chart.ν J ↔ D.equiv y ∈ P
  pointM : ∀ y, y ∈ levi D.chart.i D.chart.ν J ↔ D.equiv y ∈ L.M
  pointU : ∀ y, y ∈ unipotent D.chart.i D.chart.ν J ↔ D.equiv y ∈ L.U

variable {D E}
theorem StandardModel.standardAt_eq {J : Finset D.chart.Roots} (B : D.StandardModel E J)
    (x : D.chart.X) : D.standardAt J x = conjugateSubgroup (D.equiv x) B.P := by
  ext z
  obtain ⟨y, rfl⟩ := (D.conjugated x).surjective z
  rw [mem_standardAt, B.pointP, mem_conjugateSubgroup]
  change _ ↔ (D.equiv x)⁻¹ * D.equiv (x * y * x⁻¹) * D.equiv x ∈ B.P
  simp [map_mul, mul_assoc]

theorem StandardModel.standardAt_ne_top {J : Finset D.chart.Roots} (B : D.StandardModel E J)
    (x : D.chart.X) : D.standardAt J x ≠ ⊤ := by
  intro h
  apply B.proper
  apply top_unique
  intro z _
  obtain ⟨y, rfl⟩ := D.equiv.surjective z
  exact (B.pointP y).mp ((D.mem_standardAt J x y).mp (by rw [h]; exact Subgroup.mem_top _))

variable (D E) in
/-- A choice of coordinates for every standard coatom. -/
abbrev CoatomModels := ∀ J : Finset D.chart.Roots, IsCoatom J → D.StandardModel E J

namespace CoatomModels
variable (B : D.CoatomModels E)
include B

/-- Enlarge to a standard coatom before applying maximality on points. -/
theorem maximal_eq (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) P) :
    ∃ w : {J : Finset D.chart.Roots // IsCoatom J} × D.chart.X,
      P = conjugateSubgroup (D.equiv w.2) (B w.1.val w.1.property).P := by
  obtain ⟨I, x, rfl⟩ := (D.mem_parabolics_iff P).mp hP.1.1
  obtain hI | ⟨J, hJ, hIJ⟩ := eq_top_or_exists_le_coatom I
  · exact (hP.1.2 (by rw [hI, standardAt_top])).elim
  have hle := D.standardAt_mono x hIJ
  have hrev := hP.2 ⟨D.standardAt_mem J x, (B J hJ).standardAt_ne_top x⟩ hle
  exact ⟨(⟨J, hJ⟩, x), (le_antisymm hle hrev).trans ((B J hJ).standardAt_eq x)⟩

variable [IsTopologicalGroup G]

/-- The chosen Levi and its scheme data use the same conjugating point. -/
def coordinates (P : Subgroup G) (hP : Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) P) :
    Σ L : ClassicalLevi E P, L.RationalData D := by
  let w := (B.maximal_eq P hP).choose
  let R := B w.1.val w.1.property
  have h : P = conjugateSubgroup (D.equiv w.2) R.P := (B.maximal_eq P hP).choose_spec
  refine h.symm ▸ ⟨R.L.conjugate (D.equiv w.2), ?_⟩
  exact Classical.choice (R.model.nonempty_conjugate w.1.val w.1.property R.pointP R.pointM
    R.pointU w.2)

/-- The full system of rational parabolic points with concrete coordinates at maximal members. -/
def system : ClassicalParabolics E G where
  parabolic := D.parabolics
  levi P h := (B.coordinates P h).1

def realization : B.system.RationalRealization F where
  toRationalRealization := D
  data P h := (B.coordinates P h).2

end CoatomModels
end Langlands.Endoscopy.CoTempered.RationalRealization
