import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.Representation.Exponents.RepresentedParabolicFacetGeometry
import Langlands.Representation.Aubert.General.ConjugateParabolic
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.ParabolicSplitComponentCocharacter
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.HomConjugacy

/-! # Realizing classical Levi coordinates by a defining cocharacter -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily
open Aubert.General.RepresentedParabolic
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type u} [Field E] [TopologicalSpace E]
    [Algebra F E] {G : Type u} [Group G] [TopologicalSpace G] {P : Subgroup G}

local notation "S" => Spec (CommRingCat.of F)
local notation "test" => Over.mk (𝟙 S)

namespace ClassicalLevi

/-- A cocharacter with the three specified point subgroups and the positive scalar
action in the specified product coordinates. -/
structure DynamicModel (L : ClassicalLevi E P) (D : RationalRealization F G) where
  χ : (Gm S).toGrp ⟶ D.chart.G
  pointP : ∀ y : D.chart.X, y ∈ (Dynamic.parabolic χ).carrier test ↔ D.equiv y ∈ P
  pointM : ∀ y : D.chart.X, y ∈ (Dynamic.centralizer χ).carrier test ↔ D.equiv y ∈ L.M
  pointU : ∀ y : D.chart.X, y ∈ (Dynamic.unipotent χ).carrier test ↔ D.equiv y ∈ L.U
  scalar : ∀ (m : L.M) (t : Fˣ),
    m.val = D.equiv ((Gm.affinePointsEquiv (𝟙 S)).symm t ≫ χ.hom.hom) →
      L.equiv m = (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) t), 1)

variable {L : ClassicalLevi E P} {D : RationalRealization F G}

/-- The full split component is obtained inside the represented centralizer.
The given cocharacter factors through it, without a change of multiple. -/
theorem DynamicModel.nonempty_rationalData (B : L.DynamicModel D)
    (J : Finset D.chart.Roots) (hJ : IsCoatom J) (x : D.chart.X)
    (hP : ∀ y, y ∈ parabolic D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ P)
    (hM : ∀ y, y ∈ levi D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ L.M)
    (hU : ∀ y, y ∈ unipotent D.chart.i D.chart.ν J ↔ D.conjugated x y ∈ L.U) :
    Nonempty (L.RationalData D) := by
  obtain ⟨Q, M, U, p, l, r, hp, hl, hr, hmul, ep, el, er⟩ :=
    exists_dynamicParabolicDatum D.chart.reductive B.χ
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M hl.isConnectedReductive).1
  have : IsAffineHom M.X.hom := hl.isConnectedReductive.isAffineHom
  have hrep : (Dynamic.centralizer B.χ).IsRepresentedBy (l ≫ p) :=
    ⟨(hl.isClosedSubgroup.comp hp.isClosedSubgroup).mono_overHom, el⟩
  obtain ⟨c, hc⟩ := ha.exists_cocharacter_factor_of_dynamicCentralizer B.χ hrep
  have pointP : ∀ y, y ∈ pointImage p ↔ D.equiv y ∈ P := by
    change ∀ y, y ∈ (SubgroupFunctor.range p).carrier test ↔ D.equiv y ∈ P
    rw [ep]
    exact B.pointP
  have pointM : ∀ y, y ∈ pointImage (l ≫ p) ↔ D.equiv y ∈ L.M := by
    change ∀ y, y ∈ (SubgroupFunctor.range (l ≫ p)).carrier test ↔ D.equiv y ∈ L.M
    rw [el]
    exact B.pointM
  have pointU : ∀ y, y ∈ pointImage (r ≫ p) ↔ D.equiv y ∈ L.U := by
    change ∀ y, y ∈ (SubgroupFunctor.range (r ≫ p)).carrier test ↔ D.equiv y ∈ L.U
    rw [er]
    exact B.pointU
  refine ⟨⟨Q, M, U, A, p, l, r, a, hp, hl, hr, hmul, ha, pointP, pointM, pointU,
    c, ?_, ?_, J, hJ, x, hP, hM, hU⟩⟩
  · intro t
    apply B.scalar
    change D.equiv (splitComponentPointsMap (l ≫ p) a
      (CocharacterUniformizer.cocharacterPoints F A c t)).val = _
    rw [← hc]
    apply congrArg D.equiv
    change (((Gm.affinePointsEquiv (𝟙 S)).symm t ≫ (CommGroupScheme.groupHom c).hom.hom) ≫
      a.hom.hom) ≫ (l ≫ p).hom.hom = _
    simp only [Grp.comp_hom_hom, Category.assoc]
  · rwa [hc]

variable [IsTopologicalGroup G]

/-- Give the conjugate parabolic the original product coordinates after inverse conjugation. -/
def conjugate (L : ClassicalLevi E P) (g : G) : ClassicalLevi E (conjugateSubgroup g P) where
  M := conjugateSubgroup g L.M
  U := conjugateSubgroup g L.U
  decomp := L.decomp.conjugate g
  closed := isClosed_conjugateSubgroup g L.closed
  k := L.k
  pos := L.pos
  H := L.H
  equiv := (conjugationEquiv g (mem_conjugateSubgroup g L.M)).trans L.equiv

namespace DynamicModel

omit [IsTopologicalGroup G] in
private theorem conjugate_mem (D : RationalRealization F G)
    (H : Subgroup G) (x y : D.chart.X) :
    D.conjugated x y ∈ conjugateSubgroup (D.equiv x) H ↔ D.equiv y ∈ H := by
  rw [mem_conjugateSubgroup]
  change (D.equiv x)⁻¹ * D.equiv (x * y * x⁻¹) * D.equiv x ∈ H ↔ _
  simp [map_mul, mul_assoc]

/-- The conjugated cocharacter still gives the same scalar in the transported coordinates. -/
def conjugate (B : L.DynamicModel D) (x : D.chart.X) :
    (L.conjugate (D.equiv x)).DynamicModel D where
  χ := B.χ ≫ (D.chart.G.innerIso x).hom
  pointP := by
    intro z
    obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective z
    have h := Dynamic.mem_parabolic_conj B.χ x (x := y)
    rw [constantPoint_self] at h
    exact h.symm.trans ((B.pointP y).trans (conjugate_mem D P x y).symm)
  pointM := by
    intro z
    obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective z
    have h := Dynamic.mem_centralizer_conj B.χ x (x := y)
    rw [constantPoint_self] at h
    exact h.symm.trans ((B.pointM y).trans (conjugate_mem D L.M x y).symm)
  pointU := by
    intro z
    obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective z
    have h := Dynamic.mem_unipotent_conj B.χ x (x := y)
    rw [constantPoint_self] at h
    exact h.symm.trans ((B.pointU y).trans (conjugate_mem D L.U x y).symm)
  scalar := by
    intro m t hm
    change L.equiv (conjugationEquiv (D.equiv x)
      (mem_conjugateSubgroup (D.equiv x) L.M) m) = _
    apply B.scalar
    change (D.equiv x)⁻¹ * m.val * D.equiv x = _
    rw [hm, Grp.comp_hom_hom, ← Category.assoc,
      comp_innerIso_hom, constantPoint_self]
    simp [map_mul, mul_assoc]

/-- Standard comparison at one coatom gives rational data for every rational conjugate. -/
theorem nonempty_conjugate (B : L.DynamicModel D)
    (J : Finset D.chart.Roots) (hJ : IsCoatom J)
    (hP : ∀ y, y ∈ parabolic D.chart.i D.chart.ν J ↔ D.equiv y ∈ P)
    (hM : ∀ y, y ∈ levi D.chart.i D.chart.ν J ↔ D.equiv y ∈ L.M)
    (hU : ∀ y, y ∈ unipotent D.chart.i D.chart.ν J ↔ D.equiv y ∈ L.U) (x : D.chart.X) :
    Nonempty ((L.conjugate (D.equiv x)).RationalData D) :=
  (B.conjugate x).nonempty_rationalData J hJ x
    (fun y => (hP y).trans (conjugate_mem D P x y).symm)
    (fun y => (hM y).trans (conjugate_mem D L.M x y).symm)
    (fun y => (hU y).trans (conjugate_mem D L.U x y).symm)

end DynamicModel
end ClassicalLevi
end Langlands.Endoscopy.CoTempered
