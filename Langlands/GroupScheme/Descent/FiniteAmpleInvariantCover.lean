import Langlands.GroupScheme.Descent.FpqcInvariantOpenGluing
import Langlands.GroupScheme.Descent.FpqcSchemeSolutionGeometry
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Invariant quasi-affine covers along finite flat covers -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.GroupScheme.Descent
namespace Datum

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)

/-- Every point of the relation scheme has a reversed point. -/
theorem exists_point_symm (r : D.relationScheme) :
    ∃ r' : D.relationScheme, D.source r' = D.target r ∧ D.target r' = D.source r := by
  obtain ⟨σ, hs, ht⟩ := D.relation_symm _ (𝟙 _)
  refine ⟨σ r, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hs]
    rfl
  · rw [← Scheme.Hom.comp_apply, ht]
    rfl

/-- Two points of the relation scheme with matching endpoints have a composite point. -/
theorem exists_point_trans (r r' : D.relationScheme) (h : D.target r = D.source r') :
    ∃ r'' : D.relationScheme, D.source r'' = D.source r ∧ D.target r'' = D.target r' := by
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback r r' h
  obtain ⟨τ, hs, ht⟩ := D.relation_trans _ (pullback.fst D.target D.source)
    (pullback.snd D.target D.source) pullback.condition
  refine ⟨τ z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply, hz]
  · rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply, hz']

/-- The points all of whose related points lie in a given set. -/
def coreSet (U : Set G.X.left) : Set G.X.left :=
  (D.source '' (D.target ⁻¹' Uᶜ))ᶜ

theorem mem_coreSet {U : Set G.X.left} {x : G.X.left} :
    x ∈ D.coreSet U ↔ ∀ r : D.relationScheme, D.source r = x → D.target r ∈ U := by
  simp only [coreSet, Set.mem_compl_iff, Set.mem_image, Set.mem_preimage, not_exists, not_and]
  constructor
  · intro h r hr
    by_contra hU
    exact h r hU hr
  · intro h r hU hr
    exact hU (h r hr)

theorem coreSet_subset (U : Set G.X.left) : D.coreSet U ⊆ U := by
  intro x hx
  obtain ⟨r, hs, ht⟩ := D.relation_refl _ (𝟙 _)
  have h := (D.mem_coreSet).mp hx (r x) (by rw [← Scheme.Hom.comp_apply, hs]; rfl)
  rwa [← Scheme.Hom.comp_apply, ht] at h

/-- The core of a set is saturated for the relation. -/
theorem source_preimage_coreSet (U : Set G.X.left) :
    D.source ⁻¹' D.coreSet U = D.target ⁻¹' D.coreSet U := by
  ext r
  simp only [Set.mem_preimage, D.mem_coreSet]
  constructor
  · intro h r' hr'
    obtain ⟨r'', hs, ht⟩ := D.exists_point_trans r r' hr'.symm
    rw [← ht]
    exact h r'' hs
  · intro h r' hr'
    obtain ⟨s, hss, hst⟩ := D.exists_point_symm r
    obtain ⟨t, hts, htt⟩ := D.exists_point_trans s r' (hst.trans hr'.symm)
    rw [← htt]
    exact h t (hts.trans hss)

theorem isOpen_coreSet [IsFinite p] {U : Set G.X.left} (hU : IsOpen U) :
    IsOpen (D.coreSet U) := by
  rw [coreSet, isOpen_compl_iff]
  exact D.source.isClosedMap _ (hU.isClosed_compl.preimage D.target.continuous)

/-- The core of an open set, as an open subscheme. -/
def core [IsFinite p] (U : G.X.left.Opens) : G.X.left.Opens :=
  ⟨D.coreSet U, D.isOpen_coreSet U.isOpen⟩

theorem source_preimage_core [IsFinite p] (U : G.X.left.Opens) :
    D.source ⁻¹ᵁ D.core U = D.target ⁻¹ᵁ D.core U :=
  TopologicalSpace.Opens.ext (D.source_preimage_coreSet U)

/-- The points related to a given point form a finite set when the cover is finite. -/
theorem finite_orbit [IsFinite p] (x : G.X.left) :
    (D.target '' (D.source ⁻¹' {x})).Finite :=
  (D.source.finite_preimage_singleton x).image _

/-- Along a finite cover, every point of a noetherian group scheme with an ample line bundle
lies in an invariant quasi-affine open. -/
theorem exists_invariantQuasiAffineOpens_of_ample [IsFinite p] [IsNoetherian G.X.left]
    (L : LineBundle G.X.left) (hL : L.IsAmple) (x : G.X.left) :
    ∃ i : D.InvariantQuasiAffineOpens, x ∈ i.1 := by
  obtain ⟨U, hU, hEU, -⟩ := exists_isAffineOpen_of_finite_of_ample G.X.left L hL
    (D.target '' (D.source ⁻¹' {x})) ⊤ (D.finite_orbit x) (by simp)
  have hle : D.core U ≤ U := D.coreSet_subset U
  have : IsAffine U.toScheme := hU
  have : CompactSpace (D.core U).toScheme :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  refine ⟨⟨D.core U, Scheme.IsQuasiAffine.of_isImmersion (G.X.left.homOfLE hle),
    D.source_preimage_core U⟩, ?_⟩
  change x ∈ D.coreSet U
  rw [D.mem_coreSet]
  intro r hr
  exact hEU ⟨r, hr, rfl⟩

/-- Along a finite, flat and surjective morphism of affine schemes, a datum on a noetherian
group scheme with an ample line bundle has a scheme solution. -/
def schemeSolutionOfAmple [IsAffine B] [IsAffine S] [IsFinite p] [Flat p] [Surjective p]
    [IsNoetherian G.X.left] (L : LineBundle G.X.left) (hL : L.IsAmple) : SchemeSolution D :=
  InvariantQuasiAffineOpens.schemeSolution D (D.exists_invariantQuasiAffineOpens_of_ample L hL)

/-- Along a finite, flat and surjective morphism of affine schemes, a datum on a noetherian
smooth, separated group scheme of finite type with an ample line bundle has a solution with
the same four properties. -/
theorem exists_solution_of_ample [IsAffine B] [IsAffine S] [IsFinite p] [Flat p]
    [Surjective p] [IsNoetherian G.X.left] (L : LineBundle G.X.left) (hL : L.IsAmple)
    (hsm : Smooth G.X.hom) (hsep : IsSeparated G.X.hom)
    (hlft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom) :
    ∃ t : Solution D, Smooth t.obj.X.hom ∧ IsSeparated t.obj.X.hom ∧
      LocallyOfFiniteType t.obj.X.hom ∧ QuasiCompact t.obj.X.hom :=
  (D.schemeSolutionOfAmple L hL).exists_fpqcSolution hsm hsep hlft hqc

end Datum

/-- Along a finite, flat and surjective morphism of affine schemes, every Čech datum on a
noetherian smooth, separated group scheme of finite type that carries an ample line bundle has
a solution whose structure morphism is smooth, separated, locally of finite type and
quasi-compact. -/
def FiniteAmpleGroupSchemeDescentStatement : Prop :=
  ∀ (B S : Scheme.{u}) [IsAffine B] [IsAffine S] (p : S ⟶ B) [IsFinite p] [Flat p]
    [Surjective p] (G : GroupScheme S) [IsNoetherian G.X.left] (L : LineBundle G.X.left),
    L.IsAmple → Smooth G.X.hom → IsSeparated G.X.hom → LocallyOfFiniteType G.X.hom →
      QuasiCompact G.X.hom →
      ∀ D : Datum p G, ∃ t : Solution D, Smooth t.obj.X.hom ∧ IsSeparated t.obj.X.hom ∧
        LocallyOfFiniteType t.obj.X.hom ∧ QuasiCompact t.obj.X.hom

theorem finiteAmpleGroupSchemeDescent : FiniteAmpleGroupSchemeDescentStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ L hL hsm hsep hlft hqc D ↦
    D.exists_solution_of_ample L hL hsm hsep hlft hqc

end Langlands.GroupScheme.Descent
