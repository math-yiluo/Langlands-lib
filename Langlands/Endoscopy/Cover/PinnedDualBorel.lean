import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport
import Langlands.GroupScheme.Absolute.GeometricBorelBaseChange
import Langlands.Ngo.PrincipalBorelIdentificationProof
import Langlands.GroupScheme.Rational.RootSubgroupPositive
import Langlands.GroupScheme.Rational.SteinbergRootRepresentatives

/-! # Positive Borels in pinned matrix dual groups

Use the dynamic parabolic for a cocharacter strictly positive on the
simple roots. Pinned isomorphisms identify these parabolics, even when
the chosen cocharacters differ after transport.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Ngo (principalBorel principalBorelHom)
open scoped CategoryTheory.MonObj

universe u v w

namespace Langlands.GroupScheme.SplitPinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (p : SplitPinning G)

theorem isRepresentedBy_positiveBorelHom :
    (Dynamic.parabolic p.positiveGm).IsRepresentedBy (principalBorelHom p) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact Dynamic.Affine.isRepresentedBy_parabolicHom _

theorem isGeometricBorelSubgroup_positiveBorelHom :
    IsGeometricBorelSubgroup (principalBorelHom p) :=
  (Langlands.Ngo.principalBorelIdentification k G p).1

/-- The same inclusion is a Borel after extension of the base field. -/
theorem isBorelSubgroup_baseChange_positiveBorelHom (K : Type u) [Field K] [Algebra k K] :
    IsBorelSubgroup
      ((GroupScheme.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map (principalBorelHom p)) :=
  (p.isGeometricBorelSubgroup_positiveBorelHom.baseChange p.isConnectedReductive
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).1

/-- The chosen maximal torus factors through the positive Borel. -/
theorem isBorelPair_positiveBorelHom : IsBorelPair (principalBorelHom p) p.inclusion :=
  (Langlands.Ngo.principalBorelIdentification k G p).2.1

/-- Every positive root group belongs to the positive Borel on all test schemes. -/
theorem rootSubgroup_le_positiveBorel {a : p.rootIndex} (ha : p.base.IsPos a) :
    RelativeRoot.subgroup p.inclusion (p.rootDatum.root a) ≤
      SubgroupFunctor.range (principalBorelHom p) := by
  rw [p.isRepresentedBy_positiveBorelHom.2]
  exact (RelativeRoot.subgroup_le_dynamicUnipotent p.inclusion p.positiveCocharacter
    ((p.latticePairing_root_positiveCocharacter_pos_iff a).mpr ha)).trans
      (Dynamic.unipotent_le_parabolic p.positiveGm)

namespace Iso

variable {p} {q : SplitPinning H} (f : p.Iso q)

/-- Matching the base gives the same sign on every root, which suffices
for equality of dynamic parabolics. -/
theorem parabolic_positiveGm_comp :
    Dynamic.parabolic (p.positiveGm ≫ f.groupIso.hom) = Dynamic.parabolic q.positiveGm := by
  rw [positiveGm, positiveGm, f.cocharacter_comp]
  have hsign (α : characterLattice q.torus) (hα : α ∈ relativeRoots q.inclusion) :
      0 ≤ latticePairing q.torus α
        (cocharacterLattice.congr f.torusIso p.positiveCocharacter) ↔
      0 ≤ latticePairing q.torus α q.positiveCocharacter := by
    obtain ⟨a, rfl⟩ : ∃ a, q.rootDatum.root a = α := by
      rw [← Set.mem_range, q.isRootDatum.2.1]
      exact hα
    exact f.positiveCocharacter_nonneg_iff a
  have h := relativeRootSignInclusions k H q.isConnectedReductive q.torus q.inclusion
    (q.isMaximalTorus.isMaximalSplitTorus q.isSplitTorus)
  exact le_antisymm ((h _ _).1.mpr fun α hα => (hsign α hα).mp)
    ((h _ _).1.mpr fun α hα => (hsign α hα).mpr)

theorem isRepresentedBy_positiveBorelHom_comp :
    (Dynamic.parabolic q.positiveGm).IsRepresentedBy (principalBorelHom p ≫ f.groupIso.hom) := by
  have h := p.isRepresentedBy_positiveBorelHom.comp_iso f.groupIso
  have heq : (Dynamic.parabolic p.positiveGm).comap f.groupIso.inv =
      Dynamic.parabolic q.positiveGm := by
    rw [← f.parabolic_positiveGm_comp]
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      (Dynamic.parabolic_eq_comap_of_iso (p.positiveGm ≫ f.groupIso.hom) f.groupIso.symm).symm
  rwa [heq] at h

/-- The restriction of the pinned isomorphism to the positive Borels. -/
def positiveBorelIso : principalBorel p ≅ principalBorel q :=
  f.isRepresentedBy_positiveBorelHom_comp.isoOfIsRepresentedBy q.isRepresentedBy_positiveBorelHom

theorem positiveBorelIso_hom_comp :
    f.positiveBorelIso.hom ≫ principalBorelHom q = principalBorelHom p ≫ f.groupIso.hom :=
  f.isRepresentedBy_positiveBorelHom_comp.isoOfIsRepresentedBy_hom_comp
    q.isRepresentedBy_positiveBorelHom

theorem map_positiveBorelHom (x : rationalPoints (principalBorel p)) :
    rationalPoints.map f.groupIso.hom (rationalPoints.map (principalBorelHom p) x) =
      rationalPoints.map (principalBorelHom q) (rationalPoints.map f.positiveBorelIso.hom x) := by
  have h := congrArg (fun z => x ≫ z.hom.hom) f.positiveBorelIso_hom_comp.symm
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

end Iso

end Langlands.GroupScheme.SplitPinning

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b b' : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (D : PinnedDualGroup P b L)

/-- Complex points of the positive Borel in the given matrix coordinates. -/
def positiveBorelMatrices : Subgroup (ComplexGL L.n) :=
  (D.matrix.comp (rationalPoints.map (principalBorelHom D.pinning))).range

theorem positiveBorelMatrices_le_dual : D.positiveBorelMatrices ≤ L.dual := by
  rintro _ ⟨x, rfl⟩
  exact D.matrix_mem_group _

theorem torusEmbedding_mem_positiveBorelMatrices (t : SplitDual F K T) :
    D.torusEmbedding t ∈ D.positiveBorelMatrices := by
  obtain ⟨i, hi⟩ := D.pinning.isBorelPair_positiveBorelHom.2.2
  refine ⟨rationalPoints.map i (D.torusPoint t), ?_⟩
  simp only [torusEmbedding, MonoidHom.comp_apply, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, hi]

theorem rootEmbedding_mem_positiveBorelMatrices {a : I} (ha : a ∈ b.support)
    (c : Multiplicative ℂ) : D.rootEmbedding a c ∈ D.positiveBorelMatrices := by
  rw [D.rootEmbedding_of_mem ha, MonoidHom.comp_apply]
  let i : D.pinning.base.support := ⟨_, D.mem_pinning_base ha⟩
  have h := D.pinning.rootSubgroup_le_positiveBorel
    (D.pinning.base.isPos_of_mem_support i.property) _
    ((D.pinning.normalizedSimpleRootParametrizations i).toRootParametrization.rationalPoint_mem
      c.toAdd)
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp h
  exact ⟨x, congrArg D.matrix hx⟩

/-- Compute the target Borel image using the source of a pinned isomorphism. -/
theorem positiveBorelMatrices_eq_range {G : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (φ : p.Iso D.pinning) :
    D.positiveBorelMatrices = (D.matrix.comp ((rationalPoints.map φ.groupIso.hom).comp
      (rationalPoints.map (principalBorelHom p)))).range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨rationalPoints.map φ.positiveBorelIso.inv x, ?_⟩
    have h : rationalPoints.map φ.positiveBorelIso.hom
        (rationalPoints.map φ.positiveBorelIso.inv x) = x := by
      rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
        ← Grp.comp_hom_hom, CategoryTheory.Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, φ.map_positiveBorelHom, h]
    rfl
  · rintro _ ⟨x, rfl⟩
    exact ⟨rationalPoints.map φ.positiveBorelIso.hom x,
      congrArg D.matrix (φ.map_positiveBorelHom x).symm⟩

variable {D} {D' : PinnedDualGroup P b' L} {g : L.dual} {ω : P.weylGroup}
  {φ : D'.pinning.Iso D.pinning}

/-- The conjugator on the full matrix groups carries the positive Borel to
the new one, with no further choice of representative. -/
theorem IsTransport.positiveBorelMatrices_eq (h : IsTransport D D' g ω φ) :
    D'.positiveBorelMatrices = D.positiveBorelMatrices.map (MulAut.conj g.val).toMonoidHom := by
  rw [D.positiveBorelMatrices_eq_range φ, MonoidHom.map_range]
  unfold positiveBorelMatrices
  apply congrArg MonoidHom.range
  exact MonoidHom.ext fun x => h.matrix_eq (rationalPoints.map (principalBorelHom D'.pinning) x)

end PinnedDualGroup

variable [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)} {s : W → ComplexGL L.n}
  {D : PinnedDualGroup P b L} {D' : PinnedDualGroup P b' L}

/-- The pinned Weil section normalizes the matrix Borel. -/
theorem IsPinnedWeilSection.map_positiveBorelMatrices
    (hs : IsPinnedWeilSection P b L q D s) (w : W) :
    D.positiveBorelMatrices.map (MulAut.conj (s w)).toMonoidHom = D.positiveBorelMatrices := by
  obtain ⟨θ, hθ, _⟩ := hs.pinned w
  refine Eq.trans ?_ (D.positiveBorelMatrices_eq_range θ).symm
  rw [PinnedDualGroup.positiveBorelMatrices, MonoidHom.map_range]
  apply congrArg MonoidHom.range
  exact MonoidHom.ext fun x => (hθ (rationalPoints.map (principalBorelHom D.pinning) x)).symm

/-- For two algebraic pinnings with a common section, the torus comparison
is precisely the condition for fixed simultaneous transport, assuming
conjugacy of compatible splittings. -/
theorem IsPinnedWeilSection.torusComparison_iff
    (hc : PinnedDualGroup.SplittingConjugacyStatement.{u,v,w})
    (hs : IsPinnedWeilSection P b L q D s) (hs' : IsPinnedWeilSection P b' L q D' s) :
    (∃ (g₀ : L.dual) (ω₀ : P.weylGroup), ∀ t,
      D'.torusEmbedding t = g₀.val * D.torusEmbedding (weylOnDual P ω₀ t) * g₀.val⁻¹) ↔
    ∃ (g : L.dual) (ω : P.weylGroup),
      (∀ w, s w * g.val = g.val * s w) ∧
      D'.positiveBorelMatrices = D.positiveBorelMatrices.map (MulAut.conj g.val).toMonoidHom ∧
      (∀ a, a ∈ b'.support ↔ P.weylGroupToPerm ω a ∈ b.support) ∧
      (∀ t, D'.torusEmbedding t = g.val * D.torusEmbedding (weylOnDual P ω t) * g.val⁻¹) ∧
      ∀ a ∈ b'.support, ∀ c, D'.rootEmbedding a c =
        g.val * D.rootEmbedding (P.weylGroupToPerm ω a) c * g.val⁻¹ := by
  constructor
  · intro hT
    obtain ⟨g, ω, φ, hg, h⟩ := hc F K T I P b b' W q L D D' s hs hs' hT
    exact ⟨g, ω, hg, h.positiveBorelMatrices_eq, h.mem_base_iff, h.torusEmbedding_eq,
      fun _ ha c => h.rootEmbedding_eq ha c⟩
  · rintro ⟨g, ω, _, _, _, hT, _⟩
    exact ⟨g, ω, hT⟩

/-- The input to comparison of cover embeddings can be tested on the two
torus embeddings when the pinned section is common. -/
theorem IsPinnedWeilSection.relatedPinnings_iff
    (hc : PinnedDualGroup.SplittingConjugacyStatement.{u,v,w})
    (hs : IsPinnedWeilSection P b L q D s) (hs' : IsPinnedWeilSection P b' L q D' s) :
    RelatedPinnings P b L D.torusEmbedding D.rootEmbedding s b' D'.torusEmbedding
      D'.rootEmbedding s ↔
    ∃ (g₀ : L.dual) (ω₀ : P.weylGroup), ∀ t,
      D'.torusEmbedding t = g₀.val * D.torusEmbedding (weylOnDual P ω₀ t) * g₀.val⁻¹ := by
  constructor
  · rintro ⟨g, ω, _, hT, _, _⟩
    exact ⟨g, ω, hT⟩
  · intro hT
    obtain ⟨g, ω, hg, _, hb, ht, hx⟩ := (hs.torusComparison_iff hc hs').mp hT
    exact ⟨g, ω, hb, ht, hx, fun w => by rw [← hg w, mul_inv_cancel_right]⟩

end Langlands.Endoscopy.Cover
