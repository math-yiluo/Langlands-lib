import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.Rational.CrossTorusRootTransport
import Langlands.GroupScheme.Rational.SteinbergRootMapUniqueness
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.GroupScheme.Dynamic.AffineRepresentability

/-! # Changing the pinning of a pinned complex dual group

Comparison of two pinned dual groups realized in the same matrix L-group, as in
Langlands–Shelstad §2.6.1 (change of Γ-splitting by a Γ-invariant conjugator) and §2.6.2 (change
of the Borel subgroup by a Weyl element). A pinned isomorphism transports the normalized simple
root maps; from a transport of pinned dual groups one obtains `Cover.RelatedPinnings`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v w

namespace Langlands.GroupScheme

/-- Character values of the image of a torus point under a morphism of tori are the values of
the pulled-back characters. -/
theorem characterValues_map_groupHom {k : Type u} [Field k]
    {S S' : CommGroupScheme (Spec (CommRingCat.of k))} (e : S ⟶ S')
    (x : rationalPoints S.toGrp) (χ : characterLattice S') :
    characterValues (rationalPoints.map (CommGroupScheme.groupHom e) x) (Multiplicative.ofAdd χ) =
      characterValues x (Multiplicative.ofAdd (e ≫ χ)) := by
  rw [characterValues_eq_affinePointsEquiv, characterValues_eq_affinePointsEquiv,
    rationalPoints.map_apply]
  rfl

namespace SplitPinning

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {p : SplitPinning G} {q : SplitPinning H}

namespace Iso

variable (θ : p.Iso q)

/-- The simple root of `q` matched with a simple root of `p`. -/
def simpleIndex (a : p.base.support) : q.base.support :=
  ⟨θ.indexEquiv a, (θ.simple_iff a).mp a.property⟩

@[simp] theorem simpleIndex_val (a : p.base.support) :
    (θ.simpleIndex a : q.rootIndex) = θ.indexEquiv a :=
  rfl

/-- The roots of `q` evaluated at a torus point are the matched roots of `p` at its image. -/
theorem charValue_root (a : p.rootIndex) {Z : Over (Spec (CommRingCat.of k))}
    (t : Z ⟶ q.torus.X) :
    VectorGroup.charValue (q.rootDatum.root (θ.indexEquiv a)) Z t =
      VectorGroup.charValue (p.rootDatum.root a) Z
        (t ≫ (CommGroupScheme.groupHom θ.torusIso.inv).hom.hom) := by
  rw [← θ.root_eq a]
  simp only [VectorGroup.charValue, Category.assoc]
  rfl

/-- The torus inclusion of `q` is the transport of that of `p`. -/
theorem inclusion_eq :
    CommGroupScheme.groupHom θ.torusIso.inv ≫ p.inclusion ≫ θ.groupIso.hom = q.inclusion := by
  rw [θ.square, ← Category.assoc]
  change CommGroupScheme.groupHom (θ.torusIso.inv ≫ θ.torusIso.hom) ≫ q.inclusion = q.inclusion
  rw [CategoryTheory.Iso.inv_hom_id]
  exact Category.id_comp _

/-- On rational points, the pinned isomorphism intertwines the torus inclusions. -/
theorem map_inclusion (x : rationalPoints p.torus.toGrp) :
    rationalPoints.map θ.groupIso.hom (rationalPoints.map p.inclusion x) =
      rationalPoints.map q.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) x) := by
  have h := congrArg (fun f => x ≫ f.hom.hom) θ.square
  simp only [rationalPoints.map_apply]
  simpa only [Grp.comp_hom_hom, Category.assoc] using h

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of k) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

/-- A normalized simple-root map of `p` followed by a pinned isomorphism is a normalized
simple-root map of the matched simple root of `q`. -/
def mapNormalized {a : p.base.support} (x : p.NormalizedRootParametrization a) :
    q.NormalizedRootParametrization (θ.simpleIndex a) where
  hom := x.hom ≫ θ.groupIso.hom
  represents := by
    have h := x.represents.comp_iso θ.groupIso
    have hc := RelativeRoot.subgroup_comap_of_transport θ.torusIso.symm θ.groupIso.symm
      (RelativeRoot.inverse_transport_square θ.torusIso θ.groupIso θ.square)
      (q.rootDatum.root (θ.indexEquiv a.val))
    have hr : characterLattice.congr θ.torusIso.symm (q.rootDatum.root (θ.indexEquiv a.val)) =
        p.rootDatum.root a.val := by
      rw [← θ.root_eq a.val]
      exact (characterLattice.congr θ.torusIso).symm_apply_apply _
    rw [hr] at hc
    show (RelativeRoot.subgroup q.inclusion (q.rootDatum.root (θ.indexEquiv a.val))).IsRepresentedBy
      (x.hom ≫ θ.groupIso.hom)
    rw [← hc]
    exact h
  isClosedSubgroup := x.isClosedSubgroup.comp_iso θ.groupIso
  torus_equivariant T t c := by
    have h := congrArg (fun y => y ≫ θ.groupIso.hom.hom.hom)
      (x.torus_equivariant T (t ≫ (CommGroupScheme.groupHom θ.torusIso.inv).hom.hom) c)
    simp only [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc] at h
    have hsq : t ≫ q.inclusion.hom.hom =
        t ≫ (CommGroupScheme.groupHom θ.torusIso.inv).hom.hom ≫ p.inclusion.hom.hom ≫
          θ.groupIso.hom.hom.hom := by
      have h0 := congrArg (fun f => t ≫ f.hom.hom) θ.inclusion_eq
      simpa only [Grp.comp_hom_hom, Category.assoc] using h0.symm
    change (t ≫ q.inclusion.hom.hom) *
        (VectorGroup.scalarPoint (CommRingCat.of k) T c ≫ x.hom.hom.hom ≫
          θ.groupIso.hom.hom.hom) * (t ≫ q.inclusion.hom.hom)⁻¹ =
      VectorGroup.scalarPoint (CommRingCat.of k) T
        (VectorGroup.charValue (q.rootDatum.root (θ.indexEquiv a.val)) T t * c) ≫
          x.hom.hom.hom ≫ θ.groupIso.hom.hom.hom
    rw [hsq, θ.charValue_root a.val t]
    exact h
  derivative := by
    change Lie.targetMapLinear (x.hom ≫ θ.groupIso.hom) (CommRingCat.of k)
        (VectorGroup.standardEpsilon k) = q.pinning.rootVector (θ.simpleIndex a)
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, x.derivative]
    exact θ.rootVector_eq a

/-- The normalized simple-root maps of `q` are those of `p` followed by the pinned isomorphism. -/
theorem normalizedSimpleRootParametrizations_hom (a : p.base.support) :
    (q.normalizedSimpleRootParametrizations (θ.simpleIndex a)).hom =
      (p.normalizedSimpleRootParametrizations a).hom ≫ θ.groupIso.hom := by
  rw [Subsingleton.elim (q.normalizedSimpleRootParametrizations (θ.simpleIndex a))
    (θ.mapNormalized (p.normalizedSimpleRootParametrizations a))]
  rfl

/-- On rational points, a pinned isomorphism carries the normalized simple-root map of `a` to
that of the matched simple root. -/
theorem map_rationalPoint (a : p.base.support) (c : k) :
    rationalPoints.map θ.groupIso.hom
        ((p.normalizedSimpleRootParametrizations a).toRootParametrization.rationalPoint c) =
      (q.normalizedSimpleRootParametrizations (θ.simpleIndex a)).toRootParametrization.rationalPoint
        c := by
  have h := θ.normalizedSimpleRootParametrizations_hom a
  simp only [rationalPoints.map_apply, RootParametrization.rationalPoint,
    RootParametrization.point, NormalizedRootParametrization.toRootParametrization, h]
  rw [Grp.comp_hom_hom, Category.assoc]

end Iso

end SplitPinning

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

section

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b b' : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

/-- `D'` is the transport of `D` by the matrix `g` and the Weyl element `ω`, through the pinned
isomorphism `φ`: on matrices, `D'` is `g`-conjugate to `D` along `φ`, and the identifications of
the two dual tori with `Hom(Y, ℂ^×)` differ by `ω`. -/
structure IsTransport (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L) (g : L.dual)
    (ω : P.weylGroup) (φ : D'.pinning.Iso D.pinning) : Prop where
  matrix_eq : ∀ h, D'.matrix h = g.val * D.matrix (rationalPoints.map φ.groupIso.hom h) * g.val⁻¹
  datum_eq : ∀ χ : characterLattice D.pinning.torus,
    D'.datum.weightMap ((characterLattice.congr φ.torusIso).symm χ) =
      ω.val.toHom.coweightMap (D.datum.weightMap χ)

variable {D : PinnedDualGroup P b L} {D' : PinnedDualGroup P b' L} {g : L.dual}
  {ω : P.weylGroup} {φ : D'.pinning.Iso D.pinning}

namespace IsTransport

variable (h : IsTransport D D' g ω φ)
include h

/-- The pinned isomorphism carries the torus point of `t` for `D'` to that of `ω`-transported
`t` for `D`. -/
theorem torusPoint_eq (t : SplitDual F K T) :
    rationalPoints.map (CommGroupScheme.groupHom φ.torusIso.hom) (D'.torusPoint t) =
      D.torusPoint (weylOnDual P ω t) := by
  apply D.pinning.isSplitTorus.eq_of_characterValues_eq
  intro χ
  rw [characterValues_map_groupHom, D'.characterValues_torusPoint,
    D.characterValues_torusPoint, ← characterLattice.congr_symm_apply φ.torusIso χ,
    h.datum_eq χ]
  rfl

/-- The matched simple roots: `φ` and the Weyl element `ω` induce the same matching of the
root indices. -/
theorem indexEquiv_eq (a : D'.pinning.rootIndex) :
    D.datum.indexEquiv (φ.indexEquiv a) = P.weylGroupToPerm ω (D'.datum.indexEquiv a) := by
  have h1 := h.datum_eq (D.pinning.rootDatum.root (φ.indexEquiv a))
  rw [← φ.root_eq a, AddEquiv.symm_apply_apply,
    RootPairing.Hom.root_weightMap_apply _ _ a D'.datum.toHom,
    characterLattice.congr_apply] at h1
  have h2 := RootPairing.Hom.root_weightMap_apply _ _ (φ.indexEquiv a) D.datum.toHom
  rw [← φ.root_eq a, characterLattice.congr_apply] at h2
  rw [h2] at h1
  change P.coroot _ = ω.val.toHom.coweightMap (P.coroot _) at h1
  rw [RootPairing.Hom.coroot_coweightMap_apply] at h1
  have h3 : D'.datum.indexEquiv a = ω.val.toHom.indexEquiv.symm
      (D.datum.indexEquiv (φ.indexEquiv a)) := P.coroot.injective h1
  rw [h3]
  exact (ω.val.toHom.indexEquiv.apply_symm_apply _).symm

/-- The bases are matched by `ω`. -/
theorem mem_base_iff (a : I) : a ∈ b'.support ↔ P.weylGroupToPerm ω a ∈ b.support := by
  have ha := D'.datum.indexEquiv.apply_symm_apply a
  rw [← ha, ← D'.mem_base_iff, φ.simple_iff, D.mem_base_iff, h.indexEquiv_eq]

/-- The torus embeddings are related by `g` and `ω`. -/
theorem torusEmbedding_eq (t : SplitDual F K T) :
    D'.torusEmbedding t = g.val * D.torusEmbedding (weylOnDual P ω t) * g.val⁻¹ := by
  change D'.matrix (rationalPoints.map D'.pinning.inclusion (D'.torusPoint t)) =
    g.val * D.matrix (rationalPoints.map D.pinning.inclusion
      (D.torusPoint (weylOnDual P ω t))) * g.val⁻¹
  rw [h.matrix_eq, φ.map_inclusion, h.torusPoint_eq t]

/-- The simple root homomorphisms are related by `g` and the matching `ω` of simple coroots. -/
theorem rootEmbedding_eq {a : I} (ha : a ∈ b'.support) (c : Multiplicative ℂ) :
    D'.rootEmbedding a c = g.val * D.rootEmbedding (P.weylGroupToPerm ω a) c * g.val⁻¹ := by
  have hω : P.weylGroupToPerm ω a ∈ b.support := (h.mem_base_iff a).mp ha
  have ha' := D'.mem_pinning_base ha
  rw [D'.rootEmbedding_of_mem ha, D.rootEmbedding_of_mem hω]
  simp only [MonoidHom.comp_apply, simpleRootPoint, MonoidHom.mk'_apply]
  rw [h.matrix_eq, φ.map_rationalPoint]
  have hidx : φ.simpleIndex ⟨_, ha'⟩ =
      ⟨D.datum.indexEquiv.symm (P.weylGroupToPerm ω a), D.mem_pinning_base hω⟩ := by
    apply Subtype.ext
    rw [Langlands.GroupScheme.SplitPinning.Iso.simpleIndex_val, Equiv.eq_symm_apply,
      h.indexEquiv_eq, Equiv.apply_symm_apply]
  rw [hidx]

/-- Langlands–Shelstad §2.6.1–2.6.2: a transport of pinned dual groups by `g` and `ω`, with Weil
sections related by `g`, gives related pinnings. -/
theorem relatedPinnings [TopologicalSpace W] {s s' : W → ComplexGL L.n}
    (hs : ∀ w, s' w = g.val * s w * g.val⁻¹) :
    RelatedPinnings P b L D.torusEmbedding D.rootEmbedding s b' D'.torusEmbedding
      D'.rootEmbedding s' :=
  ⟨g, ω, h.mem_base_iff, h.torusEmbedding_eq, fun _ ha c => h.rootEmbedding_eq ha c, hs⟩

/-- With a conjugator fixed by the Weil section (Langlands–Shelstad §2.6.1), the same section
serves both pinnings. -/
theorem relatedPinnings_of_commute [TopologicalSpace W] {s : W → ComplexGL L.n}
    (hg : ∀ w, s w * g.val = g.val * s w) :
    RelatedPinnings P b L D.torusEmbedding D.rootEmbedding s b' D'.torusEmbedding
      D'.rootEmbedding s :=
  h.relatedPinnings fun w => by rw [← hg w, mul_inv_cancel_right]

end IsTransport

end PinnedDualGroup

end

/-- Any two pinned dual groups in the same matrix L-group, with a common pinned Weil section and
torus embeddings conjugate up to the Weyl group, are related by a transport whose conjugator
commutes with the section. This is the conjugacy of Γ-splittings under `Ĝ^Γ` used in
Langlands–Shelstad §2.6.1. -/
def PinnedDualGroup.SplittingConjugacyStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b b' : P.Base) (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
    (L : MatrixLGroup W) (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L)
    (s : W → ComplexGL L.n),
    IsPinnedWeilSection P b L q D s → IsPinnedWeilSection P b' L q D' s →
    (∃ (g₀ : L.dual) (ω₀ : P.weylGroup), ∀ t,
      D'.torusEmbedding t = g₀.val * D.torusEmbedding (weylOnDual P ω₀ t) * g₀.val⁻¹) →
    ∃ (g : L.dual) (ω : P.weylGroup) (φ : D'.pinning.Iso D.pinning),
      (∀ w, s w * g.val = g.val * s w) ∧ PinnedDualGroup.IsTransport D D' g ω φ

end Langlands.Endoscopy.Cover
