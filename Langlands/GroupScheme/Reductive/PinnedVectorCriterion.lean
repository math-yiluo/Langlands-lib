import Langlands.GroupScheme.Reductive.GeometricRootDatumComparison
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights

/-! # Recognizing a pinned isomorphism by its simple-root vectors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.SplitPinning

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (p : SplitPinning G) (q : SplitPinning H)
  (f : G ≅ H) (t : p.torus ≅ q.torus)
  (hsq : p.inclusion ≫ f.hom = CommGroupScheme.groupHom t.hom ≫ q.inclusion)
  (b : p.base.support ≃ q.base.support)
  (hv : ∀ a, Lie.targetMapLinear f.hom (CommRingCat.of k) (p.pinning.rootVector a) =
    q.pinning.rootVector (b a))

include hsq hv in
theorem simpleRoot_eq_of_rootVector (a : p.base.support) :
    characterLattice.congr t (p.rootDatum.root a) = q.rootDatum.root (b a) := by
  let := q.isConnectedReductive.smooth
  have h := lieKernelHomLinear_mem_weightSpace_of_transport t f.hom hsq _
    (p.pinning.rootVector_mem a)
  rw [hv] at h
  by_contra hne
  exact q.pinning.rootVector_ne_zero (b a)
    (Submodule.disjoint_def.mp (weightSpace_disjoint q.isSplitTorus q.inclusion hne)
      _ h (q.pinning.rootVector_mem (b a)))

include hsq hv in
theorem exists_iso_of_rootVectors :
    ∃ e : p.Iso q, e.groupIso = f ∧ e.torusIso = t ∧
      ∀ a : p.base.support, e.indexEquiv a = (b a).val := by
  obtain ⟨d, hd, hd'⟩ := exists_rootDatumEquiv_of_torusCompatibleIso p.isConnectedReductive
    q.isConnectedReductive p.isSplitTorus q.isSplitTorus p.isMaximalTorus q.isMaximalTorus
    f t hsq p.isRootDatum q.isRootDatum
  have hr (a : p.rootIndex) : characterLattice.congr t (p.rootDatum.root a) =
      q.rootDatum.root (d.indexEquiv.symm a) := by
    obtain ⟨j, rfl⟩ := d.indexEquiv.surjective a
    rw [Equiv.symm_apply_apply, ← RootPairing.Hom.root_weightMap_apply, hd,
      characterLattice.congr_apply, Iso.inv_hom_id_assoc]
  have hb (a : p.base.support) : d.indexEquiv.symm a = (b a).val :=
    q.rootDatum.root.injective ((hr a).symm.trans (p.simpleRoot_eq_of_rootVector q f t hsq b hv a))
  have hs (a : p.rootIndex) : a ∈ p.base.support ↔ d.indexEquiv.symm a ∈ q.base.support := by
    constructor
    · intro ha
      rw [hb ⟨a, ha⟩]
      exact (b ⟨a, ha⟩).property
    · intro ha
      obtain ⟨c, hc⟩ := b.surjective ⟨_, ha⟩
      have : c.val = a := d.indexEquiv.symm.injective ((hb c).trans (congrArg Subtype.val hc))
      exact this ▸ c.property
  refine ⟨⟨t, f, hsq, d.indexEquiv.symm, hr, ?_, hs, ?_⟩, rfl, rfl, hb⟩
  · intro a
    obtain ⟨j, rfl⟩ := d.indexEquiv.surjective a
    rw [Equiv.symm_apply_apply, cocharacterLattice.congr_apply, ← hd']
    rw [RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  · intro a
    rw [hv]
    exact congrArg q.pinning.rootVector (Subtype.ext (hb a).symm)

/-- A torus square and a bijection preserving the chosen vectors determine
an actual pinned comparison with the supplied group and torus maps. -/
def isoOfRootVectors (hs : p.inclusion ≫ f.hom = CommGroupScheme.groupHom t.hom ≫ q.inclusion)
    (β : p.base.support ≃ q.base.support)
    (hβ : ∀ a, Lie.targetMapLinear f.hom (CommRingCat.of k) (p.pinning.rootVector a) =
      q.pinning.rootVector (β a)) : p.Iso q :=
  (p.exists_iso_of_rootVectors q f t hs β hβ).choose

include hsq hv in
@[simp] theorem isoOfRootVectors_groupIso : (p.isoOfRootVectors q f t hsq b hv).groupIso = f :=
  (p.exists_iso_of_rootVectors q f t hsq b hv).choose_spec.1

include hsq hv in
@[simp] theorem isoOfRootVectors_torusIso : (p.isoOfRootVectors q f t hsq b hv).torusIso = t :=
  (p.exists_iso_of_rootVectors q f t hsq b hv).choose_spec.2.1

include hsq hv in
@[simp] theorem isoOfRootVectors_indexEquiv (a : p.base.support) :
    (p.isoOfRootVectors q f t hsq b hv).indexEquiv a = (b a).val :=
  (p.exists_iso_of_rootVectors q f t hsq b hv).choose_spec.2.2 a

end Langlands.GroupScheme.SplitPinning
