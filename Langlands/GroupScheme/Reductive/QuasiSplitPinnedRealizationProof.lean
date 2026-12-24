import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationStatement
import Langlands.GroupScheme.Reductive.PinnedIsomorphismProof
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Descent of based root-datum isomorphisms for quasi-split groups -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme
namespace QuasiSplitPinnedRealization

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

local notation "b" => algebraBaseMap k E
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap k E)
local notation "B" => GroupScheme.baseChange (algebraBaseMap k E)

local instance baseAffine {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k E)).obj A).X.hom := by
  change IsAffineHom (pullback.snd A.X.hom b)
  infer_instance

variable (d : GaloisPinningData k E G) (d' : GaloisPinningData k E H)
  (hd : ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut)

/-- Restrict the ordinary action to the stable base. -/
def simpleAction (hd : ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) :
    (E ≃ₐ[k] E) →* Equiv.Perm d.toSplitPinning.base.support where
  toFun σ := Equiv.subtypeEquiv (d.galoisAction σ).indexEquiv (hd σ)
  map_one' := by
    ext a
    exact congrArg (fun e : d.toSplitPinning.rootDatum.Aut => e.indexEquiv a.val)
      (map_one d.galoisAction)
  map_mul' σ τ := by
    ext a
    exact congrArg (fun e : d.toSplitPinning.rootDatum.Aut => e.indexEquiv a.val)
      (map_mul d.galoisAction σ τ)

/-- The simple-root vectors transform by the ordinary action on simple roots. -/
def CompatibleVectors (d : GaloisPinningData k E G) : Prop :=
  ∀ (σ : E ≃ₐ[k] E) (a a' : d.toSplitPinning.base.support), (d.galoisAction σ).indexEquiv a.val = a'.val →
    Lie.baseChangeGaloisEquiv k E G σ (d.toSplitPinning.pinning.rootVector a) =
      d.toSplitPinning.pinning.rootVector a'

include hd in
/-- The chosen base suffices to repin equivariantly, keeping the torus and root datum fixed. -/
theorem exists_compatibleVectors :
    ∃ v : RootPinning (T := (C).obj d.torus) ((B).map d.inclusion) d.rootDatum d.base,
      CompatibleVectors { d with pinning := v } := by
  let ρ := simpleAction d hd
  have hroot : ∀ (σ : E ≃ₐ[k] E) (a : d.base.support),
      characterLattice.congr (Iso.refl ((C).obj d.torus)) (d.rootDatum.root (ρ σ a).val) =
        characterLattice.galoisRepresentation k E d.torus σ
          (characterLattice.congr (Iso.refl ((C).obj d.torus)) (d.rootDatum.root a)) := by
    intro σ a
    rw [characterLattice.congr_apply, characterLattice.congr_apply, Iso.refl_inv,
      Category.id_comp, Category.id_comp, ← StarActionIndependence.galoisAction_weightMap_apply]
    exact (congrFun (d.galoisAction σ).root_weightMap a.val).symm
  have hi : d.toSplitPinning.inclusion = CommGroupScheme.groupHom (Iso.refl ((C).obj d.torus)).hom ≫
      (B).map d.inclusion := (Category.id_comp _).symm
  refine ⟨d.toSplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType k E d.inclusion
    (Iso.refl _) hi ρ hroot, ?_⟩
  intro σ a a' ha
  have he : ρ σ a = a' := Subtype.ext ha
  rw [← he]
  exact d.toSplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType_galois k E d.inclusion
    (Iso.refl _) hi ρ hroot σ a

variable (f : RootPairing.Equiv d.toSplitPinning.rootDatum d'.toSplitPinning.rootDatum)
  (hf : ∀ a, a ∈ d.base.support ↔ f.indexEquiv a ∈ d'.base.support)
  (hσ : ∀ σ, f.comp (d.galoisAction σ) = (d'.galoisAction σ).comp f)

include hσ in
theorem index_comm (σ : E ≃ₐ[k] E) (a : d.rootIndex) :
    f.indexEquiv ((d.galoisAction σ).indexEquiv a) =
      (d'.galoisAction σ).indexEquiv (f.indexEquiv a) :=
  congrArg (fun e => e.indexEquiv a) (hσ σ)

include hd hf hσ in
theorem target_based (σ : E ≃ₐ[k] E) :
    d'.galoisAction σ ∈ d'.toSplitPinning.basedRootDatumAut := by
  intro a
  obtain ⟨a, rfl⟩ := f.indexEquiv.surjective a
  rw [← index_comm d d' f hσ]
  exact (hf a).symm.trans ((hd σ a).trans (hf _))

include hσ in
/-- Equivariance of the covariant weight map gives equivariance of character pullback. -/
theorem torus_fixed (t : (C).obj d.torus ≅ (C).obj d'.torus)
    (ht : (characterLattice.congr t).toIntLinearEquiv = f.weightEquiv) (σ : E ≃ₐ[k] E) :
    descentConjugate b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
      (CommGroupScheme.groupHom t.hom) = CommGroupScheme.groupHom t.hom := by
  refine congrArg CommGroupScheme.groupHom (galoisHomTransport_eq d'.isSplitTorus t.hom ?_ σ)
  intro τ χ
  change characterLattice.galoisRepresentation k E d.torus τ ((characterLattice.congr t).symm χ) =
    (characterLattice.congr t).symm (characterLattice.galoisRepresentation k E d'.torus τ χ)
  apply (characterLattice.congr t).injective
  rw [AddEquiv.apply_symm_apply]
  let y := (characterLattice.congr t).symm χ
  have h : f.weightEquiv ((d.galoisAction τ).weightMap y) =
      (d'.galoisAction τ).weightMap (f.weightEquiv y) :=
    congrArg (fun e => e.weightMap y) (hσ τ)
  rw [← ht, StarActionIndependence.galoisAction_weightMap_apply,
    StarActionIndependence.galoisAction_weightMap_apply] at h
  change characterLattice.congr t _ = characterLattice.galoisRepresentation k E d'.torus τ
    (characterLattice.congr t ((characterLattice.congr t).symm χ)) at h
  rwa [AddEquiv.apply_symm_apply] at h

section Conjugation

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (z : Y ⟶ Y) (hz : z ≫ p = p) {A D : GroupScheme X}

/-- The pointwise intertwining relation for the candidate conjugate. -/
def Conjugates (l l' : (GroupScheme.baseChange p).obj A ⟶ (GroupScheme.baseChange p).obj D) : Prop :=
  ∀ (U : Over Y) (y : U ⟶ ((GroupScheme.baseChange p).obj A).X),
    descentPoint p z hz D U (y ≫ l'.hom.hom) = descentPoint p z hz A U y ≫ l.hom.hom

private theorem conjugate_points
    (l : (GroupScheme.baseChange p).obj A ⟶ (GroupScheme.baseChange p).obj D) :
    Conjugates p z hz l (descentConjugate p z hz l) :=
  descentPoint_comp_descentConjugate p z hz l

private theorem conjugate_comm {T T' : GroupScheme X} (u : T ⟶ A) (u' : T' ⟶ D)
    (t : (GroupScheme.baseChange p).obj T ⟶ (GroupScheme.baseChange p).obj T')
    (l : (GroupScheme.baseChange p).obj A ⟶ (GroupScheme.baseChange p).obj D)
    (hs : (GroupScheme.baseChange p).map u ≫ l = t ≫ (GroupScheme.baseChange p).map u')
    (ht : descentConjugate p z hz t = t) :
    (GroupScheme.baseChange p).map u ≫ descentConjugate p z hz l =
      t ≫ (GroupScheme.baseChange p).map u' := by
  have h := congrArg (descentConjugate p z hz) hs
  rw [descentConjugate_comp, descentConjugate_comp, descentConjugate_baseChange,
    descentConjugate_baseChange, ht] at h
  exact h

end Conjugation

include hd hσ in
/-- Conjugation preserves the pinned differential, since the prescribed bijection
of simple roots intertwines their permutations. -/
theorem conjugate_vectors (hv : CompatibleVectors d) (hv' : CompatibleVectors d')
    (i : SplitPinning.Iso d.toSplitPinning d'.toSplitPinning) (hi : i.indexEquiv = f.indexEquiv)
    (σ : E ≃ₐ[k] E) (g : (B).obj G ≅ (B).obj H)
    (hg : Conjugates b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ) i.groupIso.hom g.hom)
    (a : d.toSplitPinning.base.support) :
    Lie.targetMapLinear g.hom (CommRingCat.of E) (d.toSplitPinning.pinning.rootVector a) =
        d'.toSplitPinning.pinning.rootVector ⟨i.indexEquiv a.val, (i.simple_iff a.val).mp a.property⟩ := by
  let ρ := simpleAction d hd σ
  let φ : d.toSplitPinning.base.support → d'.toSplitPinning.base.support :=
    fun c => ⟨i.indexEquiv c.val, (i.simple_iff c.val).mp c.property⟩
  have hφ (c : d.toSplitPinning.base.support) : (d'.galoisAction σ).indexEquiv (φ c).val = (φ (ρ c)).val := by
    change (d'.galoisAction σ).indexEquiv (i.indexEquiv c.val) =
      i.indexEquiv ((d.galoisAction σ).indexEquiv c.val)
    rw [hi]
    exact (index_comm d d' f hσ σ c.val).symm
  obtain ⟨c, hc⟩ := ρ.surjective a
  have hl := targetMapLinear_baseChangeGaloisEquiv_of_descentPoint k E σ i.groupIso.hom g.hom hg
    (d.toSplitPinning.pinning.rootVector c)
  rw [hv σ c (ρ c) rfl, hc, i.rootVector_eq] at hl
  exact hl.trans (hv' σ (φ c) (φ a) ((hφ c).trans (congrArg (fun z => (φ z).val) hc)))

private theorem exists_conjugate {X Y : Scheme.{u}} (p : Y ⟶ X) (a : Y ⟶ Y)
    (ha : a ≫ p = p) {A D : GroupScheme X}
    (i : (GroupScheme.baseChange p).obj A ≅ (GroupScheme.baseChange p).obj D) :
    ∃ g : (GroupScheme.baseChange p).obj A ≅ (GroupScheme.baseChange p).obj D,
      descentConjugate p a ha i.hom = g.hom := by
  let : IsIso (descentConjugate p a ha i.hom) := by
    unfold descentConjugate
    infer_instance
  exact ⟨asIso (descentConjugate p a ha i.hom), rfl⟩

include hd hf hσ in
/-- The unique pinned lift and its torus isomorphism are fixed under conjugation. -/
theorem exists_fixed_iso (hv : CompatibleVectors d) (hv' : CompatibleVectors d') :
    ∃ (i : SplitPinning.Iso d.toSplitPinning d'.toSplitPinning),
      (cocharacterLattice.congr i.torusIso).toIntLinearEquiv = f.coweightEquiv.symm ∧
      (∀ σ : E ≃ₐ[k] E, descentConjugate b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        (CommGroupScheme.groupHom i.torusIso.hom) = CommGroupScheme.groupHom i.torusIso.hom) ∧
      (∀ σ : E ≃ₐ[k] E, descentConjugate b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        i.groupIso.hom = i.groupIso.hom) := by
  obtain ⟨i, ⟨hw, hcw, hi⟩, hu⟩ := pinnedIsomorphism E _ _ d.toSplitPinning d'.toSplitPinning f hf
  have ht := torus_fixed d d' f hσ i.torusIso hw
  refine ⟨i, hcw, ht, fun σ => ?_⟩
  obtain ⟨g, heq⟩ := exists_conjugate b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ) i.groupIso
  have hs := conjugate_comm b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
    d.inclusion d'.inclusion (CommGroupScheme.groupHom i.torusIso.hom) i.groupIso.hom i.square (ht σ)
  have hg := conjugate_points b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ) i.groupIso.hom
  rw [heq] at hs hg
  refine heq.trans ?_
  let j : SplitPinning.Iso d.toSplitPinning d'.toSplitPinning :=
    { i with
      groupIso := g
      square := hs
      rootVector_eq := conjugate_vectors d d' hd f hσ hv hv' i hi σ g hg }
  exact congrArg (fun l => l.groupIso.hom) (hu j ⟨hw, hcw, hi⟩)

variable [IsGalois k E]

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] in
private theorem descend_iso (g : (B).obj G ≅ (B).obj H)
    (hg : ∀ σ : E ≃ₐ[k] E, descentConjugate b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
      g.hom = g.hom) : ∃ e : G ≅ H, (B).map e.hom = g.hom := by
  have h := fun σ => (descentConjugate_eq_iff _ _ _ g.hom).mp (hg σ)
  exact ⟨Descent.GaloisHom.iso g.hom h, Descent.GaloisHom.baseChange_iso_hom g.hom h⟩

private theorem descend_torus {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus ((C).obj T).toGrp) (hT' : IsSplitTorus ((C).obj T').toGrp)
    (t : (C).obj T ≅ (C).obj T')
    (ht : ∀ σ : E ≃ₐ[k] E, descentConjugate b (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
      (CommGroupScheme.groupHom t.hom) = CommGroupScheme.groupHom t.hom) :
    ∃ τ : T ≅ T', (C).mapIso τ = t := by
  have : IsAffineHom T.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting (T := T.toGrp)
      ⟨E, inferInstance, inferInstance, hT⟩).isAffineHom
  have : IsAffineHom T'.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting (T := T'.toGrp)
      ⟨E, inferInstance, inferInstance, hT'⟩).isAffineHom
  let g : (B).obj T.toGrp ≅ (B).obj T'.toGrp :=
    ⟨CommGroupScheme.groupHom t.hom, CommGroupScheme.groupHom t.inv,
      congrArg CommGroupScheme.groupHom t.hom_inv_id, congrArg CommGroupScheme.groupHom t.inv_hom_id⟩
  obtain ⟨e, he⟩ := descend_iso g ht
  refine ⟨⟨Additive.ofMul e.hom, Additive.ofMul e.inv, congrArg Additive.ofMul e.hom_inv_id,
    congrArg Additive.ofMul e.inv_hom_id⟩, Iso.ext ?_⟩
  exact congrArg Additive.ofMul he

include hd hf hσ in
/-- Descend both isomorphisms. Faithful scalar extension detects the torus square. -/
theorem realize_of_compatibleVectors (hv : CompatibleVectors d) (hv' : CompatibleVectors d') :
    ∃ (e : G ≅ H) (τ : d.torus ≅ d'.torus),
      d.inclusion ≫ e.hom = CommGroupScheme.groupHom τ.hom ≫ d'.inclusion ∧
      (cocharacterLattice.congr ((C).mapIso τ)).toIntLinearEquiv = f.coweightEquiv.symm := by
  obtain ⟨i, hcw, ht, hg⟩ := exists_fixed_iso d d' hd f hf hσ hv hv'
  obtain ⟨e, he⟩ := descend_iso i.groupIso hg
  obtain ⟨τ, hτ⟩ := descend_torus d.isSplitTorus d'.isSplitTorus i.torusIso ht
  refine ⟨e, τ, ?_, by rw [hτ]; exact hcw⟩
  let : Surjective b := (fieldExtension_fpqc k E).1
  let : Flat b := (fieldExtension_fpqc k E).2.1
  let : QuasiCompact b := (fieldExtension_fpqc k E).2.2
  apply Grp.hom_ext
  apply (Over.pullback b).map_injective
  change ((B).map (d.inclusion ≫ e.hom)).hom.hom =
    ((B).map (CommGroupScheme.groupHom τ.hom ≫ d'.inclusion)).hom.hom
  rw [Functor.map_comp, Functor.map_comp, he]
  have h : (B).map (CommGroupScheme.groupHom τ.hom) = CommGroupScheme.groupHom i.torusIso.hom :=
    congrArg (fun t => CommGroupScheme.groupHom t.hom) hτ
  rw [h]
  exact congrArg (fun z => z.hom.hom) i.square

end QuasiSplitPinnedRealization

open QuasiSplitPinnedRealization in
/-- Realize a Galois-equivariant based root-datum isomorphism on the groups and their tori. -/
theorem quasiSplitPinnedRealization : QuasiSplitPinnedRealizationStatement.{u} := by
  intro k E _ _ _ _ G H _ _ _ _ d d' hd f hf hσ
  obtain ⟨v, hv⟩ := exists_compatibleVectors d hd
  obtain ⟨v', hv'⟩ := exists_compatibleVectors d' (target_based d d' hd f hf hσ)
  exact realize_of_compatibleVectors { d with pinning := v } { d' with pinning := v' }
    hd f hf hσ hv hv'

end Langlands.GroupScheme
