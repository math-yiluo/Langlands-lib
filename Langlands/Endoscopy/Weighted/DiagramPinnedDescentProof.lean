import Langlands.Endoscopy.Weighted.DiagramPinnedDescent
import Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentProof
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Rational.TorusCompatibleGaloisDiscrepancy
import Langlands.GroupScheme.Reductive.GaloisPinningMaximalSplit
import Langlands.Stabilization.TwistedElliptic.PinnedTwist

/-! # Descent of the aligned comparison of pinned centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

universe u

namespace DiagramPinnedDescentProof

private theorem pull_inner {S : Scheme.{u}} {H : GroupScheme S} (a : S ⟶ S)
    (d : (GroupScheme.baseChange a).obj H ≅ H) (x : Over.mk (𝟙 S) ⟶ H.X) :
    ∃ w : Over.mk (𝟙 S) ⟶ H.X, d.inv ≫ (GroupScheme.baseChange a).map (H.innerIso x).hom ≫ d.hom =
      (H.innerIso w).hom := by
  refine ⟨baseChangeBasePoint a H x ≫ d.hom.hom.hom, ?_⟩
  rw [baseChange_innerIso_hom, innerIso_hom_comp, Iso.inv_hom_id_assoc]

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {D E : GroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "DK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) D
local notation "EK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) E

/-- Galois conjugation takes an inner correction to another inner correction. -/
private theorem conjugate_inner (σ : K ≃ₐ[F] K) (x : rationalPoints DK) :
    ∃ w : rationalPoints DK, descentConjugate b (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) ((DK).innerIso x).hom = ((DK).innerIso w).hom := by
  exact pull_inner _ (descentBaseChangeIso b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) D) x

/-- Even after aligning the pinning the discrepancy is inner on the source. -/
private theorem comparison {ψ e : (DK) ≅ (EK)} (hψ : DiagramInnerComparison ψ)
    (x : rationalPoints DK) (he : e = (DK).innerIso x ≪≫ ψ) (σ : K ≃ₐ[F] K) :
    ∃ n : rationalPoints DK, descentConjugate b (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) e.hom = ((DK).innerIso n).hom ≫ e.hom := by
  obtain ⟨z, hz⟩ := hψ σ
  obtain ⟨w, hw⟩ := conjugate_inner σ x
  have hh : descentConjugate b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) ψ.hom =
      ((DK).innerIso z).hom ≫ ψ.hom := congrArg Iso.hom hz
  refine ⟨x⁻¹ * (z * w), ?_⟩
  rw [he, Iso.trans_hom, descentConjugate_comp, hw, hh, ← Category.assoc, ← innerIso_mul_hom,
    ← Category.assoc, ← innerIso_mul_hom, mul_inv_cancel_left]

variable [IsAffineHom D.X.hom] [IsAffineHom E.X.hom]
  {p : GaloisPinningData F K D} {q : GaloisPinningData F K E}
  (e : p.toSplitPinning.Iso q.toSplitPinning)

local instance affine {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))

/-- The two systems of rational simple root vectors force an inner discrepancy
to be trivial. -/
private theorem invariant (hp : DiagramRationalVectors p) (hq : DiagramRationalVectors q)
    (σ : K ≃ₐ[F] K) (n : rationalPoints DK)
    (hn : descentConjugate b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      e.groupIso.hom = ((DK).innerIso n).hom ≫ e.groupIso.hom) :
    descentConjugate b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      e.groupIso.hom = e.groupIso.hom := by
  have hdiff : (GaloisDiscrepancy.groupIso e.groupIso σ).hom = ((DK).innerIso n).hom := by
    change descentConjugate b (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
      e.groupIso.hom ≫ e.groupIso.inv = _
    rw [hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ht := GaloisDiscrepancy.square p.inclusion q.inclusion e.groupIso e.torusIso e.square σ
  rw [hdiff] at ht
  have hv (a : p.base.support) : ∃ c : p.base.support,
      Lie.targetMapLinear ((DK).innerIso n).hom (CommRingCat.of K) (p.pinning.rootVector a) =
        p.pinning.rootVector c := by
    obtain ⟨a', _, ha'⟩ := hp σ.symm a
    have ha : Lie.baseChangeGaloisEquiv F K D σ (p.pinning.rootVector a') =
        p.pinning.rootVector a := by
      rw [← ha', ← baseChangeGaloisEquiv_symm_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨c', _, hc'⟩ := hq σ ⟨e.indexEquiv a'.val, (e.simple_iff _).mp a'.property⟩
    obtain ⟨j, hj⟩ := e.indexEquiv.surjective c'.val
    let c : p.base.support := ⟨j, (e.simple_iff j).mpr (hj.symm ▸ c'.property)⟩
    have hc : Lie.targetMapLinear e.groupIso.hom (CommRingCat.of K) (p.pinning.rootVector c) =
        q.pinning.rootVector c' := by
      exact (e.rootVector_eq c).trans (congrArg q.pinning.rootVector
        (show (⟨e.indexEquiv c.val, (e.simple_iff c.val).mp c.property⟩ : q.base.support) =
          c' from Subtype.ext hj))
    have hl := targetMapLinear_descentConjugate_baseChangeGaloisEquiv F K σ e.groupIso.hom
      (p.pinning.rootVector a')
    rw [hn, ha, Lie.targetMapLinear_comp, LinearMap.comp_apply] at hl
    refine ⟨c, ?_⟩
    apply Lie.targetMapLinear_injective e.groupIso.hom (CommRingCat.of K)
    exact hl.trans ((congrArg (Lie.baseChangeGaloisEquiv F K E σ)
      (e.rootVector_eq a')).trans (hc'.trans hc.symm))
  rw [hn, Langlands.Stabilization.TwistedElliptic.PinnedTwist.inner_trivial
    p.toSplitPinning n _ ht hv, Category.id_comp]

/-- The character and inverse cocharacter maps of the pinned comparison
form its equivalence of root data. -/
private def roots : RootPairing.Equiv p.toSplitPinning.rootDatum q.toSplitPinning.rootDatum where
  weightMap := (characterLattice.congr e.torusIso).toIntLinearEquiv
  coweightMap := (cocharacterLattice.congr e.torusIso).symm.toIntLinearEquiv
  indexEquiv := e.indexEquiv
  weight_coweight_transpose := by
    ext y x
    obtain ⟨z, rfl⟩ := (cocharacterLattice.congr e.torusIso).surjective y
    change q.rootDatum.toLinearMap (characterLattice.congr e.torusIso x)
      (cocharacterLattice.congr e.torusIso z) =
      p.rootDatum.toLinearMap x
        ((cocharacterLattice.congr e.torusIso).symm (cocharacterLattice.congr e.torusIso z))
    rw [AddEquiv.symm_apply_apply, q.isRootDatum.1, p.isRootDatum.1]
    exact latticePairing_congr e.torusIso x z
  root_weightMap := funext e.root_eq
  coroot_coweightMap := by
    funext a
    change (cocharacterLattice.congr e.torusIso).symm (q.rootDatum.coroot a) =
      p.rootDatum.coroot (e.indexEquiv.symm a)
    obtain ⟨j, rfl⟩ := e.indexEquiv.surjective a
    rw [Equiv.symm_apply_apply]
    exact (cocharacterLattice.congr e.torusIso).symm_apply_eq.mpr (e.coroot_eq j).symm
  bijective_weightMap := (characterLattice.congr e.torusIso).bijective
  bijective_coweightMap := (cocharacterLattice.congr e.torusIso).symm.bijective

/-- Descend a fixed geometric isomorphism with exact recovery. -/
private theorem rationalIso [IsGalois F K] (f : (DK) ≅ (EK))
    (hf : ∀ σ : K ≃ₐ[F] K, descentConjugate b (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) f.hom = f.hom) :
    ∃ f₀ : D ≅ E, (B).mapIso f₀ = f := by
  have hc (σ : K ≃ₐ[F] K) := (descentConjugate_eq_iff _ _ _ f.hom).mp (hf σ)
  exact ⟨Descent.GaloisHom.iso f.hom hc,
    Iso.ext (Descent.GaloisHom.baseChange_iso_hom f.hom hc)⟩

/-- Invariance of the group map implies invariance on the tori by
monicity of the target inclusion. -/
private theorem descend [IsGalois F K]
    (hf : ∀ σ : K ≃ₐ[F] K, descentConjugate b (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) e.groupIso.hom = e.groupIso.hom) :
    ∃ s : p.Iso q, e.groupIso = s.baseChangeGroupIso ∧ e.torusIso = s.baseChangeTorusIso := by
  obtain ⟨f, hf₀⟩ := rationalIso e.groupIso hf
  let t : (B).obj p.torus.toGrp ≅ (B).obj q.torus.toGrp :=
    { hom := CommGroupScheme.groupHom e.torusIso.hom
      inv := CommGroupScheme.groupHom e.torusIso.inv
      hom_inv_id := congrArg CommGroupScheme.groupHom e.torusIso.hom_inv_id
      inv_hom_id := congrArg CommGroupScheme.groupHom e.torusIso.inv_hom_id }
  have : Mono q.toSplitPinning.inclusion.hom.hom :=
    q.toSplitPinning.isMaximalTorus.2.1.mono_overHom
  have hq : (SubgroupFunctor.range q.toSplitPinning.inclusion).IsRepresentedBy
      q.toSplitPinning.inclusion := ⟨this, rfl⟩
  have ht (σ : K ≃ₐ[F] K) : descentConjugate b (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) t.hom = t.hom := by
    apply hq.hom_ext
    have h := GaloisDiscrepancy.pulled_square p.inclusion q.inclusion
      e.groupIso e.torusIso e.square σ
    exact h.symm.trans ((congrArg (fun f => (B).map p.inclusion ≫ f) (hf σ)).trans e.square)
  have := p.isAffine_torus
  have := q.isAffine_torus
  have : IsAffineHom p.torus.toGrp.X.hom := inferInstanceAs (IsAffineHom p.torus.X.hom)
  have : IsAffineHom q.torus.toGrp.X.hom := inferInstanceAs (IsAffineHom q.torus.X.hom)
  obtain ⟨t₀, ht₀⟩ := rationalIso (D := p.torus.toGrp) (E := q.torus.toGrp) t ht
  let τ : p.torus ≅ q.torus := CommGroupScheme.isoOfGroupIso t₀
  have hτ : (CommGroupScheme.baseChange b).mapIso τ = e.torusIso :=
    Iso.ext (congrArg Additive.ofMul (congrArg Iso.hom ht₀))
  have hs : p.inclusion ≫ f.hom = CommGroupScheme.groupHom τ.hom ≫ q.inclusion := by
    let : Surjective b := (fieldExtension_fpqc F K).1
    let : Flat b := (fieldExtension_fpqc F K).2.1
    let : QuasiCompact b := (fieldExtension_fpqc F K).2.2
    apply Grp.hom_ext
    apply (Over.pullback b).map_injective
    change ((B).map (p.inclusion ≫ f.hom)).hom.hom =
      ((B).map (t₀.hom ≫ q.inclusion)).hom.hom
    rw [Functor.map_comp, Functor.map_comp, show (B).map f.hom = e.groupIso.hom from
      congrArg Iso.hom hf₀, show (B).map t₀.hom = t.hom from congrArg Iso.hom ht₀]
    exact congrArg (fun u => u.hom.hom) e.square
  refine ⟨⟨f, τ, hs, roots e, ?_, e.simple_iff⟩, hf₀.symm, hτ.symm⟩
  intro χ
  rw [hτ]
  rfl

end DiagramPinnedDescentProof

open DiagramPinnedDescentProof in
/-- Align over the algebraic closure and descend both morphisms while
preserving the dominant cocharacters already matched. -/
theorem diagramPinnedDescent : DiagramPinnedDescentStatement.{u} := by
  intro F K _ _ _ _ _ D E _ _ _ _ p q ψ hp hq hψ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let := p.toSplitPinning.isConnectedReductive.isAffineHom
  let := q.toSplitPinning.isConnectedReductive.isAffineHom
  obtain ⟨e, x, he, _, hdom⟩ := diagramPinnedAlignment p.toSplitPinning q.toSplitPinning ψ
  have hf (σ : K ≃ₐ[F] K) := invariant e hp hq σ (comparison hψ x he σ).choose
    (comparison hψ x he σ).choose_spec
  obtain ⟨s, hs, ht⟩ := descend e hf
  refine ⟨s, e, x, hs, ht, he, ?_⟩
  rw [← ht]
  exact hdom

end Langlands.Endoscopy.Weighted
