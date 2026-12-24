import Langlands.Stabilization.Elliptic.AdmissibleImageGaloisStable
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots

/-! # Galois stability of the image of an admissible isomorphism

Galois transport of points along a base change, the Galois conjugate of an isomorphism of
base-changed tori, Galois stability of admissibility, and the proof of
`AdmissibleImageGaloisStableStatement`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- A Galois conjugate of an admissible isomorphism is admissible. The conjugator is
`g_σ x h_σ⁻¹`, where `g_σ` and `h_σ` realize the Galois action of `σ` on the two dual tori
in the L-groups of `G` and of the endoscopic group. -/
theorem AdmissibleVia.galoisConj (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (σ : K ≃ₐ[F] K) :
    ∃ x', AdmissibleVia M A b a (GaloisConj.iso σ f) x' := by
  obtain ⟨ga, hga, hga'⟩ := (M.isDual a).2.2.2.2.2 σ
  obtain ⟨hb, hhb, hhb'⟩ := A.exists_lift_embed b σ
  refine ⟨ga * x * hb⁻¹, ?_, fun z => ?_⟩
  · have h1 : ((ga, σ) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group := hga
    have h2 : ((hb, σ) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group := A.D.le hhb
    have h3 : ((x, 1) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group := h.1
    have h4 := L.group.mul_mem (L.group.mul_mem h1 h3) (L.group.inv_mem h2)
    change ((ga * x * hb⁻¹, 1) : ComplexGL L.n × Gal(AlgebraicClosure F/F)) ∈ L.group
    convert h4 using 1
    refine Prod.ext rfl ?_
    simp
  · show ga * x * hb⁻¹ * A.model.embed b (dualPullback b a (GaloisConj.iso σ f).hom z) *
        (ga * x * hb⁻¹)⁻¹ = M.embed a z
    rw [dualPullback_galoisConj, ← hhb']
    have e1 := h.2 (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)
    have e2 := hga' (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)
    have e3 : (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative).comp
        (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative = z := by
      refine MonoidHom.ext fun v => ?_
      change z (Multiplicative.ofAdd (torusAction a σ (torusAction a σ⁻¹
        (Multiplicative.toAdd v)))) = z v
      rw [torusAction_apply_inv]
      rfl
    rw [e3] at e2
    have e1' : A.model.embed b (dualPullback b a f.hom
        (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative)) =
        x⁻¹ * M.embed a (z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative) * x := by
      rw [← e1]
      group
    rw [e1', ← e2]
    group

/-- Galois transport of the image point `i(f(t))` is its conjugate by the point `g` that
compares `f` with its Galois conjugate. -/
theorem AdmissibleVia.exists_descentBasePoint_eq_conj (M : DualModel F G L)
    (A : GaloisEllipticTriple F L) {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) (σ : K ≃ₐ[F] K) :
    ∃ g, descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
          (rationalPoints.map (CommGroupScheme.groupHom f.hom)
            (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t))) =
      g * rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
          (rationalPoints.map (CommGroupScheme.groupHom f.hom)
            (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t)) * g⁻¹ := by
  obtain ⟨x', hx'⟩ := AdmissibleVia.galoisConj M A h σ
  obtain ⟨g, hg⟩ := exists_isConjugationComparison M A h hx'
  exact ⟨g, descentBasePoint_eq_conj (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) a.inclusion f g hg t⟩

/-- The image of a rational point of the endoscopic torus under an admissible isomorphism
has a Galois-stable geometric conjugacy class in `G`. -/
theorem AdmissibleVia.isGaloisStableClass (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (h : AdmissibleVia M A b a f x) :
    IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F K) G
      (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
        (rationalPoints.map (CommGroupScheme.groupHom f.hom)
          (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t)))) := by
  intro σ
  obtain ⟨g, hg⟩ := AdmissibleVia.exists_descentBasePoint_eq_conj M A t h σ
  rw [← baseChangeBasePointsEquiv_descentBasePoint, hg, map_mul, map_mul, map_inv]
  exact (isConj_iff.mpr ⟨_, rfl⟩).symm

/-- The image in `G` of a rational point of an endoscopic torus under an admissible
isomorphism has a Galois-stable geometric class: the first of the steps stated in
`Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps`. -/
theorem admissibleImageGaloisStable : AdmissibleImageGaloisStableStatement := by
  intro F _ _ G L M A b t a f x h
  exact AdmissibleVia.isGaloisStableClass M A t h

end Langlands.Stabilization.Elliptic.GaloisTransfer
