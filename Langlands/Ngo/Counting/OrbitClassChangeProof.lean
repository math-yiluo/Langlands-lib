import Langlands.Ngo.Counting.OrbitClassChange
import Langlands.Galois.RestrictedRamification.ClosureChange

/-! # Transport of the two orbit invariants along a field isomorphism -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.TwistedConjugacy Endoscopy.LocalDuality
open Endoscopy.StableOrbit GroupTheory
open scoped _root_.CategoryTheory.MonObj

universe u v

section Cohomology

variable {Γ Δ : Type u} [Group Γ] [Group Δ]
    {A D : Type v} [CommGroup A] [CommGroup D]
    [MulDistribMulAction Γ A] [MulDistribMulAction Δ D]
    (δ : Γ ≃* Δ) (i : A ≃* D) (hi : ∀ σ a, i (σ • a) = δ σ • i a)

private def changeCocycle (z : Cocycle Γ A) : Cocycle Δ D :=
  ⟨fun τ => i (z.val (δ.symm τ)), fun σ τ => by
    simp only [map_mul, z.property, hi, MulEquiv.apply_symm_apply]⟩

private def changeH1 : H1 Γ A → H1 Δ D :=
  Quotient.lift (fun z => Quotient.mk _ (changeCocycle δ i hi z)) (by
    rintro z t ⟨a, ha⟩
    refine Quotient.sound ⟨i a, fun τ => ?_⟩
    change i (t.val (δ.symm τ)) = (i a)⁻¹ * i (z.val (δ.symm τ)) * τ • i a
    rw [ha, map_mul, map_mul, map_inv, hi, MulEquiv.apply_symm_apply])

variable [TopologicalSpace Γ] [TopologicalSpace Δ]

private def changeLC (h : Continuous δ.symm) (c : LocallyConstantH1 Γ A) :
    LocallyConstantH1 Δ D :=
  ⟨changeH1 δ i hi c.val, by
    obtain ⟨z, hz, hzc⟩ := c.property
    exact ⟨changeCocycle δ i hi z, (hz.comp_continuous h).comp i,
      congrArg (changeH1 δ i hi) hzc⟩⟩

private theorem changeLC_left (h : Continuous δ.symm) (h' : Continuous δ)
    (hi' : ∀ τ d, i.symm (τ • d) = δ.symm τ • i.symm d) :
    Function.LeftInverse (changeLC δ.symm i.symm hi' h') (changeLC δ i hi h) := by
  intro c
  obtain ⟨z, _, hz⟩ := c.property
  apply Subtype.ext
  change changeH1 δ.symm i.symm hi' (changeH1 δ i hi c.val) = c.val
  rw [← hz]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change i.symm (i (z.val (δ.symm (δ σ)))) = z.val σ
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

private def changeEquiv (h : Continuous δ.symm) (h' : Continuous δ) :
    LocallyConstantH1 Γ A ≃* LocallyConstantH1 Δ D :=
  let hi' : ∀ τ d, i.symm (τ • d) = δ.symm τ • i.symm d := fun τ d => by
    apply i.injective
    rw [hi, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  { toFun := changeLC δ i hi h
    invFun := changeLC δ.symm i.symm hi' h'
    left_inv := changeLC_left δ i hi h h' hi'
    right_inv := changeLC_left δ.symm i.symm hi' h' h hi
    map_mul' := by
      intro x y
      obtain ⟨a, _, ha⟩ := x.property
      obtain ⟨b, _, hb⟩ := y.property
      apply Subtype.ext
      change changeH1 δ i hi (x.val * y.val) = changeH1 δ i hi x.val * changeH1 δ i hi y.val
      rw [← ha, ← hb]
      exact congrArg (Quotient.mk _) (Subtype.ext (funext fun τ =>
        map_mul i (a.val (δ.symm τ)) (b.val (δ.symm τ)))) }

end Cohomology

section Fields

variable {F K K' : Type u} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    (e : K ≃ₐ[F] K') (G : GroupScheme (Spec (.of F)))

private theorem pointMap_left (p : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom)
      (G.affinePointMap (CommAlgCat.ofHom e.toAlgHom) p) = p := by
  have h : CommAlgCat.ofHom e.toAlgHom ≫ CommAlgCat.ofHom e.symm.toAlgHom =
      𝟙 (CommAlgCat.of F K) := by
    ext x
    exact e.symm_apply_apply x
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, h, affinePointMap_id]
  rfl

private def pointChange :
    G.affinePoints (CommAlgCat.of F K) ≃* G.affinePoints (CommAlgCat.of F K') where
  toFun := G.affinePointMap (CommAlgCat.ofHom e.toAlgHom)
  invFun := G.affinePointMap (CommAlgCat.ofHom e.symm.toAlgHom)
  left_inv := pointMap_left e G
  right_inv := pointMap_left e.symm G
  map_mul' := map_mul _

private theorem aut_square (σ : Gal(K/F)) :
    (e.autCongr σ).toAlgHom.comp e.toAlgHom = e.toAlgHom.comp σ.toAlgHom := by
  ext x
  change e (σ (e.symm (e x))) = e (σ x)
  rw [e.symm_apply_apply]

private theorem pointChange_smul (σ : Gal(K/F)) (a : G.affinePoints (CommAlgCat.of F K)) :
    pointChange e G (σ • a) = e.autCongr σ • pointChange e G a :=
  (G.affinePointAut_naturality σ (e.autCongr σ) e.toAlgHom (aut_square e σ) a).symm

private def changeArrow : cover F K' ⟶ cover F K :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom e.toAlgHom).op

private theorem changeArrow_aut (σ : Gal(K/F)) :
    arrow F K' (e.autCongr σ) ≫ changeArrow e = changeArrow e ≫ arrow F K σ := by
  unfold changeArrow arrow
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f : K →ₐ[F] K' =>
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom f).op) (aut_square e σ)

variable {G} {Z : Over (Spec (.of F))} (b : SchemeAction G Z)
    (x : Over.mk (𝟙 (Spec (.of F))) ⟶ Z)

private theorem changeFixed : changeArrow e ≫ (fixedSection K x).val = (fixedSection K' x).val := by
  have he : changeArrow e ≫ sectionProjection K F = sectionProjection K' F := by
    apply Over.OverMorphism.ext
    exact Over.w (changeArrow e)
  change changeArrow e ≫ sectionProjection K F ≫ x = sectionProjection K' F ≫ x
  rw [← Category.assoc, he]

private theorem changeAct (p : G.affinePoints (CommAlgCat.of F K)) :
    changeArrow e ≫ b.act p (fixedSection K x).val =
      b.act (pointChange e G p) (fixedSection K' x).val := by
  rw [b.naturality, changeFixed]
  rfl

private theorem changeEndpoint :
    letI := galoisOnSections K Z
    letI := actionOnSections K b
    letI := galoisOnSections K' Z
    letI := actionOnSections K' b
    ∀ p : Transporter (G.affinePoints (CommAlgCat.of F K)) (fixedSection K x),
      pointChange e G p.val • (fixedSection K' x).val ∈
        MulAction.fixedPoints Gal(K'/F) (cover F K' ⟶ Z) := by
  intro p τ
  obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
  have hp : arrow F K σ ≫ b.act p.val (fixedSection K x).val =
      b.act p.val (fixedSection K x).val := p.property σ
  change arrow F K' (e.autCongr σ) ≫ b.act (pointChange e G p.val) (fixedSection K' x).val =
    b.act (pointChange e G p.val) (fixedSection K' x).val
  rw [← changeAct, ← Category.assoc, changeArrow_aut, Category.assoc, hp]

variable [IsSeparated Z.hom]
    (T : CommGroupScheme (Spec (.of F))) (t : T.toGrp ≅ fibreGroup b x)

private theorem changeStabilizer (a : affinePoints T.toGrp (CommAlgCat.of F K)) :
    pointChange e G (coefficientStabilizerEquiv K b x t a).val =
      (coefficientStabilizerEquiv K' b x t (pointChange e T.toGrp a)).val := by
  rw [coefficientStabilizerEquiv_val, coefficientStabilizerEquiv_val]
  change changeArrow e ≫ ((a ≫ _) ≫ _) = ((changeArrow e ≫ a) ≫ _) ≫ _
  simp only [Category.assoc]

private def changeTorus : TorusH1 F K T ≃* TorusH1 F K' T :=
  changeEquiv e.autCongr (pointChange e T.toGrp) (pointChange_smul e T.toGrp)
    (by rw [AlgEquiv.autCongr_symm]; exact Galois.continuous_autCongr e.symm)
    (Galois.continuous_autCongr e)

private theorem changeTorus_class (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val)
    (z' : Cocycle Gal(K'/F) (affinePoints T.toGrp (CommAlgCat.of F K')))
    (hz' : IsLocallyConstant z'.val)
    (he : ∀ σ, z'.val (e.autCongr σ) = pointChange e T.toGrp (z.val σ)) :
    changeTorus e T (lcClass z hz) = lcClass z' hz' := by
  apply Subtype.ext
  change Quotient.mk _ (changeCocycle e.autCongr (pointChange e T.toGrp)
    (pointChange_smul e T.toGrp) z) = Quotient.mk _ z'
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext τ
  obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
  change pointChange e T.toGrp (z.val (e.autCongr.symm (e.autCongr σ))) = _
  rw [MulEquiv.symm_apply_apply, he]

end Fields

set_option maxHeartbeats 1800000 in
theorem orbitClassChange : OrbitClassChangeStatement.{u,v} := by
  intro F K K' _ _ _ _ _ e T i
  refine ⟨changeTorus e T, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    let z' := changeCocycle e.autCongr (pointChange e T.toGrp) (pointChange_smul e T.toGrp) z
    have hc : Continuous e.autCongr.symm := by
      rw [AlgEquiv.autCongr_symm]
      exact Galois.continuous_autCongr e.symm
    have hz' : IsLocallyConstant z'.val := (hz.comp_continuous hc).comp (pointChange e T.toGrp)
    have he (σ : Gal(K/F)) : z'.val (e.autCongr σ) = pointChange e T.toGrp (z.val σ) := by
      change pointChange e T.toGrp (z.val (e.autCongr.symm (e.autCongr σ))) = _
      rw [MulEquiv.symm_apply_apply]
    exact ⟨z', hz', he, changeTorus_class e T z hz z' hz' he⟩
  · intro L _ _ τ P _ s φ d hd G _ _ Z _ b x t B E p
    let := galoisOnSections K' Z
    let := actionOnSections K' b
    let p' : Transporter (G.affinePoints (CommAlgCat.of F K')) (fixedSection K' x) :=
      ⟨pointChange e G p.val, changeEndpoint e b x p⟩
    obtain ⟨z', hz', hval, htr⟩ := hd G Z b x t p'
    let z := changeCocycle e.symm.autCongr (pointChange e.symm T.toGrp)
      (pointChange_smul e.symm T.toGrp) z'
    have hc : Continuous e.symm.autCongr.symm := by
      rw [AlgEquiv.autCongr_symm]
      exact Galois.continuous_autCongr e
    have hz : IsLocallyConstant z.val := (hz'.comp_continuous hc).comp (pointChange e.symm T.toGrp)
    have he (σ : Gal(K/F)) : z'.val (e.autCongr σ) = pointChange e T.toGrp (z.val σ) := by
      change _ = pointChange e T.toGrp
        ((pointChange e T.toGrp).symm (z'.val (e.symm.autCongr.symm σ)))
      rw [MulEquiv.apply_symm_apply, AlgEquiv.autCongr_symm]
      rfl
    refine ⟨z, hz, ?_, ?_⟩
    · intro σ
      apply (pointChange e G).injective
      change pointChange e G (coefficientStabilizerEquiv K b x t (z.val σ)).val =
        pointChange e G (p.val⁻¹ * (σ • p.val))
      rw [changeStabilizer, ← he, map_mul, map_inv, pointChange_smul]
      exact hval (e.autCongr σ)
    · intro y g hp hg a ha
      have hp' : b.act p'.val (fixedSection K' x).val = (fixedSection K' y).val := by
        change b.act (pointChange e G p.val) _ = _
        rw [← changeAct, hp, changeFixed]
      rw [MulEquiv.trans_apply, changeTorus_class e T z hz z' hz' he]
      exact htr y g hp' hg a ha
  · intro r hr
    apply MulEquiv.ext
    intro c
    obtain ⟨z, hz, hzc⟩ := c.property
    have hc : lcClass z hz = c := Subtype.ext hzc
    obtain ⟨z', hz', he, hclass⟩ := hr.1 z hz
    rw [← hc, hclass, changeTorus_class e T z hz z' hz' he]

end Langlands.Ngo.Counting
