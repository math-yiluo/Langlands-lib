import Langlands.Ngo.Counting.CompletedComponent
import Langlands.Ngo.Counting.KottwitzPicardProof

/-! # The Kottwitz component map on the completed Picard group -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy BaseChange.Unitary
open Endoscopy.LocalDuality Representation Multiplicative Function
open Geometry.Building Geometry.Building.Kottwitz

universe u v

private theorem coinvariants_congr {Γ : Type*} [Group Γ] (H I : Subgroup Γ)
    (h : H = I) {V : Type*} [AddCommGroup V] (Y : Representation ℤ Γ V) :
    ∃ w : Multiplicative (Coinvariants (Y.comp H.subtype)) ≃*
      Multiplicative (Coinvariants (Y.comp I.subtype)),
      ∀ x, w (ofAdd (Coinvariants.mk (Y.comp H.subtype) x)) =
        ofAdd (Coinvariants.mk (Y.comp I.subtype) x) := by
  subst H
  exact ⟨MulEquiv.refl _, fun _ => rfl⟩

private theorem compare_inertia (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type v} [AddCommGroup V]
    (Y : Representation ℤ Gal(SeparableClosure F/F) V) :
    let K := SeparableClosure F
    let U := inertiaFixedField F
    let I := separableInertia F
    ∃ w : Multiplicative (inertiaCoinvariants F U K Y) ≃*
        Multiplicative (Coinvariants (Y.comp I.subtype)),
      (∀ x, w (ofAdd (inertiaProjection F U K Y x)) =
        ofAdd (Coinvariants.mk (Y.comp I.subtype) x)) ∧
      ∀ (Fr : Gal(K/F)) (z : inertiaCoinvariants F U K Y),
        w (ofAdd (inertiaGammaRepresentation F U K Y (Fr.restrictNormal U) z)) =
          Local.inertiaCoinvariantAction I Fr Y (w (ofAdd z)) := by
  intro K U I
  let H := relativeInertia F U K
  have h : H = I := by
    change (AlgEquiv.restrictNormalHom (inertiaFixedField F)).ker = separableInertia F
    rw [IntermediateField.restrictNormalHom_ker, fixingSubgroup_inertiaFixedField]
  obtain ⟨w, hw⟩ := coinvariants_congr H I h Y
  refine ⟨w, hw, fun Fr z => ?_⟩
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (Y.comp H.subtype) z
  have hFr := inertiaGammaRepresentation_restrict F U K Y Fr x
  exact (congrArg (fun t => w (ofAdd t)) hFr).trans
    ((hw (Y Fr x)).trans (congrArg (Local.inertiaCoinvariantAction I Fr Y) (hw x).symm))

private theorem field_point_injective {F U K : Type u} [Field F] [Field U] [Algebra F U]
    [Field K] [Algebra F K] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (i : U →ₐ[F] K) : Injective (G.affinePointMap (CommAlgCat.ofHom i)) := by
  intro p q h
  apply G.affinePointEvaluation_injective (CommAlgCat.of F U)
  funext a
  apply i.injective
  exact (G.affinePointEvaluation_map (CommAlgCat.ofHom i) p a).symm.trans
    ((congrArg (fun x => G.affinePointEvaluation (CommAlgCat.of F K) x a) h).trans
      (G.affinePointEvaluation_map (CommAlgCat.ofHom i) q a))

private theorem factor_lang {R P Q C : Type*} [Group R] [Group P] [Group Q] [Group C]
    (φ : R →* P) (π : P →* Q) (e : Q ≃* C) (σ : R ≃* R) (s : P ≃* P)
    (hφ : Surjective φ) (h : Semiconj φ σ s)
    (hl : ∀ n : ℕ, 0 < n → ∀ a, π (φ a) = 1 →
      ∃ b, π (φ b) = 1 ∧ a * σ^[n] b = b) :
    let q := e.toMonoidHom.comp π
    ∀ n : ℕ, 0 < n → ∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s^[n] d)⁻¹ = k := by
  intro q n hn k hk
  obtain ⟨a, rfl⟩ := hφ k
  have hq (x) : q x = 1 ↔ π x = 1 := map_eq_one_iff e e.injective
  obtain ⟨b, hb, he⟩ := hl n hn a ((hq _).mp hk)
  refine ⟨φ b, (hq _).mpr hb, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  rw [← h.iterate_right n b, ← map_mul, he]

private theorem factor_equivariant {P Q A C : Type*} [Group P] [Group Q] [AddCommGroup A]
    [Group C] (π : P →* Q) (e : Q ≃* Multiplicative A) (w : Multiplicative A ≃* C)
    (s : P ≃* P) (u : Q ≃* Q) (t : A → A) (sC : C ≃* C)
    (hπ : ∀ p, π (s p) = u (π p)) (he : ∀ p, (e (u p)).toAdd = t (e p).toAdd)
    (hw : ∀ x, w (ofAdd (t x)) = sC (w (ofAdd x))) :
    let q := (e.trans w).toMonoidHom.comp π
    ∀ p, q (s p) = sC (q p) := by
  intro q p
  exact (congrArg (e.trans w) (hπ p)).trans
    ((congrArg w (congrArg ofAdd (he (π p)))).trans (hw (e (π p)).toAdd))

private theorem model_lang {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F T.toGrp) (D : IntegralModel.BoundedTorusModel T)
    [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : L ≃ₐ[F] L) (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)) {C : Type v} [Group C]
    (e : PicardPoints D.neutral L ≃* C)
    (hl : ∀ n : ℕ, 0 < n → ∀ a ∈ (D.neutral.baseChangeValued L).integralPoints,
      ∃ b ∈ (D.neutral.baseChangeValued L).integralPoints,
        a * (rationalConjugate F L T.toGrp τ)^[n] b = b) :
    let q := e.toMonoidHom.comp (neutralProjection M D hM L)
    let s := picardAut M L τ hτ
    ∀ n : ℕ, 0 < n → ∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s^[n] d)⁻¹ = k := by
  intro q s
  refine factor_lang (picardClass M L) (neutralProjection M D hM L) e
    (rationalConjugate F L T.toGrp τ) s (picardClass_surjective M L)
    (fun x => (picardAut_class M L τ hτ x).symm) ?_
  intro n hn a h
  obtain ⟨b, hb, he⟩ := hl n hn a ((neutralProjection_eq_one M D hM L a).mp h)
  exact ⟨b, (neutralProjection_eq_one M D hM L b).mpr hb, he⟩

set_option maxHeartbeats 1600000 in
private theorem assemble {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F T.toGrp) (D : IntegralModel.BoundedTorusModel T)
    [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : L ≃ₐ[F] L) (hτ : ∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (Fr : Gal(SeparableClosure F/F)) :
    let U := inertiaFixedField F
    let K := SeparableClosure F
    let I := separableInertia F
    let Y := torusAction F K T
    let C := Multiplicative (Coinvariants (Y.comp I.subtype))
    let s := picardAut M L τ hτ
    let sC := Local.inertiaCoinvariantAction I Fr Y
    ∀ (e : PicardPoints D.neutral L ≃* Multiplicative (TorusTarget F F T))
      (w : Multiplicative (TorusTarget F F T) ≃* C)
      (j : fixedGroup I (affinePoints T.toGrp (CommAlgCat.of F K)) →*
        rationalPoints (baseChanged F L T.toGrp))
      (f : torusKPoints F F T →* PicardPoints D.neutral L),
      (∀ (a : fixedGroup I (affinePoints T.toGrp (CommAlgCat.of F K)))
        (b : torusKPoints F F T),
        affinePointMap T.toGrp (CommAlgCat.ofHom U.val) b = a.val →
        neutralProjection M D hM L (picardClass M L (j a)) = f b) →
      (∀ b, e (f b) = torusKottwitz F F T D.isTorus b) →
      (∀ x, w (ofAdd (inertiaProjection F U K Y x)) = ofAdd (Coinvariants.mk (Y.comp I.subtype) x)) →
      (∀ p, (e (picardAut D.neutral L τ hτ p)).toAdd =
        torusGammaRepresentation F U K T (Fr.restrictNormal U) (e p).toAdd) →
      (∀ x, w (ofAdd (inertiaGammaRepresentation F U K Y (Fr.restrictNormal U) x)) =
        sC (w (ofAdd x))) →
      (∀ n : ℕ, 0 < n → ∀ a ∈ (D.neutral.baseChangeValued L).integralPoints,
        ∃ b ∈ (D.neutral.baseChangeValued L).integralPoints,
          a * (rationalConjugate F L T.toGrp τ)^[n] b = b) →
      ∃ c : PicardPoints D.neutral L ≃* C,
        let q := c.toMonoidHom.comp (neutralProjection M D hM L)
        Endoscopy.Weighted.IsKottwitzComponentMap F T D.isTorus j (picardClass M L) q ∧
        Surjective q ∧ (∀ p, q (s p) = sC (q p)) ∧
        ∀ n : ℕ, 0 < n → ∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s^[n] d)⁻¹ = k := by
  intro U K I Y C s sC e w j f hf hκ hv he hw hl
  refine ⟨e.trans w, ?_, (e.trans w).surjective.comp (neutralProjection_surjective M D hM L),
    factor_equivariant (neutralProjection M D hM L) e w s (picardAut D.neutral L τ hτ)
      (torusGammaRepresentation F U K T (Fr.restrictNormal U)) sC
      (neutralProjection_aut M D hM L τ hτ) he hw, model_lang M D hM L τ hτ (e.trans w) hl⟩
  intro a b h x hx
  have h₁ := (congrArg e (hf a b h)).trans (hκ b)
  exact (congrArg w (h₁.trans (congrArg ofAdd hx))).trans (hv x)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

private theorem component_representative {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (M : IntegralModel ↥𝒪[F] F T.toGrp) (D : IntegralModel.BoundedTorusModel T)
    [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth) :
    let U := inertiaFixedField F
    let K := SeparableClosure F
    let L := CompletedField F
    let I := separableInertia F
    ∀ (i : U →ₐ[F] L) (j : fixedGroup I (affinePoints T.toGrp (CommAlgCat.of F K)) →*
        rationalPoints (baseChanged F L T.toGrp)),
      (∀ a : fixedGroup I (affinePoints T.toGrp (CommAlgCat.of F K)),
        ∃ b : affinePoints T.toGrp (CommAlgCat.of F U),
        affinePointMap T.toGrp (CommAlgCat.ofHom U.val) b = a.val ∧
        affinePointMap T.toGrp (CommAlgCat.ofHom i) b = baseChangeCoeffEquiv F L T.toGrp (j a)) →
      ∀ (a : fixedGroup I (affinePoints T.toGrp (CommAlgCat.of F K)))
        (b : torusKPoints F F T),
        affinePointMap T.toGrp (CommAlgCat.ofHom U.val) b = a.val →
        neutralProjection M D hM L (picardClass M L (j a)) = unramifiedPicardClass D.neutral i b := by
  intro U K L I i j hb a b h
  let : IsAffine T.X.left := D.isTorus.isMultiplicativeType.isAffine
  obtain ⟨b', h', hm⟩ := hb a
  have heq : b' = b := field_point_injective T.toGrp U.val (h'.trans h.symm)
  subst b'
  have hg := ((baseChangeCoeffEquiv F L T.toGrp).symm_apply_eq.mpr hm).symm
  exact (neutralProjection_class M D hM L (j a)).trans (congrArg (picardClass D.neutral L) hg)

/-- Transport the neutral projection to the absolute inertia quotient and
solve the Lang equation on its kernel by lifting to neutral integral points. -/
theorem completedComponent : CompletedComponentStatement.{u} := by
  intro F _ _ _ _ Fr hFr K I L τ hτ T D M _ hM j hj
  let i := hj.choose
  have hi := hj.choose_spec.1
  have hb := hj.choose_spec.2
  have h₁ := (kottwitzPicard F i hi T D).exists
  have h₂ := compare_inertia F (torusAction F (SeparableClosure F) T)
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : ConnectedSpace (integralSpecialFibre F D.neutral.group).X.left := D.connected
  have hl := (completedLang F Fr hFr).2 D.neutral
  have hu := h₁.choose_spec.2 (Fr.restrictNormal (inertiaFixedField F)) hτ
  have hw := h₂.choose_spec.2 Fr
  have hrep := component_representative M D hM i j hb
  have hA := assemble M D hM (CompletedField F)
    (completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))) hτ Fr
    h₁.choose h₂.choose j (unramifiedPicardClass D.neutral i)
  have hP := hA hrep h₁.choose_spec.1 h₂.choose_spec.1
  have hB := hP hu hw hl
  with_reducible exact hB

end Langlands.Ngo.Counting
