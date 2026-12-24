import Langlands.Stabilization.Elliptic.SimplyConnectedClassRational
import Langlands.GroupScheme.Rational.QuasiSplitSteinbergQuotient
import Langlands.GroupScheme.Torus.RationalDensity
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.ConjugacyTransporter
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-! # Rational points of Galois-stable strongly regular classes over the algebraic closure: proof -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open GroupScheme
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SimplyConnectedClassRationalProof

/-- A point over a Galois extension, possibly infinite, of a scheme over `k`, fixed by every
automorphism of the extension, comes from a rational point. -/
theorem exists_rationalPoint_of_fixed {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (X : Over (Spec (CommRingCat.of k))) (z : Spec (CommRingCat.of K) ⟶ X.left)
    (hz : z ≫ X.hom = TorusDensity.specBase k K)
    (hfix : ∀ σ : K ≃ₐ[k] K, TorusDensity.specGal σ ≫ z = z) :
    ∃ p : Langlands.AlgebraicGeometry.PointTopology.RationalPoint k X,
      TorusDensity.specBase k K ≫ p.left = z := by
  obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨R, f, hf, y0, hy0⟩ := Scheme.exists_Spec_apply_eq (z pt)
  have hsub : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hrange : Set.range z ⊆ Set.range f := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q pt]
    exact ⟨y0, hy0⟩
  set l := IsOpenImmersion.lift f z hrange with hl_def
  have hl : l ≫ f = z := IsOpenImmersion.lift_fac _ _ _
  set ψ := Spec.preimage l with hψ_def
  have hψl : Spec.map ψ = l := Spec.map_preimage l
  have hfixψ : ∀ a, ψ.hom a ∈ Set.range (algebraMap k K) := by
    intro a
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have h1 : TorusDensity.specGal σ ≫ l = l := by
      rw [← cancel_mono f, Category.assoc, hl, hfix]
    have h2 : ψ ≫ CommRingCat.ofHom (σ : K →+* K) = ψ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψl]
      exact h1
    exact congrArg (fun g => g.hom a) h2
  have hleft : Function.LeftInverse (Function.invFun (algebraMap k K)) (algebraMap k K) :=
    Function.leftInverse_invFun (algebraMap k K).injective
  let ψ₀ : R →+* k := (RingEquiv.ofLeftInverse hleft).symm.toRingHom.comp
    (ψ.hom.codRestrict (algebraMap k K).range fun a => hfixψ a)
  have hψ₀ : CommRingCat.ofHom ψ₀ ≫ CommRingCat.ofHom (algebraMap k K) = ψ := by
    ext a
    change algebraMap k K ((RingEquiv.ofLeftInverse hleft).symm
      (ψ.hom.codRestrict (algebraMap k K).range (fun a => hfixψ a) a)) = ψ.hom a
    rw [← RingEquiv.ofLeftInverse_apply hleft, RingEquiv.apply_symm_apply]
    rfl
  let p₀ : Spec (CommRingCat.of k) ⟶ X.left := Spec.map (CommRingCat.ofHom ψ₀) ≫ f
  have hp₀ : TorusDensity.specBase k K ≫ p₀ = z := by
    rw [← Category.assoc, ← Spec.map_comp, hψ₀, hψl, hl]
  have hover : p₀ ≫ X.hom = 𝟙 _ := by
    set g := p₀ ≫ X.hom
    have hg : TorusDensity.specBase k K ≫ g = TorusDensity.specBase k K := by
      rw [← Category.assoc, hp₀, hz]
    rw [← Spec.map_preimage g] at hg ⊢
    rw [← Spec.map_comp] at hg
    have hg' := Spec.map_injective hg
    rw [Spec.map_eq_id]
    ext x
    apply (algebraMap k K).injective
    exact congrArg (fun φ => φ.hom x) hg'
  exact ⟨Over.homMk p₀ (by simpa using hover), hp₀⟩

/-- A nonempty quasi-compact scheme locally of finite type over an algebraically closed
field has a rational point. -/
theorem exists_section_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme}
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [QuasiCompact f] [Nonempty Y] :
    ∃ σ : Spec (.of K) ⟶ Y, σ ≫ f = 𝟙 _ := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := Y))
  exact ⟨pointOfClosedPoint f y hy, pointOfClosedPoint_comp f y hy⟩

/-- Conjugacy over a field extension of an algebraically closed field `K` gives conjugacy
over `K`: the transporter is a nonempty scheme of finite type over `K`. -/
theorem exists_conj_of_extension {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    [IsAlgClosed K] {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ D.X)
    (w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ D.X)
    (E : Type) [Field E] [Algebra F E]
    (q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))))
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶ D.X)
    (hg : g * (q ≫ toUnit _ ≫ x) * g⁻¹ = q ≫ w) :
    ∃ g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ D.X,
      g' * (toUnit _ ≫ x) * g'⁻¹ = w := by
  have hgo : q ≫ w = g ≫ D.conjugationOrbitMap x := by
    rw [comp_conjugationOrbitMap, ← hg, ← Category.assoc, comp_toUnit]
  let s := pullback.lift q g hgo
  let e0 : Spec (CommRingCat.of E) := (⟨⊥, inferInstance⟩ : PrimeSpectrum E)
  have : Nonempty (pullback w (D.conjugationOrbitMap x)).left := ⟨s.left e0⟩
  have hsq := (IsPullback.of_hasPullback w (D.conjugationOrbitMap x)).map (Over.forget _)
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : LocallyOfFiniteType (D.conjugationOrbitMap x).left := by
    have h := Over.w (D.conjugationOrbitMap x)
    have : LocallyOfFiniteType ((D.conjugationOrbitMap x).left ≫ D.X.hom) := by
      rw [h]; infer_instance
    exact locallyOfFiniteType_of_comp _ D.X.hom
  have : LocallyOfFiniteType (pullback.fst w (D.conjugationOrbitMap x)).left :=
    MorphismProperty.of_isPullback hsq.flip
      (inferInstance : LocallyOfFiniteType (D.conjugationOrbitMap x).left)
  have : QuasiCompact (pullback.fst w (D.conjugationOrbitMap x)).left :=
    MorphismProperty.of_isPullback hsq.flip
      (inferInstance : QuasiCompact (D.conjugationOrbitMap x).left)
  obtain ⟨σ, hσ⟩ := exists_section_of_isAlgClosed (K := K)
    (pullback.fst w (D.conjugationOrbitMap x)).left
  let σ' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶
      pullback w (D.conjugationOrbitMap x) := Over.homMk σ (by
        rw [← Over.w (pullback.fst w (D.conjugationOrbitMap x)), ← Category.assoc, hσ]
        exact Category.id_comp _)
  have hσ' : σ' ≫ pullback.fst w (D.conjugationOrbitMap x) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact hσ
  refine ⟨σ' ≫ pullback.snd w (D.conjugationOrbitMap x), ?_⟩
  rw [← comp_conjugationOrbitMap, Category.assoc, ← pullback.condition, ← Category.assoc, hσ',
    Category.id_comp]

end SimplyConnectedClassRationalProof

open SimplyConnectedClassRationalProof in
/-- Steinberg (1965), Theorem 1.7, for strongly regular points over the algebraic closure. -/
theorem simplyConnectedClassRational : SimplyConnectedClassRationalStatement := by
  intro F _ _ D hsc hqs C c hC hc y hcent hstab
  have : IsGalois F (AlgebraicClosure F) := ⟨⟩
  have hG := hqs.isConnectedReductive
  have : IsAffineHom D.X.hom := hG.isAffineHom
  have : Smooth D.X.hom := hG.smooth
  obtain ⟨V, ρ, hinv, hsep, hrat⟩ := quasiSplitSteinbergQuotient F D hsc hqs
  obtain ⟨w, hw⟩ : ∃ w, w = baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) D y :=
    ⟨_, rfl⟩
  rw [← hw] at hstab
  have hS : IsTorus ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj C) :=
    hC.baseChange
  have hj : IsClosedSubgroup
      ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map c) :=
    hc.baseChange _
  have hcent' : ∀ {Z : Over (Spec (CommRingCat.of (AlgebraicClosure F)))}
      (c' : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj D).X),
      c' * (toUnit Z ≫ (baseChangeBasePointsEquiv _ D).symm w) =
          (toUnit Z ≫ (baseChangeBasePointsEquiv _ D).symm w) * c' →
        ∃ s : Z ⟶ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj C).X,
          s ≫ ((GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map c).hom.hom =
            c' := by
    intro Z c' h
    rw [hw, MulEquiv.symm_apply_apply] at h
    exact hcent c' h
  -- The point `w ≫ ρ` of the class quotient is fixed by the Galois group.
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      TorusDensity.specGal σ ≫ (w ≫ ρ).left = (w ≫ ρ).left := by
    intro σ
    obtain ⟨u, hu⟩ := isConj_iff.mp (hstab σ)
    have h1 := hinv u (D.affinePointMap
      (CommAlgCat.ofHom (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)) w)
    rw [hu, affinePointMap_apply] at h1
    have h2 := congrArg CommaMorphism.left h1
    simp only [Over.comp_left] at h2
    rw [Over.comp_left]
    refine Eq.trans ?_ h2.symm
    rw [Category.assoc]
    rfl
  obtain ⟨v, hv⟩ := exists_rationalPoint_of_fixed V (w ≫ ρ).left (Over.w (w ≫ ρ)) hfix
  have hvz : toUnit _ ≫ v = w ≫ ρ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, ← hv]
    congr 1
  -- Steinberg's rationality and the fibres of the class quotient.
  obtain ⟨x, hx⟩ := hrat v (AlgebraicClosure F) w _ _ hS hj hcent' hvz
  obtain ⟨E, _, _, q, g, hg⟩ := hsep (AlgebraicClosure F) (toUnit _ ≫ x) w _ _ hS hj hcent'
    (by rw [Category.assoc, hx, hvz])
  obtain ⟨g', hg'⟩ := exists_conj_of_extension (AlgebraicClosure F) x w E q g hg
  refine ⟨x, (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) D).symm g'⁻¹, ?_⟩
  apply (baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) D).injective
  have hx' : baseChangeBasePointsEquiv (algebraBaseMap F (AlgebraicClosure F)) D
      (baseChangeSectionHom (algebraBaseMap F (AlgebraicClosure F)) D x) = toUnit _ ≫ x := by
    rw [baseChangeSectionHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply]
    change (Over.homMk (U := Over.mk (algebraBaseMap F (AlgebraicClosure F)))
      (V := Over.mk (𝟙 (Spec (CommRingCat.of F)))) (algebraBaseMap F (AlgebraicClosure F))
        (by simp)) ≫ x = toUnit _ ≫ x
    congr 1
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [hx', ← hw, ← hg']
  group

end Langlands.Stabilization.Elliptic
