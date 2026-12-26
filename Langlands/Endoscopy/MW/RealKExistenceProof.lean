import Langlands.Endoscopy.MW.RealKExistence
import Langlands.Endoscopy.MW.MatrixCocyclesProof
import Langlands.Endoscopy.MW.RealFamilyProof
import Langlands.Endoscopy.MW.RealPureChartProof
import Langlands.GroupScheme.Reductive.SelfAdjointRealizationProof
import Langlands.Group.RealTwoPowerUnitaryConjugation

/-! # Finiteness of the projected real cohomology and existence of real K-spaces -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Matrix ComplexOrder
open Langlands.Stabilization.Geometric Langlands.Group.AlgebraicMatrixPowers
open Langlands.Group.FormSelfAdjointMean Langlands.Group.PositiveFormNormalization

namespace Langlands.Endoscopy.MW
namespace RealClasses

abbrev RGroup := GroupScheme (Spec (CommRingCat.of ℝ))
abbrev CPoints (G : RGroup) := G.affinePoints (CommAlgCat.of ℝ ℂ)

set_option maxHeartbeats 800000 in
private theorem baseRange {G : RGroup} {n : ℕ} (ρ : MatrixRepresentation G (Fin n)) :
    ((ρ.baseChange (Spec.algebraMap ℝ ℂ)).affineMatrix (CommAlgCat.of ℂ ℂ)).range =
      (ρ.affineMatrix (CommAlgCat.of ℝ ℂ)).range := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(affinePointsBaseChangeMulEquiv ℝ ℂ ℂ G).symm x, ?_⟩
      rw [← MatrixRepresentation.baseChange_affineMatrix_affinePointsBaseChangeMulEquiv,
        MulEquiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      exact ⟨affinePointsBaseChangeMulEquiv ℝ ℂ ℂ G x,
        MatrixRepresentation.baseChange_affineMatrix_affinePointsBaseChangeMulEquiv ρ x⟩

private theorem closedRange {G : GroupScheme (Spec (CommRingCat.of ℂ))} {n : ℕ}
    (hG : IsConnectedReductive G) (ρ : MatrixRepresentation G (Fin n))
    (hρ : IsClosedSubgroup ρ) :
    IsClosed ((ρ.affineMatrix (CommAlgCat.of ℂ ℂ)).range : Set (GL (Fin n) ℂ)) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := G.affinePointsTopologicalSpace (CommAlgCat.of ℂ ℂ)
  exact (ρ.isClosedEmbedding_affineMatrix (CommAlgCat.of ℂ ℂ) hρ).isClosed_range

set_option maxHeartbeats 1200000 in
private theorem equivariant_matrix (G : RGroup) (hG : IsConnectedReductive G) :
    ∃ (n : ℕ) (f : CPoints G →* GL (Fin n) ℂ), Function.Injective f ∧
      IsClosed (f.range : Set (GL (Fin n) ℂ)) ∧ IsPolynomiallyDefined f.range ∧
      (∀ g ∈ f.range, star g ∈ f.range) ∧ ∀ g : CPoints G,
        f (GaloisCocycle.arrow ℝ ℂ Complex.conjAe ≫ g) = conjGL (f g) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement ℝ G hG.isAffineHom inferInstance
  let r : CPoints G →* GL (Fin n) ℂ := ρ.affineMatrix (CommAlgCat.of ℝ ℂ)
  have he (g : CPoints G) : r (GaloisCocycle.arrow ℝ ℂ Complex.conjAe ≫ g) = conjGL (r g) :=
    ρ.affineMatrix_naturality (CommAlgCat.ofHom Complex.conjAe.toAlgHom) g
  have hr : ∀ g ∈ r.range, conjGL g ∈ r.range := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, he g⟩
  let τ := ρ.baseChange (Spec.algebraMap ℝ ℂ)
  have hτ : IsClosedSubgroup τ := ρ.isClosedSubgroup_baseChange (Spec.algebraMap ℝ ℂ) hρ
  have hGC := connectedReductiveFieldExtensionStatement ℝ ℂ G hG
  have hrange : (τ.affineMatrix (CommAlgCat.of ℂ ℂ)).range = r.range := baseRange ρ
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  obtain ⟨J, hJ, hform⟩ := SelfAdjointRealization.exists_posDef_form hGC τ hτ
  rw [hrange] at hform
  obtain ⟨m, hm, hmc, hmA⟩ := exists_real_form r.range (ρ.affineMatrix_range_isPolynomiallyDefined ℂ)
    hr hJ hform
  have hs : conjGL (normalizingMatrix m hm) = normalizingMatrix m hm :=
    Langlands.Group.RealTwoPowerUnitaryConjugation.conjugateEntries_eq_self_of_posDef_square
      (normalizingMatrix_posDef m hm) (normalizingMatrix_mul_self m hm) hmc
  let ψ := τ.positiveFormConjugate m hm
  have hψ : IsClosedSubgroup ψ := τ.isClosedSubgroup_positiveFormConjugate m hm hτ
  have hrange' : (ψ.affineMatrix (CommAlgCat.of ℂ ℂ)).range = (normalizedHom r m hm).range := by
    unfold ψ
    rw [MatrixRepresentation.positiveFormConjugate_affineMatrix]
    simp only [normalizedHom, MonoidHom.range_comp, hrange]
  refine ⟨n, normalizedHom r m hm, ?_, ?_, ?_, star_mem_normalizedHom_range r m hm hmA, ?_⟩
  · let : TopologicalSpace (CPoints G) := G.affinePointsTopologicalSpace (CommAlgCat.of ℝ ℂ)
    have hi : Function.Injective r := (ρ.isClosedEmbedding_affineMatrix (CommAlgCat.of ℝ ℂ) hρ).injective
    exact (MulAut.conj (normalizingMatrix m hm)).injective.comp hi
  · rw [← hrange']
    exact closedRange hGC ψ hψ
  · rw [← hrange']
    have : IsClosedImmersion ψ.hom.hom.left := hψ
    exact ψ.affineMatrix_range_isPolynomiallyDefined ℂ
  · intro g
    rw [normalizedHom_apply, he, normalizedHom_apply, map_mul, map_mul, map_inv, hs]

private def embed (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) : GaloisCocycle.cover ℝ ℂ ⟶ barSpec ℝ :=
  (algSpec (CommRingCat.of ℝ)).map (CommAlgCat.ofHom e.toAlgHom).op

private def barEquiv (G : RGroup) (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) :
    (barSpec ℝ ⟶ G.X) ≃* CPoints G where
  toFun g := embed e ≫ g
  invFun g := (algSpec (CommRingCat.of ℝ)).map (CommAlgCat.ofHom e.symm.toAlgHom).op ≫ g
  left_inv g := by
    dsimp only
    rw [← Category.assoc, embed, ← Functor.map_comp]
    have he : (CommAlgCat.ofHom e.symm.toAlgHom).op ≫ (CommAlgCat.ofHom e.toAlgHom).op =
        𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext x
      exact e.symm_apply_apply x
    rw [he, CategoryTheory.Functor.map_id, Category.id_comp]
  right_inv g := by
    dsimp only
    rw [← Category.assoc, embed, ← Functor.map_comp]
    have he : (CommAlgCat.ofHom e.toAlgHom).op ≫ (CommAlgCat.ofHom e.symm.toAlgHom).op =
        𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext
      exact e.apply_symm_apply _
    rw [he, CategoryTheory.Functor.map_id, Category.id_comp]
  map_mul' x y := MonObj.comp_mul _ _ _

private def conjugation (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) : Gamma :=
  (e.trans Complex.conjAe).trans e.symm

private theorem conjugation_sq (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) :
    conjugation e * conjugation e = 1 := by
  apply AlgEquiv.ext
  intro z
  change e.symm (star (e (e.symm (star (e z))))) = z
  rw [e.apply_symm_apply, star_star, e.symm_apply_apply]

private theorem dichotomy (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) (σ : Gamma) :
    σ = 1 ∨ σ = conjugation e := by
  let a : AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ := σ
  let f := (e.symm.trans a).trans e
  rcases Complex.real_algHom_eq_id_or_conj f.toAlgHom with h | h
  · left
    apply AlgEquiv.ext
    intro z
    have hz : e (a (e.symm (e z))) = e z := DFunLike.congr_fun h (e z)
    rw [e.symm_apply_apply] at hz
    exact e.injective hz
  · right
    apply AlgEquiv.ext
    intro z
    have hz : e (a (e.symm (e z))) = Complex.conjAe (e z) := DFunLike.congr_fun h (e z)
    rw [e.symm_apply_apply] at hz
    exact (e.eq_symm_apply.mpr hz)

private theorem barEquiv_conjugation (G : RGroup) (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ)
    (g : barSpec ℝ ⟶ G.X) :
    barEquiv G e (galArrow (conjugation e) ≫ g) =
      GaloisCocycle.arrow ℝ ℂ Complex.conjAe ≫ barEquiv G e g := by
  change embed e ≫ galArrow (conjugation e) ≫ g = _ ≫ embed e ≫ g
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  unfold embed galArrow GaloisCocycle.arrow
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  ext x
  exact e.apply_symm_apply _

private theorem finite_representatives (G : RGroup) (hG : IsConnectedReductive G)
    (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) :
    ∃ S : Set (barSpec ℝ ⟶ G.X), S.Finite ∧
      ∀ g : barSpec ℝ ⟶ G.X, galArrow (conjugation e) ≫ g = g⁻¹ →
        ∃ b : barSpec ℝ ⟶ G.X, b * g * (galArrow (conjugation e) ≫ b)⁻¹ ∈ S := by
  obtain ⟨n, f, hi, hc, hp, hs, he⟩ := equivariant_matrix G hG
  have hcj : ∀ x ∈ f.range, conjGL x ∈ f.range := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, he g⟩
  obtain ⟨T, hT, -, hcov⟩ := matrixCocyclesFinite n f.range hc hp hs hcj
  let r := f.comp (barEquiv G e).toMonoidHom
  have ht (g : barSpec ℝ ⟶ G.X) : r (galArrow (conjugation e) ≫ g) = conjGL (r g) := by
    change f (barEquiv G e _) = conjGL (f (barEquiv G e _))
    rw [barEquiv_conjugation, he]
  have hr : Function.Injective r := hi.comp (barEquiv G e).injective
  refine ⟨r ⁻¹' T, hT.preimage hr.injOn, fun g hg => ?_⟩
  have hrg : conjGL (r g) = (r g)⁻¹ := by rw [← ht, hg, map_inv]
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hcov (r g) ⟨barEquiv G e g, rfl⟩ hrg
  refine ⟨(barEquiv G e).symm a, ?_⟩
  rw [Set.mem_preimage, map_mul, map_mul, map_inv, ht]
  have hra : r ((barEquiv G e).symm a) = f a := congrArg f ((barEquiv G e).apply_symm_apply a)
  rw [hra]
  exact ha

variable {A : Component ℝ}

private theorem arrow_one : galArrow (1 : Gamma) = 𝟙 _ :=
  GaloisCocycle.arrow_one ℝ (AlgebraicClosure ℝ)

private theorem at_one (c : FixedCocycle A (Iso.refl _)) : A.project (c.val 1) = 1 := by
  have h := c.property.1.2 1 1
  rw [one_mul, arrow_one, Category.id_comp] at h
  have h1 : c.val 1 = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
  rw [h1, Component.project, MonObj.one_comp]

private theorem at_conjugation (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ)
    (c : FixedCocycle A (Iso.refl _)) :
    galArrow (conjugation e) ≫ A.project (c.val (conjugation e)) =
      (A.project (c.val (conjugation e)))⁻¹ := by
  have h := congrArg (A.project (T := barSpec ℝ)) (c.property.1.2 (conjugation e) (conjugation e))
  rw [conjugation_sq, at_one, Component.project, MonObj.mul_comp, Category.assoc] at h
  exact inv_eq_of_mul_eq_one_right h.symm |>.symm

private theorem same_class (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ)
    (c d : FixedCocycle A (Iso.refl _)) (a b : barSpec ℝ ⟶ A.G.X)
    (h : a * A.project (c.val (conjugation e)) * (galArrow (conjugation e) ≫ a)⁻¹ =
      b * A.project (d.val (conjugation e)) * (galArrow (conjugation e) ≫ b)⁻¹) :
    Frame.SameImage A c.val d.val := by
  refine ⟨b⁻¹ * a, fun σ => ?_⟩
  rcases dichotomy e σ with rfl | rfl
  · rw [at_one, at_one, arrow_one, Category.id_comp, mul_one, mul_inv_cancel]
  · rw [MonObj.comp_mul, GrpObj.comp_inv]
    calc
      _ = b⁻¹ * (b * A.project (d.val (conjugation e)) * (galArrow (conjugation e) ≫ b)⁻¹) *
              (galArrow (conjugation e) ≫ b) := by group
      _ = _ := by rw [← h]; group

private theorem finiteClasses (A : Component ℝ) (e : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ) :
    Finite (FixedClasses A (Iso.refl _)) := by
  classical
  obtain ⟨S, hS, hcov⟩ := finite_representatives A.G A.reductive e
  let x (q : FixedClasses A (Iso.refl _)) := A.project (q.out.val (conjugation e))
  choose b hb using fun q : FixedClasses A (Iso.refl _) => hcov (x q) (at_conjugation e q.out)
  let f (q : FixedClasses A (Iso.refl _)) : S :=
    ⟨b q * x q * (galArrow (conjugation e) ≫ b q)⁻¹, hb q⟩
  let := hS.to_subtype
  apply Finite.of_injective f
  intro q q' heq
  have h : Quotient.mk (projectedSetoid A (Iso.refl _)) q.out =
      Quotient.mk (projectedSetoid A (Iso.refl _)) q'.out :=
    Quotient.sound (same_class e q.out q'.out (b q) (b q') (congrArg Subtype.val heq))
  simpa only [Quotient.out_eq] using h

end RealClasses

theorem realImageFinite : RealImageFiniteStatement := by
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  exact fun A => RealClasses.finiteClasses A (IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ)

theorem realKExistence : RealKExistenceStatement := by
  have h := (realFamily.1 realPureChart).mpr realImageFinite
  exact ⟨realImageFinite, h, realFamily.2 h⟩

end Langlands.Endoscopy.MW
