import Langlands.Endoscopy.LocalDuality.TorusCup
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.Rational.QuadraticReductiveCoboundaryNeighborhood

/-! # A fixed opposite-Borel torus for quadratic first cohomology -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open GaloisCocycle GaloisPointComparison

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false

variable {F Q : Type u} [Field F] [Infinite F] [Field Q] [Algebra F Q]
  [FiniteDimensional F Q] [IsGalois F Q]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A twisted value lies in any given nonempty open cell after changing the cochain. -/
private theorem exists_twist_in_openCell {X : Over (Spec (CommRingCat.of Q))}
    (hG : IsConnectedReductive G) (ξ : Cocycle G (cover F Q)) (σ : Q ≃ₐ[F] Q)
    (hσ : σ ≠ 1) (m : X ⟶ (baseChanged F Q G).X) [IsOpenImmersion m.left]
    (o : RationalPoint Q X) :
    ∃ (f : cover F Q ⟶ G.X) (x : RationalPoint Q X),
      x ≫ m = (baseChangeCoeffEquiv F Q G).symm (value (ξ.twist f) σ) := by
  have hWn : (Set.range m.left).Nonempty := ⟨_, o.left (IsLocalRing.closedPoint Q), rfl⟩
  have hd := galoisTwistedPointDensity_of_isGalois F Q G hG σ hσ (value ξ σ)
  obtain ⟨x, hx, hxD⟩ := hd.inter_open_nonempty _ (IsOpenImmersion.isOpen_range m.left) hWn
  obtain ⟨f, y, hy⟩ := Set.mem_iUnion.mp hxD
  refine ⟨f, ?_⟩
  rw [value_twist]
  apply Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.exists_lift_openImmersion
  rintro _ ⟨y', rfl⟩
  have : Subsingleton ↥(Over.mk (𝟙 (Spec (CommRingCat.of Q)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Q))
  rw [show y' = y from Subsingleton.elim _ _]
  exact hy.symm ▸ hx

/-- Over an infinite field the torus of a quadratic pair of opposite Borels works for
all cocycles on that quadratic cover. -/
theorem IsQuadraticOppositeBorelTorus.exists_representative
    {t : T.toGrp ⟶ G} (ht : IsQuadraticOppositeBorelTorus Q t)
    (hG : IsConnectedReductive G) (ξ : Cocycle G (cover F Q)) :
    ∃ δ : Cocycle T.toGrp (cover F Q), (δ.map t).Cohomologous ξ := by
  have hQ := ht.1
  have hGQ := connectedReductiveFieldExtensionStatement F Q G hG
  let b := algebraBaseMap F Q
  let GQ := (GroupScheme.baseChange b).obj G
  let TQ := (CommGroupScheme.baseChange b).obj T
  let tQ := (GroupScheme.baseChange b).map t
  let : IsAffineHom GQ.X.hom := hGQ.isAffineHom
  let : IsAffine GQ.X.left := isAffine_of_isAffineHom GQ.X.hom
  let : Smooth GQ.X.hom := hGQ.smooth
  let : IsClosedImmersion t.hom.hom.left := ht.2.1.2.1
  let : Mono t.hom.hom := Over.mono_of_mono_left _
  let : IsClosedImmersion tQ.hom.hom.left := (ht.2.1.2.1.baseChange b)
  let : Mono tQ.hom.hom := Over.mono_of_mono_left _
  obtain ⟨σ, χ, hσ, hC, hU⟩ := ht.exists_dynamicData hG
  change (Gm (Spec (CommRingCat.of Q))).toGrp ⟶ GQ at χ
  let U := Dynamic.Affine.unipotentScheme (G := GQ) χ
  let V := Dynamic.Affine.unipotentScheme (G := GQ) (Dynamic.oppositeCocharacter χ)
  let m : U.X ⊗ (TQ.X ⊗ V.X) ⟶ GQ.X :=
    Dynamic.torusOppositeCell (G := GQ) (T := TQ) χ tQ
  let p : U.X ⊗ (TQ.X ⊗ V.X) ⟶ TQ.X := snd U.X (TQ.X ⊗ V.X) ≫ fst TQ.X V.X
  have hC' : (Dynamic.centralizer χ).IsRepresentedBy tQ := ⟨inferInstance, hC.symm⟩
  let hmOpen : IsOpenImmersion m.left :=
    Dynamic.isOpenImmersion_torusOppositeCell (G := GQ) (T := TQ) χ tQ hC'
  let : IsOpenImmersion m.left := hmOpen
  let o : RationalPoint Q (U.X ⊗ (TQ.X ⊗ V.X)) := lift 1 (lift 1 1)
  obtain ⟨f, x, hx⟩ := exists_twist_in_openCell hG ξ σ hσ m o
  let x₁ : rationalPoints U := x ≫ fst U.X (TQ.X ⊗ V.X)
  let x₂ : rationalPoints TQ.toGrp := x ≫ p
  let x₃ : rationalPoints V := x ≫ snd U.X (TQ.X ⊗ V.X) ≫ snd TQ.X V.X
  have hx' : lift x₁ (lift x₂ x₃) = x := by
    apply CartesianMonoidalCategory.hom_ext
    · exact lift_fst _ _
    rw [lift_snd]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      simp only [x₂, p, Category.assoc]
    rw [lift_snd]
    simp only [x₃, Category.assoc]
  rw [← hx'] at hx
  obtain ⟨δ, hcoh, _⟩ := exists_torusCocycle_of_torusOppositeCell (F := F) (Q := Q)
    (G := G) (T := T) (t := t) χ hQ σ hσ hU hmOpen ξ f x₁ x₂ x₃ hx
  exact ⟨δ, hcoh⟩

open Endoscopy.LocalDuality

/-- Apply the cell argument to the scheme cocycle with the given Galois values. -/
theorem IsQuadraticOppositeBorelTorus.surjective_schemeH1Map
    {t : T.toGrp ⟶ G} (ht : IsQuadraticOppositeBorelTorus Q t)
    (hG : IsConnectedReductive G) : Function.Surjective (schemeH1Map F Q t) := by
  rintro ⟨x, c, _, rfl⟩
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let ξ : Cocycle G (cover F Q) := ofValues c.val c.property
  obtain ⟨δ, f, hf⟩ := ht.exists_representative hG ξ
  let d : Endoscopy.TwistedConjugacy.Cocycle (Q ≃ₐ[F] Q)
    (affinePoints T.toGrp (CommAlgCat.of F Q)) := ⟨value δ, value_mul δ⟩
  refine ⟨lcClass d (IsLocallyConstant.of_discrete _), Subtype.ext (Quotient.sound ⟨f, ?_⟩)⟩
  intro σ
  have h : value ξ σ = value ((δ.map t).twist f) σ := hf (𝟙 _) (arrow F Q σ)
  rw [value_twist] at h
  unfold ξ at h
  rw [value_ofValues] at h
  exact h

end Langlands.GroupScheme
