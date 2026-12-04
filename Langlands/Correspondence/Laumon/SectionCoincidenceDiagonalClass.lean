import Langlands.Correspondence.Laumon.SectionClassBaseChange
import Langlands.Correspondence.Laumon.SectionCoincidenceAdjunction
import Langlands.Correspondence.Laumon.SectionDiagonalGeometry
import Langlands.Correspondence.Laumon.ConstantExceptionalExchange

/-!
# Coincidence classes from the relative diagonal

The supported class of the moving section is the pullback of the fixed
relative diagonal class. The coefficient map is computed by exceptional
exchange in the projection square. On a rational coincidence point its
restriction is the coefficient map for the fixed section.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S X : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (p : X ⟶ S)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "L[" f "]" => boundedConstructibleUpperStar Λ ℓ f
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "E[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "A[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "C[" f "," g "]" => boundedConstructibleUpperStarComp Λ ℓ f g
local notation "unit(" W ")" => (𝟙_ D[W])
local notation "ε" => Functor.Monoidal.εIso
local notation "P" => pullback p p
local notation "q" => pullback.snd p p
local notation "δ" => pullback.diagonal p

variable {T : Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧} {σ τ : S ⟶ X}

/-- The coefficient map obtained from the second projection of the relative square. -/
def coincidenceCoefficientFromPoint (hσ : σ ≫ p = 𝟙 S) (τ : S ⟶ X)
    (e : L[toPoint P].obj T ⟶ E[q].obj unit(X)) :
    L[toPoint S].obj T ⟶ L[τ].obj (E[p].obj unit(S)) :=
  (upperStarFromPointIso ℓ T τ).inv ≫
    L[τ].map (upperShriekExchangeFromPoint ℓ (isPullback_sectionToRelativeSquare p σ hσ) e)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionClass_transpose_pullback_diagonal (hσ : σ ≫ p = 𝟙 S)
    (e : L[toPoint P].obj T ⟶ E[q].obj unit(X)) (z : R[δ].obj unit(X) ⟶ L[toPoint P].obj T)
    (hz : (A[δ].homEquiv unit(X) (E[q].obj unit(X))) (z ≫ e) =
      sectionClass ℓ q δ (pullback.diagonal_snd p)) :
    (A[σ].homEquiv unit(S) (E[p].obj unit(S))).symm (sectionClass ℓ p σ hσ) =
      supportedClassPullbackFromPoint ℓ T (isPullback_section_diagonal p σ hσ) z ≫
        upperShriekExchangeFromPoint ℓ (isPullback_sectionToRelativeSquare p σ hσ) e := by
  let sqs := isPullback_section_diagonal p σ hσ
  let sqp := isPullback_sectionToRelativeSquare p σ hσ
  let a := upperShriekBaseChange ℓ sqp (unit(X)) ≫ E[p].map (ε L[σ]).inv
  have h : (A[σ].homEquiv unit(S) (E[p].obj unit(S)))
      (supportedClassPullback ℓ sqs (z ≫ e) ≫ a) = sectionClass ℓ p σ hσ := by
    rw [Adjunction.homEquiv_naturality_right, homEquiv_supportedClassPullback, hz]
    simpa only [Category.assoc, a] using
      sectionClass_baseChange ℓ sqp sqs (pullback.diagonal_snd p) hσ
  rw [← h, Equiv.symm_apply_apply]
  simp only [supportedClassPullback_comp, supportedClassPullbackFromPoint_apply,
    upperShriekExchangeFromPoint, Category.assoc, Iso.hom_inv_id_assoc, a]

variable {F : Over (Spec (.of k))}
  [LocallyOfFiniteType F.hom] [QuasiCompact F.hom] [IsSeparated F.hom]
  {i₁ i₂ : F ⟶ S}

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The supported coincidence class is the pullback of the relative diagonal class, followed
by the coefficient exchange to the complex along the fixed section. -/
theorem coincidenceClass_transpose_pullback_diagonal (hσ : σ ≫ p = 𝟙 S)
    (sq : IsPullback i₁ i₂ σ τ)
    (e : L[toPoint P].obj T ⟶ E[q].obj unit(X)) (z : R[δ].obj unit(X) ⟶ L[toPoint P].obj T)
    (hz : (A[δ].homEquiv unit(X) (E[q].obj unit(X))) (z ≫ e) =
      sectionClass ℓ q δ (pullback.diagonal_snd p)) :
    (A[i₂].homEquiv unit(F) (L[τ].obj (E[p].obj unit(S)))).symm
        (coincidenceClass (ℓ := ℓ) p hσ sq) =
      supportedClassPullbackFromPoint ℓ T (sq.paste_horiz (isPullback_section_diagonal p σ hσ)) z ≫
        coincidenceCoefficientFromPoint ℓ p hσ τ e := by
  have h : (A[i₂].homEquiv unit(F) (L[τ].obj (E[p].obj unit(S)))).symm
        (coincidenceClass (ℓ := ℓ) p hσ sq) =
      supportedClassPullback ℓ sq
        ((A[σ].homEquiv unit(S) (E[p].obj unit(S))).symm (sectionClass ℓ p σ hσ)) := by
    apply (A[i₂].homEquiv unit(F) (L[τ].obj (E[p].obj unit(S)))).injective
    rw [Equiv.apply_symm_apply, homEquiv_supportedClassPullback, Equiv.apply_symm_apply,
      coincidenceClass, coincidenceRestriction_eq_upperShriekBaseChange]
  rw [h, sectionClass_transpose_pullback_diagonal ℓ p hσ e z hz, supportedClassPullback_comp,
    ← supportedClassPullbackFromPoint_paste ℓ T sq (isPullback_section_diagonal p σ hσ) z]
  simp only [coincidenceCoefficientFromPoint, supportedClassPullbackFromPoint_apply ℓ T sq,
    Category.assoc, Iso.hom_inv_id_assoc]

private lemma map_eq_of_natIso_comp {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    {G H : C₁ ⥤ C₂} (c : G ≅ H) {A B : C₁} {a b : A ⟶ B}
    (h : H.map a = H.map b) : G.map a = G.map b := by
  rw [← cancel_mono (c.hom.app B), c.hom.naturality, c.hom.naturality, h]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coincidence coefficient map restricted to a rational coincidence point agrees with
that of the fixed section. -/
theorem upperStar_map_coincidenceCoefficientFromPoint_eq [Smooth p.left]
    (hσ : σ ≫ p = 𝟙 S) (hτ : τ ≫ p = 𝟙 S) (x : RationalPoint S) (hx : x ≫ σ = x ≫ τ)
    (e : L[toPoint P].obj T ⟶ E[q].obj unit(X)) :
    L[x].map (coincidenceCoefficientFromPoint ℓ p hσ τ e) =
      L[x].map (coincidenceCoefficientFromPoint ℓ p hτ τ e) := by
  let a := pullback.fst p x
  let b := pullback.snd p x
  let u : point k ⟶ pullback p x := pullback.lift (x ≫ τ) (𝟙 (point k)) (by simp [hτ])
  have fac : u ≫ a = x ≫ τ := pullback.lift_fst _ _ _
  have : IsClosedImmersion x.left := isClosedImmersion_of_comp_eq_id S.hom x.left (Over.w x)
  let sqx := IsPullback.of_hasPullback p x
  have := isIso_upperShriekBaseChange_of_smooth_of_isClosedImmersion ℓ sqx unit(S)
  have hmap : a ≫ sectionToRelativeSquare p σ hσ = a ≫ sectionToRelativeSquare p τ hτ := by
    apply comp_sectionToRelativeSquare_eq
    rw [show a ≫ p = b ≫ x from pullback.condition, Category.assoc, Category.assoc, hx]
  let eσ := upperShriekExchangeFromPoint ℓ (isPullback_sectionToRelativeSquare p σ hσ) e
  let eτ := upperShriekExchangeFromPoint ℓ (isPullback_sectionToRelativeSquare p τ hτ) e
  have h : L[a].map eσ = L[a].map eτ := upperStar_map_upperShriekExchangeFromPoint_eq ℓ sqx
    (isPullback_sectionToRelativeSquare p σ hσ) (isPullback_sectionToRelativeSquare p τ hτ) hx hmap e
  have hu : L[u ≫ a].map eσ = L[u ≫ a].map eτ :=
    map_eq_of_natIso_comp C[u,a] (congrArg (fun z ↦ L[u].map z) h)
  have hxτ : L[x ≫ τ].map eσ = L[x ≫ τ].map eτ := fac ▸ hu
  have hfinal : L[x].map (L[τ].map eσ) = L[x].map (L[τ].map eτ) :=
    map_eq_of_natIso_comp C[x,τ].symm hxτ
  change L[x].map ((upperStarFromPointIso ℓ T τ).inv ≫ L[τ].map eσ) =
    L[x].map ((upperStarFromPointIso ℓ T τ).inv ≫ L[τ].map eτ)
  rw [Functor.map_comp, Functor.map_comp, hfinal]

end Langlands.Henniart.Laumon
