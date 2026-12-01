import Langlands.AbelianScheme.BaseChangeMorphismNormalization
import Langlands.AbelianScheme.ArtinianHodgeClosedForms
import Langlands.AbelianScheme.RelativeGlobalUnits
import Langlands.AlgebraicGeometry.AffineCechDeRhamHodgeFrames
import Langlands.AlgebraicGeometry.AffineCechDeRhamMorphismLifting

/-! # From Hodge preservation to an abelian-scheme homomorphism lift -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)
open Langlands.Scheme
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} {κ : Type u} [Fintype κ]
  (g : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated g] (V : Scheme.AffineOpenCover.{u} Y)
  (E : SheafOfModules.free (R := Y.ringCatSheaf) κ ≅ relativeDifferentials g)

/-- Restrict the global frame to each affine tuple intersection. -/
def tupleBasisOfFrame {p : ℕ} (τ : Fin (p + 1) → V.I₀) :
    Module.Basis κ (tupleSections g V τ) Ω[(tupleSections g V τ)⁄R] :=
  hodgeOneBasis g E _ (isAffineOpen_inter g V τ)

/-- A differential frame whose vectors are closed on the affine cover gives
compatible closed forms forming bases on all the tuple intersections. -/
def closedFormBasisOfFrame
    (hE : ∀ (τ : Fin 1 → V.I₀) (k : κ),
      RelativeForms.dOne R (tupleSections g V τ) (tupleBasisOfFrame g V E τ k) = 0) :
    ClosedFormBasis g V κ where
  basis := tupleBasisOfFrame g V E
  forms k := ⟨fun τ => tupleBasisOfFrame g V E τ k, by
    constructor
    · funext τ
      rw [cechD_zero_eq_sub_restrict]
      have hc (θ : Fin 1 → Fin 2) :
          restrictCochain (oneForms g) (fun σ => tupleBasisOfFrame g V E σ k) τ θ =
            tupleBasisOfFrame g V E τ k :=
        hodgeOneBasis_restrict g E (isAffineOpen_inter g V (τ ∘ θ))
          (isAffineOpen_inter g V τ) (inter_le_comp τ θ) k
      rw [hc, hc, sub_self]
      rfl
    · funext τ
      exact hE τ k⟩
  basis_apply τ i k :=
    (hodgeOneBasis_restrict g E (isAffineOpen_inter g V (τ ∘ (fun _ : Fin 1 => i)))
      (isAffineOpen_inter g V τ) (inter_le_comp τ _) k).symm

end Langlands.AlgebraicGeometry.AffineCechDeRham

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] (A B : AbelianScheme (Spec (CommRingCat.of R)))
  (I : Ideal R) (hI : I * I = ⊥)
  {U : Scheme.AffineOpenCover.{u} A.X.left} {V : Scheme.AffineOpenCover.{u} B.X.left}
  [Finite U.I₀] [Finite V.I₀]
  (f : (baseChange (quotientBaseMap I)).obj A ⟶ (baseChange (quotientBaseMap I)).obj B)

/-- The given reduced homomorphism viewed over the thicker base. -/
abbrev reducedHomToThickTarget : quotientReduction A.X.hom I ⟶ B.X.left :=
  hom f ≫ quotientReductionMap B.X.hom I

lemma reducedHomToThickTarget_over :
    reducedHomToThickTarget A B I f ≫ B.X.hom = quotientReductionMap A.X.hom I ≫ A.X.hom := by
  change (hom f ≫ pullback.fst B.X.hom (quotientBaseMap I)) ≫ B.X.hom = _
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (hom f ≫ ((baseChange (quotientBaseMap I)).obj B).X.hom) ≫ quotientBaseMap I = _
  rw [(groupHom f).hom.hom.w]
  exact pullback.condition.symm

private lemma quotientReduction_appTop_surjective :
    Function.Surjective (pullback.snd A.X.hom (quotientBaseMap I)).appTop.hom := by
  let p := pullback.snd A.X.hom (quotientBaseMap I)
  have hp : IsIso p.appTop := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions _ _ p
    inferInstance inferInstance inferInstance ⊤
  exact (ConcreteCategory.bijective_of_isIso p.appTop).2

/-- A reduced abelian homomorphism lifts when its corrected de Rham pullback
preserves the Hodge step on a pair of compatible finite affine covers and a
closed-form basis is supplied for the target. -/
theorem exists_hom_lift_of_hodge_preservation {κ : Type u} [Fintype κ]
    (e : ClosedFormBasis B.X.hom V κ) (β : U.I₀ → V.I₀)
    (hβ : ∀ i, quotientReductionMap A.X.hom I ⁻¹ᵁ coverOpens U i ≤
      (reducedHomToThickTarget A B I f) ⁻¹ᵁ coverOpens V (β i))
    (h : ∀ z ∈ hodgeF1 B.X.hom V, reductionPullbackH1 A.X.hom I hI
      (reducedHomToThickTarget A B I f) (reducedHomToThickTarget_over A B I f) β hβ z ∈
        hodgeF1 A.X.hom U) :
    ∃ u : A ⟶ B, (baseChange (quotientBaseMap I)).map u = f := by
  obtain ⟨l, hl, hl₀⟩ := exists_lift_of_reductionPullbackH1_maps_hodgeF1 I _ β hβ hI _ e
    (quotientReduction_appTop_surjective A I) h
  exact exists_hom_of_baseChange_scheme_lift (quotientBaseMap I) f l hl hl₀

/-- Over a local rational base, Hodge preservation on compatible finite affine
covers suffices to lift the actual reduced abelian homomorphism. -/
theorem exists_hom_lift_of_hodge_preservation_local [IsLocalRing R] [Algebra ℚ R]
    (β : U.I₀ → V.I₀)
    (hβ : ∀ i, quotientReductionMap A.X.hom I ⁻¹ᵁ coverOpens U i ≤
      (reducedHomToThickTarget A B I f) ⁻¹ᵁ coverOpens V (β i))
    (h : ∀ z ∈ hodgeF1 B.X.hom V, reductionPullbackH1 A.X.hom I hI
      (reducedHomToThickTarget A B I f) (reducedHomToThickTarget_over A B I f) β hβ z ∈
        hodgeF1 A.X.hom U) :
    ∃ u : A ⟶ B, (baseChange (quotientBaseMap I)).map u = f := by
  obtain ⟨κ, hκ, E, hE⟩ := exists_hodgeFrame_closed B V
  let := hκ
  exact exists_hom_lift_of_hodge_preservation A B I hI f
    (closedFormBasisOfFrame B.X.hom V E hE) β hβ h

end Langlands.AbelianScheme
