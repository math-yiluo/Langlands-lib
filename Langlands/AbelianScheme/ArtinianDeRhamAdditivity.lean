import Langlands.AbelianScheme.ArtinianDeRhamZeroMorphism
import Langlands.GroupScheme.HomScheme.GraphBaseChange

/-! # Additivity of corrected degree-one de Rham pullback -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.AffineCechDeRham

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

namespace Langlands.AbelianScheme

variable {R : Type u} [CommRing R] {I : Ideal R}
  {A B : AbelianScheme (Spec (CommRingCat.of R))}

local notation "A₀" => quotientBaseChange I A
local notation "B₀" => quotientBaseChange I B
local notation "B₂₀" => quotientBaseChange I (DualMapEquality.square B)

private abbrev reducedSquareIso (I : Ideal R) (B : AbelianScheme (Spec (CommRingCat.of R))) :
    (quotientBaseChange I (DualMapEquality.square B)).toGrp ≅
      (quotientBaseChange I B).toGrp ⊗ (quotientBaseChange I B).toGrp :=
  GroupScheme.baseChangeTensorIso (quotientBaseMap I) B.toGrp B.toGrp

private def squarePr₁ : B₂₀ ⟶ B₀ :=
  Additive.ofMul ((reducedSquareIso I B).hom ≫ fst (B₀).toGrp (B₀).toGrp)

private def squarePr₂ : B₂₀ ⟶ B₀ :=
  Additive.ofMul ((reducedSquareIso I B).hom ≫ snd (B₀).toGrp (B₀).toGrp)

private def squarePair (a b : A₀ ⟶ B₀) : A₀ ⟶ B₂₀ :=
  Additive.ofMul (lift (groupHom a) (groupHom b) ≫ (reducedSquareIso I B).inv)

private lemma squarePair_pr₁ (a b : A₀ ⟶ B₀) : squarePair a b ≫ squarePr₁ = a := by
  change (lift (groupHom a) (groupHom b) ≫ (reducedSquareIso I B).inv) ≫
    ((reducedSquareIso I B).hom ≫ fst (B₀).toGrp (B₀).toGrp) = groupHom a
  rw [Category.assoc, Iso.inv_hom_id_assoc, lift_fst]

private lemma squarePair_pr₂ (a b : A₀ ⟶ B₀) : squarePair a b ≫ squarePr₂ = b := by
  change (lift (groupHom a) (groupHom b) ≫ (reducedSquareIso I B).inv) ≫
    ((reducedSquareIso I B).hom ≫ snd (B₀).toGrp (B₀).toGrp) = groupHom b
  rw [Category.assoc, Iso.inv_hom_id_assoc, lift_snd]

variable [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (hI : I * I = ⊥)
  (V : Scheme.AffineOpenCover.{u} B.X.left) [Finite V.I₀]
  (W : Scheme.AffineOpenCover.{u} (DualMapEquality.square B).X.left) [Finite W.I₀]

private lemma pullback_pair_pr₁ (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (a b : A₀ ⟶ B₀) :
    (deRhamPullbackH1 hI U W (squarePair (A := A) (B := B) a b)).comp
      (deRhamPullbackH1 hI W V (squarePr₁ (I := I) (B := B))) = deRhamPullbackH1 hI U V a := by
  rw [← deRhamPullbackH1_comp hI U W (squarePair a b) V (squarePr₁ (I := I) (B := B)),
    squarePair_pr₁]

private lemma pullback_pair_pr₂ (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (a b : A₀ ⟶ B₀) :
    (deRhamPullbackH1 hI U W (squarePair (A := A) (B := B) a b)).comp
      (deRhamPullbackH1 hI W V (squarePr₂ (I := I) (B := B))) = deRhamPullbackH1 hI U V b := by
  rw [← deRhamPullbackH1_comp hI U W (squarePair a b) V (squarePr₂ (I := I) (B := B)),
    squarePair_pr₂]

private abbrev prPull₁ := deRhamPullbackH1 hI W V (squarePr₁ (I := I) (B := B))
private abbrev prPull₂ := deRhamPullbackH1 hI W V (squarePr₂ (I := I) (B := B))
private abbrev axPull₁ := deRhamPullbackH1 hI V W (squarePair (I := I) (𝟙 B₀) 0)
private abbrev axPull₂ := deRhamPullbackH1 hI V W (squarePair (I := I) 0 (𝟙 B₀))

private lemma axisPullback_surjective :
    Function.Surjective ((axPull₁ hI V W).prod (axPull₂ hI V W)) := by
  rintro ⟨x, y⟩
  refine ⟨prPull₁ hI V W x + prPull₂ hI V W y, Prod.ext ?_ ?_⟩
  · change axPull₁ hI V W (prPull₁ hI V W x + prPull₂ hI V W y) = x
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      pullback_pair_pr₁ hI V W V, pullback_pair_pr₂ hI V W V,
      deRhamPullbackH1_id, deRhamPullbackH1_zero,
      LinearMap.id_apply, LinearMap.zero_apply, add_zero]
  · change axPull₂ hI V W (prPull₁ hI V W x + prPull₂ hI V W y) = y
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      pullback_pair_pr₁ hI V W V, pullback_pair_pr₂ hI V W V,
      deRhamPullbackH1_zero, deRhamPullbackH1_id,
      LinearMap.zero_apply, LinearMap.id_apply, zero_add]

/-- Restriction to the two coordinate axes identifies the degree-one de Rham
module of the abelian self-product with the product of the two modules. -/
def deRhamH1SelfProductEquiv :
    H1 (DualMapEquality.square B).X.hom W ≃ₗ[R] (H1 B.X.hom V × H1 B.X.hom V) := by
  have hB := deRhamH1_finite_free_and_rank B V
  have h₂ := deRhamH1_finite_free_and_rank (DualMapEquality.square B) W
  let := hB.1
  let := hB.2.1
  let := h₂.1
  let := h₂.2.1
  let f := (axPull₁ hI V W).prod (axPull₂ hI V W)
  have hdim : Module.finrank R (H1 (DualMapEquality.square B).X.hom W) ≤
      Module.finrank R (H1 B.X.hom V × H1 B.X.hom V) := by
    rw [finrank_deRhamH1_square B V W, Module.finrank_prod]
  exact LinearEquiv.ofBijective f
    (OrzechProperty.bijective_of_surjective_of_finrank_le f (axisPullback_surjective hI V W) hdim)

private lemma pullback_sumProjections : deRhamPullbackH1 hI W V
    (squarePr₁ (I := I) (B := B) + squarePr₂ (I := I) (B := B)) =
      prPull₁ hI V W + prPull₂ hI V W := by
  let p : B₂₀ ⟶ B₀ := squarePr₁
  let q : B₂₀ ⟶ B₀ := squarePr₂
  let a : B₀ ⟶ B₂₀ := squarePair (𝟙 B₀) 0
  let b : B₀ ⟶ B₂₀ := squarePair 0 (𝟙 B₀)
  have ha : a ≫ (p + q) = 𝟙 B₀ := by
    change squarePair (𝟙 B₀) 0 ≫ (squarePr₁ (I := I) (B := B) + squarePr₂) = _
    rw [Preadditive.comp_add, squarePair_pr₁, squarePair_pr₂, add_zero]
  have hb : b ≫ (p + q) = 𝟙 B₀ := by
    change squarePair 0 (𝟙 B₀) ≫ (squarePr₁ (I := I) (B := B) + squarePr₂) = _
    rw [Preadditive.comp_add, squarePair_pr₁, squarePair_pr₂, zero_add]
  apply LinearMap.ext
  intro x
  apply (deRhamH1SelfProductEquiv hI V W).injective
  apply Prod.ext
  · change (axPull₁ hI V W) (deRhamPullbackH1 hI W V (p + q) x) =
      (axPull₁ hI V W) (prPull₁ hI V W x + prPull₂ hI V W x)
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← deRhamPullbackH1_comp hI V W a V (p + q), ha,
      pullback_pair_pr₁ hI V W V, pullback_pair_pr₂ hI V W V,
      deRhamPullbackH1_zero, deRhamPullbackH1_id, LinearMap.zero_apply, add_zero]
  · change (axPull₂ hI V W) (deRhamPullbackH1 hI W V (p + q) x) =
      (axPull₂ hI V W) (prPull₁ hI V W x + prPull₂ hI V W x)
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← deRhamPullbackH1_comp hI V W b V (p + q), hb,
      pullback_pair_pr₁ hI V W V, pullback_pair_pr₂ hI V W V,
      deRhamPullbackH1_zero, deRhamPullbackH1_id, LinearMap.zero_apply]
    exact (zero_add _).symm

private lemma add_with_productCover
    (W : Scheme.AffineOpenCover.{u} (DualMapEquality.square B).X.left) [Finite W.I₀]
    (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (a b : A₀ ⟶ B₀) :
    deRhamPullbackH1 hI U V (a + b) = deRhamPullbackH1 hI U V a + deRhamPullbackH1 hI U V b := by
  let p : B₂₀ ⟶ B₀ := squarePr₁
  let q : B₂₀ ⟶ B₀ := squarePr₂
  have h : squarePair a b ≫ (p + q) = a + b := by
    change squarePair a b ≫ (squarePr₁ (I := I) (B := B) + squarePr₂) = _
    rw [Preadditive.comp_add, squarePair_pr₁, squarePair_pr₂]
  rw [← h, deRhamPullbackH1_comp hI U W (squarePair a b) V (p + q)]
  change (deRhamPullbackH1 hI U W (squarePair a b)).comp
    (deRhamPullbackH1 hI W V (squarePr₁ (I := I) (B := B) + squarePr₂)) = _
  rw [pullback_sumProjections hI V W, LinearMap.comp_add]
  exact congrArg₂ (· + ·) (pullback_pair_pr₁ hI V W U a b) (pullback_pair_pr₂ hI V W U a b)

omit [Finite W.I₀] in
/-- Corrected pullbacks of actual reduced abelian homomorphisms are additive. -/
theorem deRhamPullbackH1_add (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
    (a b : A₀ ⟶ B₀) :
    deRhamPullbackH1 hI U V (a + b) = deRhamPullbackH1 hI U V a + deRhamPullbackH1 hI U V b := by
  let E := DualMapEquality.square B
  let : CompactSpace E.X.left := QuasiCompact.compactSpace_of_compactSpace E.X.hom
  let C := E.X.left.affineCover.finiteSubcover
  have hC (i : C.I₀) : IsAffineOpen ((C.f i).opensRange) := by
    let : IsAffine (C.X i) := by
      dsimp only [C, Scheme.OpenCover.finiteSubcover_X]
      infer_instance
    exact isAffineOpen_opensRange (C.f i)
  let W := affineCoverOfOpens (fun i => (C.f i).opensRange) hC C.iSup_opensRange
  let : Finite W.I₀ := inferInstanceAs (Finite C.I₀)
  exact add_with_productCover hI V W U a b

end Langlands.AbelianScheme
