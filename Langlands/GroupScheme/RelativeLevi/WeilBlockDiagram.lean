import Langlands.GroupScheme.RelativeLevi.BlockPointDiagram
import Langlands.GroupScheme.AffineWeilEmbeddingProduct

/-! # Block coordinates on split Weil restrictions -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.BlockPointModel

variable {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}

/-- A factorization of the three groups by the same set of indices, with each
factor supplied with a single-multiplier block diagram. -/
structure Factors (J : Type) (n : ℕ) {G H : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}
    (t : T.toGrp ⟶ G) (p : H ⟶ G) (δ : H ⟶ T.toGrp) where
  ambient : J → GroupScheme (Spec R)
  upper : J → GroupScheme (Spec R)
  diag : J → CommGroupScheme (Spec R)
  π : ∀ a, G ⟶ ambient a
  ρ : ∀ a, H ⟶ upper a
  τ : ∀ a, T.toGrp ⟶ (diag a).toGrp
  ambient_product : IsPointProduct π
  upper_product : IsPointProduct ρ
  diag_product : IsPointProduct (F := fun a => (diag a).toGrp) τ
  t' : ∀ a, (diag a).toGrp ⟶ ambient a
  p' : ∀ a, upper a ⟶ ambient a
  δ' : ∀ a, upper a ⟶ (diag a).toGrp
  t_comp : ∀ a, t ≫ π a = τ a ≫ t' a
  p_comp : ∀ a, p ≫ π a = ρ a ≫ p' a
  δ_comp : ∀ a, δ ≫ τ a = ρ a ≫ δ' a
  component : ∀ a, Diagram Unit n (T := diag a) (t' a) (p' a) (δ' a)

def Factors.diagram {J : Type} {n : ℕ} {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
    (L : Factors J n (T := T) t p δ) : Diagram J n (T := T) t p δ :=
  Diagram.product (D := L.diag) L.ambient_product L.upper_product L.diag_product L.t_comp
    L.p_comp L.δ_comp L.component

end Langlands.GroupScheme.BlockPointModel

namespace Langlands.GroupScheme.AffineWeil

open BlockPointModel Langlands.Algebra.SeparableTensor

variable (k K Ω : Type u) [CommRing k] [CommRing K] [CommRing Ω]
  [Algebra k K] [Algebra k Ω] [Module.Finite k K] [Module.Projective k K]
  [Finite (K →ₐ[k] Ω)] (hsplit : Function.Bijective (embeddingEvaluation k K Ω))
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

local notation "F₀" => GroupScheme.baseChange (algebraBaseMap k Ω)
local notation "q₀" a => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))

/-- Projection of the pulled-back Weil group onto one embedding factor. -/
abbrev factorProjection (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (a : K →ₐ[k] Ω) :
    embeddingRestrictionBaseChange k K Ω G ⟶ embeddingFactor k K Ω G a :=
  (embeddingProductIsoOfBijective k K Ω hsplit G).hom ≫ Limits.Pi.π (embeddingFactor k K Ω G) a

theorem factorProjection_naturality (f : H ⟶ G) (a : K →ₐ[k] Ω) :
    (F₀).map (map k K f) ≫ factorProjection k K Ω hsplit G a =
      factorProjection k K Ω hsplit H a ≫ (GroupScheme.baseChange (q₀ a)).map f := by
  unfold factorProjection
  rw [← Category.assoc, embeddingProductIsoOfBijective_naturality, Category.assoc,
    embeddingProductMap_π, Category.assoc]

variable {T : CommGroupScheme (Spec (CommRingCat.of K))}
  [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
  {n : ℕ} {J : Type}

/-- Each embedding contributes one block model. Reindexing lets the matrix labels
live in the small universe, even when the rings live in a larger one. -/
def blockFactors (e : J ≃ (K →ₐ[k] Ω)) (t : T.toGrp ⟶ G) (p : H ⟶ G) (δ : H ⟶ T.toGrp)
    (L : ∀ a : K →ₐ[k] Ω, Diagram Unit n
      (T := (CommGroupScheme.baseChange (q₀ a)).obj T)
      ((GroupScheme.baseChange (q₀ a)).map t) ((GroupScheme.baseChange (q₀ a)).map p)
      ((GroupScheme.baseChange (q₀ a)).map δ)) :
    Factors J n (T := (CommGroupScheme.baseChange (algebraBaseMap k Ω)).obj
      (commGroupScheme k K T.toGrp))
      ((F₀).map (map k K t)) ((F₀).map (map k K p)) ((F₀).map (map k K δ)) where
  ambient a := embeddingFactor k K Ω G (e a)
  upper a := embeddingFactor k K Ω H (e a)
  diag a := (CommGroupScheme.baseChange (q₀ (e a))).obj T
  π a := factorProjection k K Ω hsplit G (e a)
  ρ a := factorProjection k K Ω hsplit H (e a)
  τ a := factorProjection k K Ω hsplit T.toGrp (e a)
  ambient_product := isPointProduct_of_iso _ e (embeddingProductIsoOfBijective k K Ω hsplit G)
  upper_product := isPointProduct_of_iso _ e (embeddingProductIsoOfBijective k K Ω hsplit H)
  diag_product := isPointProduct_of_iso (embeddingFactor k K Ω T.toGrp) e
    (embeddingProductIsoOfBijective k K Ω hsplit T.toGrp)
  t' a := (GroupScheme.baseChange (q₀ (e a))).map t
  p' a := (GroupScheme.baseChange (q₀ (e a))).map p
  δ' a := (GroupScheme.baseChange (q₀ (e a))).map δ
  t_comp a := factorProjection_naturality k K Ω hsplit t (e a)
  p_comp a := factorProjection_naturality k K Ω hsplit p (e a)
  δ_comp a := factorProjection_naturality k K Ω hsplit δ (e a)
  component a := L (e a)

end Langlands.GroupScheme.AffineWeil
