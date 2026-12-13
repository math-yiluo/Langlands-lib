import Langlands.GroupScheme.RelativeLevi.BlockFactorProduct
import Langlands.GroupScheme.RelativeLevi.BlockDiagramDescent

/-! # Descent from products of split block diagrams -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.BlockPointModel

variable {J : Type}

/-- Monicity in a product can be checked on its components. Only the source
projections need to be jointly injective on points. -/
theorem IsPointProduct.mono {S : Scheme.{u}} {H G : GroupScheme S}
    {K F : J → GroupScheme S} {ρ : ∀ a, H ⟶ K a} {π : ∀ a, G ⟶ F a}
    {f : H ⟶ G} {g : ∀ a, K a ⟶ F a} (hρ : IsPointProduct ρ)
    (comm : ∀ a, f ≫ π a = ρ a ≫ g a) (hg : ∀ a, Mono (g a).hom.hom) :
    Mono f.hom.hom := by
  constructor
  intro V x y h
  apply (hρ V).injective
  funext a
  have := hg a
  apply (cancel_mono (g a).hom.hom).mp
  change (x ≫ (ρ a).hom.hom) ≫ _ = (y ≫ (ρ a).hom.hom) ≫ _
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← comm, Grp.comp_hom_hom,
    ← Category.assoc, h, Category.assoc]

variable {R : CommRingCat.{u}} {n : ℕ} {G H : GroupScheme (Spec R)}
  {T : CommGroupScheme (Spec R)} {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
  (L : Factors J n (T := T) t p δ)

/-- The diagonal and triangular arrows are monic if the component arrows are closed. -/
theorem Factors.mono (ht : ∀ a, IsClosedSubgroup (L.t' a))
    (hp : ∀ a, IsClosedSubgroup (L.p' a)) : Mono t.hom.hom ∧ Mono p.hom.hom := by
  constructor
  · apply L.diag_product.mono L.t_comp
    intro a
    have : IsClosedImmersion (L.t' a).hom.hom.left := ht a
    exact Over.mono_of_mono_left _
  · apply L.upper_product.mono L.p_comp
    intro a
    have : IsClosedImmersion (L.p' a).hom.hom.left := hp a
    exact Over.mono_of_mono_left _

/-- A product of closed block diagrams presents a split Borel pair. -/
def Factors.presentation [Fintype J] [DecidableEq J] (ht : ∀ a, IsClosedSubgroup (L.t' a))
    (hp : ∀ a, IsClosedSubgroup (L.p' a)) : BlockPresentation (T := T) t p :=
  L.diagram.presentation (L.mono ht hp).1 (L.mono ht hp).2

/-- A factorization in which each embedding factor has closed inclusions. -/
structure ClosedFactors (J : Type) (n : ℕ) {G H : GroupScheme (Spec R)}
    {T : CommGroupScheme (Spec R)} (t : T.toGrp ⟶ G) (p : H ⟶ G) (δ : H ⟶ T.toGrp)
    extends Factors J n (T := T) t p δ where
  t_closed : ∀ a, IsClosedSubgroup (t' a)
  p_closed : ∀ a, IsClosedSubgroup (p' a)

/-- Products preserve closedness on each individual factor. -/
def ClosedFactors.product {I : Type} {J : I → Type}
    {F K : I → GroupScheme (Spec R)} {D : I → CommGroupScheme (Spec R)}
    {π : ∀ i, G ⟶ F i} {ρ : ∀ i, H ⟶ K i} {τ : ∀ i, T.toGrp ⟶ (D i).toGrp}
    {t' : ∀ i, (D i).toGrp ⟶ F i} {p' : ∀ i, K i ⟶ F i} {δ' : ∀ i, K i ⟶ (D i).toGrp}
    (hπ : IsPointProduct π) (hρ : IsPointProduct ρ)
    (hτ : IsPointProduct (F := fun i => (D i).toGrp) τ)
    (ht : ∀ i, t ≫ π i = τ i ≫ t' i) (hp : ∀ i, p ≫ π i = ρ i ≫ p' i)
    (hδ : ∀ i, δ ≫ τ i = ρ i ≫ δ' i)
    (M : ∀ i, ClosedFactors (J i) n (T := D i) (t' i) (p' i) (δ' i)) :
    ClosedFactors (Σ i, J i) n (T := T) t p δ where
  toFactors := Factors.product (J := J) (D := D) hπ hρ hτ ht hp hδ (fun i => (M i).toFactors)
  t_closed a := (M a.1).t_closed a.2
  p_closed a := (M a.1).p_closed a.2

/-- A closed factorization on an étale cover suffices for descent. -/
theorem ClosedFactors.descend [Finite J] {S : Scheme.{u}} (b : Spec R ⟶ S)
    [Etale b] [Surjective b] {G H : GroupScheme S} {T : CommGroupScheme S}
    {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
    (M : ClosedFactors J n (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map t) ((GroupScheme.baseChange b).map p)
      ((GroupScheme.baseChange b).map δ)) : IsBlockBorelPair (T := T) t p := by
  classical
  let := Fintype.ofFinite J
  exact IsBlockBorelPair.of_presentation b (M.toFactors.presentation M.t_closed M.p_closed)

end Langlands.GroupScheme.BlockPointModel
