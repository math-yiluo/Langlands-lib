import Langlands.GroupScheme.RelativeLevi.WeilBlockDiagram

/-! # Nested products of block coordinates -/

set_option autoImplicit false
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.BlockPointModel

variable {I : Type} {J : I → Type}

section Points

variable {S S' : Scheme.{u}} {G : GroupScheme S} {F : I → GroupScheme S}
  {π : ∀ i, G ⟶ F i}

/-- Products detected on all tests are preserved by any change of base. -/
theorem IsPointProduct.baseChange (h : IsPointProduct π) (b : S' ⟶ S) :
    IsPointProduct (F := fun i => (GroupScheme.baseChange b).obj (F i))
      (fun i => (GroupScheme.baseChange b).map (π i)) := by
  intro V
  let e := (baseChangePointsEquiv b G V).toEquiv.trans
    ((Equiv.ofBijective _ (h ((Over.map b).obj V))).trans
      (Equiv.piCongrRight fun i => (baseChangePointsEquiv b (F i) V).toEquiv.symm))
  convert e.bijective using 1
  funext x i
  apply (baseChangePointsEquiv b (F i) V).injective
  rw [baseChangePointsEquiv_comp]
  exact ((baseChangePointsEquiv b (F i) V).apply_symm_apply _).symm

/-- Successive product projections give a product indexed by pairs. -/
theorem IsPointProduct.sigma (h : IsPointProduct π) {L : ∀ i, J i → GroupScheme S}
    {q : ∀ i j, F i ⟶ L i j} (hq : ∀ i, IsPointProduct (q i)) :
    IsPointProduct (F := fun a : Σ i, J i => L a.1 a.2) (fun a => π a.1 ≫ q a.1 a.2) := by
  intro V
  let e := (Equiv.ofBijective _ (h V)).trans
    ((Equiv.piCongrRight fun i => Equiv.ofBijective _ (hq i V)).trans
      (Equiv.piCurry fun i j => V ⟶ (L i j).X).symm)
  convert e.bijective using 1
  funext x a
  exact (Category.assoc x (π a.1).hom.hom (q a.1 a.2).hom.hom).symm

private theorem nested_square {H : GroupScheme S} {K : I → GroupScheme S}
    {ρ : ∀ i, H ⟶ K i} {p : H ⟶ G} {p' : ∀ i, K i ⟶ F i}
    (hp : ∀ i, p ≫ π i = ρ i ≫ p' i) (i : I) {U V : GroupScheme S}
    {a : F i ⟶ V} {b : K i ⟶ U} {f : U ⟶ V} (hf : p' i ≫ a = b ≫ f) :
    p ≫ π i ≫ a = (ρ i ≫ b) ≫ f := by
  rw [← Category.assoc, hp, Category.assoc, hf, Category.assoc]

end Points

variable {R : CommRingCat.{u}} {n : ℕ}
  {G H : GroupScheme (Spec R)} {T : CommGroupScheme (Spec R)}
  {t : T.toGrp ⟶ G} {p : H ⟶ G} {δ : H ⟶ T.toGrp}
  {F K : I → GroupScheme (Spec R)} {D : I → CommGroupScheme (Spec R)}
  {π : ∀ i, G ⟶ F i} {ρ : ∀ i, H ⟶ K i} {τ : ∀ i, T.toGrp ⟶ (D i).toGrp}
  {t' : ∀ i, (D i).toGrp ⟶ F i} {p' : ∀ i, K i ⟶ F i} {δ' : ∀ i, K i ⟶ (D i).toGrp}

set_option maxHeartbeats 600000 in
/-- Combine compatible products of factor diagrams with possibly different numbers
of factors in each component. -/
def Factors.product (hπ : IsPointProduct π) (hρ : IsPointProduct ρ)
    (hτ : IsPointProduct (F := fun i => (D i).toGrp) τ)
    (ht : ∀ i, t ≫ π i = τ i ≫ t' i) (hp : ∀ i, p ≫ π i = ρ i ≫ p' i)
    (hδ : ∀ i, δ ≫ τ i = ρ i ≫ δ' i)
    (L : ∀ i, Factors (J i) n (T := D i) (t' i) (p' i) (δ' i)) :
    Factors (Σ i, J i) n (T := T) t p δ where
  ambient a := (L a.1).ambient a.2
  upper a := (L a.1).upper a.2
  diag a := (L a.1).diag a.2
  π a := π a.1 ≫ (L a.1).π a.2
  ρ a := ρ a.1 ≫ (L a.1).ρ a.2
  τ a := τ a.1 ≫ (L a.1).τ a.2
  ambient_product := hπ.sigma (J := J) (L := fun i => (L i).ambient) (q := fun i => (L i).π) (fun i => (L i).ambient_product)
  upper_product := hρ.sigma (J := J) (L := fun i => (L i).upper) (q := fun i => (L i).ρ) (fun i => (L i).upper_product)
  diag_product := hτ.sigma (J := J) (q := fun i => (L i).τ) (L := fun i j => ((L i).diag j).toGrp) (fun i => (L i).diag_product)
  t' a := (L a.1).t' a.2
  p' a := (L a.1).p' a.2
  δ' a := (L a.1).δ' a.2
  t_comp a := nested_square ht a.1 ((L a.1).t_comp a.2)
  p_comp a := nested_square hp a.1 ((L a.1).p_comp a.2)
  δ_comp a := nested_square hδ a.1 ((L a.1).δ_comp a.2)
  component a := (L a.1).component a.2

end Langlands.GroupScheme.BlockPointModel
