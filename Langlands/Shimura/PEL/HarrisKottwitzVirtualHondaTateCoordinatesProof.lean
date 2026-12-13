import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCoordinates

/-! # Matrix coordinates via the biproduct identities -/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem matrix_coordinates (R : Type) [CommRing R]
    {C : Type 1} [Category.{0} C] [Preadditive C] [Linear R C] {A P : C} {m : ℕ}
    (ι : Fin m → (A ⟶ P)) (π : Fin m → (P ⟶ A))
    (h : ∀ i j, ι i ≫ π j = if i = j then 𝟙 A else 0)
    (h' : (∑ i, π i ≫ ι i) = 𝟙 P) :
    ∃ e : End P ≃ₐ[R] Matrix (Fin m) (Fin m) (End A),
      ∀ f i j, (e f i j).asHom = ι j ≫ f.asHom ≫ π i := by
  let E : End P ≃ₗ[R] Matrix (Fin m) (Fin m) (End A) := {
    toFun := fun f => Matrix.of fun i j => End.of (ι j ≫ f.asHom ≫ π i)
    invFun := fun M => End.of (∑ j, ∑ i, π j ≫ (M i j).asHom ≫ ι i)
    map_add' := by
      intro f g
      ext i j
      simp
    map_smul' := by
      intro r f
      ext i j
      simp
    left_inv := by
      intro f
      apply End.ext
      change (∑ j, ∑ i, π j ≫ (ι j ≫ f.asHom ≫ π i) ≫ ι i) = f.asHom
      calc
        _ = (∑ j, π j ≫ ι j) ≫ f.asHom ≫ (∑ i, π i ≫ ι i) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          exact Finset.sum_comm
        _ = _ := by rw [h', Category.id_comp, Category.comp_id]
    right_inv := by
      intro M
      ext i j
      change (ι j ≫ (∑ k, ∑ l, π k ≫ (M l k).asHom ≫ ι l) ≫ π i) = (M i j).asHom
      have hh (j k : Fin m) (X : A ⟶ A) :
          ι j ≫ π k ≫ X = if j = k then X else 0 := by
        rw [← Category.assoc, h]
        split <;> simp
      simp [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, h, hh,
        CategoryTheory.comp_ite] }
  have he (f : End P) (i j : Fin m) : (E f i j).asHom = ι j ≫ f.asHom ≫ π i := rfl
  have hone : E 1 = 1 := by
    ext i j
    rw [he, End.one_asHom, Category.id_comp, h, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hmul (f g : End P) : E (f * g) = E f * E g := by
    ext i j
    simp only [Matrix.mul_apply, End.sum_asHom, End.mul_asHom, he]
    calc
      _ = ι j ≫ g.asHom ≫ (∑ i, π i ≫ ι i) ≫ f.asHom ≫ π i := by simp [h']
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  exact ⟨AlgEquiv.ofLinearEquiv E hone hmul, he⟩

/-- The projections and inclusions are integral, so the same coordinates
work for both the prime-local and rational categories. -/
theorem virtualPowerCoordinates {S : Scheme.{0}} (A : AbelianScheme S) (m : ℕ) :
    VirtualPowerCoordinatesStatement A m := by
  let P := AbelianScheme.pi fun _ : Fin m => A
  let G := fun _ : Fin m => A.toGrp
  let π : Fin m → (P ⟶ A) := fun i => Additive.ofMul (Pi.π G i)
  let ι : Fin m → (A ⟶ P) := fun j => Additive.ofMul (Pi.lift (f := G) fun i =>
    AbelianScheme.groupHom (if j = i then 𝟙 A else 0))
  have h (i j : Fin m) : ι i ≫ π j = if i = j then 𝟙 A else 0 := by
    exact congrArg Additive.ofMul (Pi.lift_comp_π (f := G)
      (fun k => AbelianScheme.groupHom (if i = k then 𝟙 A else 0)) j)
  have hext (f g : P ⟶ P) (hfg : ∀ i, f ≫ π i = g ≫ π i) : f = g := by
    apply Additive.toMul.injective
    exact Pi.hom_ext (f := G) (AbelianScheme.groupHom f) (AbelianScheme.groupHom g) (fun i => congrArg Additive.toMul (hfg i))
  have h' : (∑ i, π i ≫ ι i) = 𝟙 P := by
    apply hext
    intro j
    simp [Preadditive.sum_comp, Category.assoc, h, CategoryTheory.comp_ite]
  refine ⟨P, ι, π, h, h', ?_⟩
  intro R _ C _ _ _ F _
  apply matrix_coordinates R (fun i => F.map (ι i)) (fun i => F.map (π i))
  · intro i j
    rw [← F.map_comp, h]
    split <;> simp
  · simp only [← F.map_comp, ← F.map_sum, h', F.map_id]

end Langlands.Shimura.PEL.KottwitzPointCount
