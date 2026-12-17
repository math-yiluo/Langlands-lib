import Langlands.GroupScheme.FixedWeil.NormComponents
import Langlands.GroupScheme.FiniteFreeAlgebraUnits

/-! # The norm factors through the connected group of unrestricted points -/

noncomputable section
universe u v w

open CategoryTheory Multiplicative
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable {K C X : Type u} [Field K] [CommRing C] [Algebra K C] [AddCommGroup X]
  {W : Type v} [Group W] (ρ : W →* (C →ₐ[K] C)) (τ : W →* (X ≃ₗ[ℤ] X))

section Norm
variable [Fintype W] (A : CommAlgCat.{u} (CommRingCat.of K))

omit [Fintype W] in
private theorem act_mul (g h : W) (z : C ⊗[K] A) :
    act ρ A (g * h) z = act ρ A g (act ρ A h z) := by
  unfold act
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, map_mul]
  rfl

private def orbitProduct : (Multiplicative X →* (C ⊗[K] A)ˣ) →* points ρ τ A where
  toFun χ := ⟨{
    toFun := fun x => ∏ w : W, Units.map (act ρ A w).toMonoidHom (χ (ofAdd (τ w⁻¹ x.toAdd)))
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [toAdd_mul, map_add, ofAdd_add, map_mul, Finset.prod_mul_distrib] }, by
    intro g x
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [map_prod]
    symm
    refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
    have he : τ (g * h)⁻¹ (τ g x) = τ h⁻¹ x := by
      change (τ (g * h)⁻¹ * τ g) x = _
      rw [← map_mul, mul_inv_rev, inv_mul_cancel_right]
    rw [show Equiv.mulLeft g h = g * h from rfl, he]
    exact Units.ext (act_mul ρ A g h _).symm⟩
  map_one' := by
    apply Subtype.ext
    ext x
    simp
  map_mul' := by
    intro a b
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    simp [Finset.prod_mul_distrib]

private theorem orbitProduct_fixed (z : points ρ τ A) :
    orbitProduct ρ τ A z.val = z ^ Nat.card W := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have he (g : W) : Units.map (act ρ A g).toMonoidHom (z.val (ofAdd (τ g⁻¹ x.toAdd))) = z.val x := by
    rw [← z.property]
    change z.val (ofAdd ((τ g * τ g⁻¹) x.toAdd)) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  change (∏ g : W, Units.map (act ρ A g).toMonoidHom (z.val (ofAdd (τ g⁻¹ x.toAdd)))) =
    (z.val ^ Nat.card W) x
  simp only [he, Finset.prod_const, Finset.card_univ, MonoidHom.pow_apply, Nat.card_eq_fintype_card]

private theorem orbitProduct_natural {B : CommAlgCat.{u} (CommRingCat.of K)} (f : A ⟶ B)
    (χ : Multiplicative X →* (C ⊗[K] A)ˣ) :
    map ρ τ f (orbitProduct ρ τ A χ) = orbitProduct ρ τ B
      ((Units.map ((AffineWeil.tensorFunctor K C).map f).hom.toMonoidHom).comp χ) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change (Units.map ((AffineWeil.tensorFunctor K C).map f).hom.toMonoidHom)
    (∏ g : W, Units.map (act ρ A g).toMonoidHom (χ (ofAdd (τ g⁻¹ x.toAdd)))) = ∏ g : W,
      Units.map (act ρ B g).toMonoidHom (Units.map ((AffineWeil.tensorFunctor K C).map f).hom.toMonoidHom
        (χ (ofAdd (τ g⁻¹ x.toAdd))))
  erw [map_prod]
  exact Finset.prod_congr rfl fun g _ => Units.ext (act_naturality ρ f g _)

end Norm

private theorem swap_map {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (y : A ⊗[K] C) :
    Algebra.TensorProduct.map (AlgHom.id K C) f (Algebra.TensorProduct.comm K A C y) =
    Algebra.TensorProduct.comm K B C (Algebra.TensorProduct.map f (AlgHom.id K C) y) := by
  refine TensorProduct.inductionOn y ?_ ?_
  · intro a b
    simp
  · intro x z hx hz
    simp only [map_add, hx, hz]

open FiniteFreeAlgebraUnits in
private theorem unitFamily [Module.Finite K C] (u : (C ⊗[K] K)ˣ) :
    let k := CommAlgCat.of (CommRingCat.of K) K
    ∃ (A : CommAlgCat.{u} (CommRingCat.of K)) (_ : IsDomain A) (f g : A ⟶ k)
      (y : (C ⊗[K] A)ˣ),
      Units.map ((AffineWeil.tensorFunctor K C).map f).hom.toMonoidHom y = u ∧
      Units.map ((AffineWeil.tensorFunctor K C).map g).hom.toMonoidHom y = 1 := by
  intro k
  let R := CommRingCat.of K
  let b : Module.Basis (Fin (Module.finrank K C)) R C := Module.finBasis K C
  have hd : determinant b ≠ 0 := by
    have h := coefficientMap_determinant_isUnit b (B := K) 1
    intro he
    rw [he, map_zero] at h
    exact not_isUnit_zero h
  let A := CommAlgCat.of R (candidateRing b)
  have hA : IsDomain A := Localization.Away.isDomain hd
  let y := Units.map (Algebra.TensorProduct.comm K A C).toAlgHom.toMonoidHom (algebraicUniversalUnit b)
  have lift (x : (C ⊗[K] K)ˣ) : ∃ f : A ⟶ k,
      Units.map ((AffineWeil.tensorFunctor K C).map f).hom.toMonoidHom y = x := by
    let x' := Units.map (Algebra.TensorProduct.comm K K C).symm.toAlgHom.toMonoidHom x
    let f := unitCoefficientMap b x'
    refine ⟨CommAlgCat.ofHom f, Units.ext ?_⟩
    have h : Algebra.TensorProduct.map f (AlgHom.id K C) (algebraicUniversalUnit b : A ⊗[K] C) =
        (Algebra.TensorProduct.comm K K C).symm (x : C ⊗[K] K) :=
      congrArg Units.val (algebraicPoint_unitCoefficientMap b x')
    exact (swap_map (C := C) f (algebraicUniversalUnit b)).trans
      ((congrArg (Algebra.TensorProduct.comm K K C) h).trans (AlgEquiv.apply_symm_apply _ _))
  obtain ⟨f, hf⟩ := lift u
  obtain ⟨g, hg⟩ := lift 1
  exact ⟨A, hA, f, g, y, hf, hg⟩

private def elementary {B : Type u} [CommRing B] (e : X →ₗ[ℤ] ℤ) (y : Bˣ) :
    Multiplicative X →* Bˣ where
  toFun x := y ^ e x.toAdd
  map_one' := by simp
  map_mul' x z := by rw [toAdd_mul, map_add, zpow_add]

private theorem elementary_map {B D : Type u} [CommRing B] [CommRing D]
    (f : Bˣ →* Dˣ) (e : X →ₗ[ℤ] ℤ) (y : Bˣ) :
    f.comp (elementary e y) = elementary e (f y) := by
  exact MonoidHom.ext fun x => map_zpow f y (e x.toAdd)

private theorem generated [Module.Finite ℤ X] [Module.Free ℤ X]
    {B : Type u} [CommRing B] {Λ : Type w} [Group Λ] (φ : (Multiplicative X →* Bˣ) →* Λ)
    (he : ∀ (e : X →ₗ[ℤ] ℤ) (y : Bˣ), φ (elementary e y) = 1) (z : Multiplicative X →* Bˣ) :
    φ z = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ X
  have hz : z = ∏ i, elementary (b.coord i) (z (ofAdd (b i))) := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.finsetProd_apply]
    have h := congrArg (fun v => z (ofAdd v)) (b.sum_repr x.toAdd)
    simp only [ofAdd_sum, map_prod, ofAdd_zsmul, map_zpow, ofAdd_toAdd] at h
    exact h.symm
  rw [hz]
  exact φ.ker.prod_mem fun i _ => he _ _

/-- In a family of unrestricted characters the orbit product varies through
equivariant characters. Each basis factor varies through an integral family
of units containing the identity. -/
theorem normComponents : NormComponentsStatement.{u,v,w} := by
  intro K C X _ _ _ _ _ _ _ W _ _ ρ τ k Λ _ φ hφ z
  let _ := Fintype.ofFinite W
  rw [← orbitProduct_fixed ρ τ k]
  apply generated (φ.comp (orbitProduct ρ τ k)) _ z.val
  intro e u
  obtain ⟨A, hA, f, g, y, hf, hg⟩ := unitFamily (K := K) (C := C) u
  have h := hφ A f g (orbitProduct ρ τ A (elementary e y))
  erw [orbitProduct_natural, orbitProduct_natural, elementary_map, elementary_map, hf, hg] at h
  have hone : elementary e (1 : (C ⊗[K] K)ˣ) = 1 := by
    apply MonoidHom.ext
    intro x
    exact one_zpow _
  erw [hone, map_one, map_one] at h
  exact h

end Langlands.GroupScheme.FixedWeil
