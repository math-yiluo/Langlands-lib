import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Matrix.Mul

/-! # Matrices of morphisms between finite free sheaves of modules -/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

section Cokernel

variable {C : Type*} [Category C] [Preadditive C]

/-- **Splitting criterion for cokernels.** If `f ≫ π = 0`, `σ` is a section of `π` and
`π ≫ σ + τ ≫ f = 𝟙`, then `π` is a cokernel of `f`. -/
def isColimitCokernelCoforkOfSplitting {A B D : C} {f : A ⟶ B} {π : B ⟶ D}
    (hfπ : f ≫ π = 0) (σ : D ⟶ B) (τ : B ⟶ A) (hσπ : σ ≫ π = 𝟙 D)
    (h : π ≫ σ + τ ≫ f = 𝟙 B) : IsColimit (CokernelCofork.ofπ π hfπ) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun g _ => σ ≫ g)
    (fun g hg => by
      have h' : π ≫ σ = 𝟙 B - τ ≫ f := by rw [← h]; abel
      rw [← Category.assoc, h', Preadditive.sub_comp, Category.id_comp, Category.assoc, hg,
        comp_zero, sub_zero])
    (fun g _ m hm => by rw [← hm, ← Category.assoc, hσπ, Category.id_comp])

end Cokernel

section Free

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{u}}

section FreeMat

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism of free sheaves of modules `free K ⟶ free I` with matrix `Φ`: the `k`-th basis
vector of `free K` is sent to `∑ i, Φ i k • eᵢ`. -/
def freeMat {I K : Type u} [Fintype I] (Φ : Matrix I K (End (unit S))) :
    free (R := S) K ⟶ free I :=
  Cofan.IsColimit.desc (isColimitFreeCofan K) fun k => ∑ i, (Φ i k).asHom ≫ ιFree i

@[reassoc (attr := simp)]
theorem ιFree_freeMat {I K : Type u} [Fintype I] (Φ : Matrix I K (End (unit S))) (k : K) :
    ιFree k ≫ freeMat Φ = ∑ i, (Φ i k).asHom ≫ ιFree i :=
  Cofan.IsColimit.fac (isColimitFreeCofan K) _ k

theorem free_hom_ext {K : Type u} {M : SheafOfModules.{u} S} {f g : free (R := S) K ⟶ M}
    (h : ∀ k, ιFree k ≫ f = ιFree k ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitFreeCofan K) _ _ h

theorem freeMat_comp {I K L : Type u} [Fintype I] [Fintype L] (Φ : Matrix I K (End (unit S)))
    (Ψ : Matrix L I (End (unit S))) : freeMat Φ ≫ freeMat Ψ = freeMat (Ψ * Φ) := by
  refine free_hom_ext fun k => ?_
  simp only [ιFree_freeMat_assoc, ιFree_freeMat, Preadditive.sum_comp, Category.assoc,
    Preadditive.comp_sum, Matrix.mul_apply, End.sum_asHom, End.mul_asHom]
  exact Finset.sum_comm

theorem freeMat_one {I : Type u} [Fintype I] [DecidableEq I] :
    freeMat (1 : Matrix I I (End (unit S))) = 𝟙 _ := by
  refine free_hom_ext fun k => ?_
  rw [ιFree_freeMat, Category.comp_id, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Matrix.one_apply_ne hik]
  · simp

theorem freeMat_add {I K : Type u} [Fintype I] (Φ Ψ : Matrix I K (End (unit S))) :
    freeMat (Φ + Ψ) = freeMat Φ + freeMat Ψ := by
  refine free_hom_ext fun k => ?_
  simp [Finset.sum_add_distrib]

theorem freeMat_neg {I K : Type u} [Fintype I] (Φ : Matrix I K (End (unit S))) :
    freeMat (-Φ) = -freeMat Φ := by
  refine free_hom_ext fun k => ?_
  simp

theorem freeMat_sub {I K : Type u} [Fintype I] (Φ Ψ : Matrix I K (End (unit S))) :
    freeMat (Φ - Ψ) = freeMat Φ - freeMat Ψ := by
  rw [sub_eq_add_neg, freeMat_add, freeMat_neg, sub_eq_add_neg]

theorem freeMat_zero {I K : Type u} [Fintype I] :
    freeMat (0 : Matrix I K (End (unit S))) = 0 := by
  refine free_hom_ext fun k => ?_
  simp

/-- The projection of the finite free sheaf of modules `free I` onto its `i`-th factor. -/
def πFree {I : Type u} [Finite I] (i : I) : free (R := S) I ⟶ unit S :=
  letI : HasBiproduct (fun _ : I => unit S) := HasBiproduct.of_hasCoproduct _
  (biproduct.isoCoproduct (fun _ : I => unit S)).inv ≫ biproduct.π _ i

@[reassoc (attr := simp)]
theorem ιFree_πFree {I : Type u} [Finite I] [DecidableEq I] (i i' : I) :
    ιFree (R := S) i ≫ πFree i' = if i = i' then 𝟙 _ else 0 := by
  have : HasBiproduct (fun _ : I => unit S) := HasBiproduct.of_hasCoproduct _
  by_cases h : i = i'
  · subst h
    simp only [πFree, ιFree, biproduct.isoCoproduct_inv, ↓reduceIte]
    erw [Sigma.ι_comp_desc_assoc, biproduct.ι_π_self]
  · simp only [πFree, ιFree, biproduct.isoCoproduct_inv, h, ↓reduceIte]
    erw [Sigma.ι_comp_desc_assoc, biproduct.ι_π_ne _ h]

theorem sum_πFree_ιFree {I : Type u} [Fintype I] :
    ∑ i, πFree (S := S) i ≫ ιFree i = 𝟙 (free I) := by
  classical
  refine free_hom_ext fun k => ?_
  rw [Category.comp_id, Preadditive.comp_sum]
  simp_rw [ιFree_πFree_assoc]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The matrix of a morphism between finite free sheaves of modules. -/
def freeMatOf {I K : Type u} [Finite I] (f : free (R := S) K ⟶ free I) :
    Matrix I K (End (unit S)) :=
  fun i k => .of (ιFree k ≫ f ≫ πFree i)

@[simp]
theorem freeMat_freeMatOf {I K : Type u} [Fintype I] (f : free (R := S) K ⟶ free I) :
    freeMat (freeMatOf f) = f := by
  refine free_hom_ext fun k => ?_
  simp [freeMatOf, ← Preadditive.comp_sum, sum_πFree_ιFree]

@[simp]
theorem freeMatOf_freeMat {I K : Type u} [Fintype I] (Φ : Matrix I K (End (unit S))) :
    freeMatOf (freeMat Φ) = Φ := by
  classical
  ext i k : 2
  simp only [freeMatOf, ιFree_freeMat_assoc, Preadditive.sum_comp, Category.assoc, ιFree_πFree]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

end FreeMat

section Transport

variable {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}
  {S' : Sheaf J' RingCat.{u}}
  (F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S') [F.Additive] (η : unit S' ≅ F.obj (unit S))

/-- The ring homomorphism between endomorphism rings of the unit modules induced by an additive
functor `F` and an isomorphism `η : unit S' ≅ F.obj (unit S)`. -/
def transportEnd : End (unit S) →+* End (unit S') where
  toFun e := .of (η.hom ≫ F.map e.asHom ≫ η.inv)
  map_one' := by ext1; simp
  map_mul' e f := by ext1; simp
  map_zero' := by ext1; simp
  map_add' e f := by ext1; simp

@[simp]
theorem transportEnd_asHom (e : End (unit S)) :
    (transportEnd F η e).asHom = η.hom ≫ F.map e.asHom ≫ η.inv := rfl

/-- An additive functor preserving the relevant coproducts sends the morphism with matrix `Φ`
to the morphism with matrix `Φ.map (transportEnd F η)`, up to the isomorphisms `mapFreeIso`. -/
theorem mapFreeIso_freeMat [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J' AddCommGrpCat.{u}]
    [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I K : Type u} [Fintype I] [PreservesColimitsOfShape (Discrete I) F]
    [PreservesColimitsOfShape (Discrete K) F] (Φ : Matrix I K (End (unit S))) :
    (mapFreeIso F K η).hom ≫ F.map (freeMat Φ) ≫ (mapFreeIso F I η).inv =
      freeMat (Φ.map (transportEnd F η)) := by
  refine free_hom_ext fun k => ?_
  rw [ιFree_mapFreeIso_hom_assoc, ← F.map_comp_assoc, ιFree_freeMat, ιFree_freeMat,
    F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end Transport

section Scalar

variable {T : Cᵒᵖ} (hT : IsInitial T)

/-- Multiplication by an element `a` of the ring of sections over an initial object `T` of `Cᵒᵖ`
(that is, a terminal object of `C`), as an endomorphism of the unit sheaf of modules: on sections
over `Y` it is `x ↦ x * a|_Y`. -/
def scalarEnd (a : S.obj.obj T) : End (unit S) :=
  .of ((unit S).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk (M := (unit S).val) (fun Y => S.obj.map (hT.to Y) a)
      (fun Y Z f => by
        change S.obj.map f (S.obj.map (hT.to Y) a) = S.obj.map (hT.to Z) a
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hT.hom_ext (hT.to Y ≫ f)])))

theorem scalarEnd_app (a : S.obj.obj T) (Y : Cᵒᵖ) (x : S.obj.obj Y) :
    (scalarEnd hT a).asHom.val.app Y x = x * S.obj.map (hT.to Y) a :=
  rfl

theorem scalarEnd_mul (a b : S.obj.obj T) :
    scalarEnd hT (a * b) = scalarEnd hT b * scalarEnd hT a := by
  ext1
  refine (unit S).unitHomEquiv.injective ?_
  ext Y
  rw [End.mul_asHom, unitHomEquiv_comp_apply]
  change (scalarEnd hT (a * b)).asHom.val.app Y (1 : S.obj.obj Y) =
    (scalarEnd hT b).asHom.val.app Y ((scalarEnd hT a).asHom.val.app Y (1 : S.obj.obj Y))
  simp only [scalarEnd_app, map_mul, one_mul]
  rfl

theorem scalarEnd_one : scalarEnd hT (1 : S.obj.obj T) = 1 := by
  ext1
  refine (unit S).unitHomEquiv.injective ?_
  ext Y
  change (scalarEnd hT 1).asHom.val.app Y (1 : S.obj.obj Y) = (1 : S.obj.obj Y)
  simp only [scalarEnd_app, map_one, one_mul]
  rfl

theorem scalarEnd_add (a b : S.obj.obj T) :
    scalarEnd hT (a + b) = scalarEnd hT a + scalarEnd hT b := by
  ext1
  refine (unit S).unitHomEquiv.injective ?_
  ext Y
  change (scalarEnd hT (a + b)).asHom.val.app Y (1 : S.obj.obj Y) =
    (scalarEnd hT a).asHom.val.app Y (1 : S.obj.obj Y) +
      (scalarEnd hT b).asHom.val.app Y (1 : S.obj.obj Y)
  simp only [scalarEnd_app, map_add, one_mul]
  rfl

theorem scalarEnd_zero : scalarEnd hT (0 : S.obj.obj T) = 0 := by
  have h := scalarEnd_add hT (0 : S.obj.obj T) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Every endomorphism of the unit module is multiplication by its value at `1` over `T`. -/
theorem scalarEnd_app_one (e : End (unit S)) :
    scalarEnd hT (e.asHom.val.app T (1 : S.obj.obj T)) = e := by
  ext1
  refine (unit S).unitHomEquiv.injective ?_
  ext Y
  change (scalarEnd hT (e.asHom.val.app T (1 : S.obj.obj T))).asHom.val.app Y (1 : S.obj.obj Y) =
    e.asHom.val.app Y (1 : S.obj.obj Y)
  refine (scalarEnd_app hT _ Y 1).trans ?_
  refine (one_mul (M := (S.obj.obj Y : Type _)) _).trans ?_
  have h := PresheafOfModules.naturality_apply e.asHom.val (hT.to Y) (1 : S.obj.obj T)
  exact h.symm.trans (congrArg (ConcreteCategory.hom (e.asHom.val.app Y))
    (map_one (S.obj.map (hT.to Y)).hom))

/-- A matrix of endomorphisms of the unit is the matrix of multiplications by its values at `1`
over the terminal object. -/
theorem map_scalarEnd_map_app_one {I K : Type*} (E : Matrix I K (End (unit S))) :
    (E.map fun e => e.asHom.val.app T (1 : S.obj.obj T)).map (scalarEnd hT) = E :=
  Matrix.ext fun i k => scalarEnd_app_one hT (E i k)

/-- Multiplication by the image of an element of a commutative ring `A` under a ring
homomorphism `ψ : A →+* S(T)`, as a ring homomorphism into the endomorphisms of the unit
module. -/
def scalarRingHom {A : Type*} [CommRing A] (ψ : A →+* S.obj.obj T) : A →+* End (unit S) where
  toFun a := scalarEnd hT (ψ a)
  map_one' := by rw [map_one, scalarEnd_one]
  map_mul' a b := by rw [mul_comm a b, map_mul, scalarEnd_mul]
  map_zero' := by rw [map_zero, scalarEnd_zero]
  map_add' a b := by rw [map_add, scalarEnd_add]

theorem scalarRingHom_apply {A : Type*} [CommRing A] (ψ : A →+* S.obj.obj T) (a : A) :
    scalarRingHom hT ψ a = scalarEnd hT (ψ a) := rfl

theorem scalarRingHom_surjective {A : Type*} [CommRing A] {ψ : A →+* S.obj.obj T}
    (hψ : Function.Surjective ψ) : Function.Surjective (scalarRingHom hT ψ) := fun e => by
  obtain ⟨a, ha⟩ := hψ (e.asHom.val.app T (1 : S.obj.obj T))
  exact ⟨a, by rw [scalarRingHom_apply, ha, scalarEnd_app_one]⟩

/-- Precomposing a morphism `g : unit S ⟶ M` with multiplication by `a` multiplies the
corresponding section of `M` by the restrictions of `a`. -/
theorem scalarEnd_comp_app_one {M : SheafOfModules.{u} S} (a : S.obj.obj T)
    (g : unit S ⟶ M) (Y : Cᵒᵖ) :
    ((scalarEnd hT a).asHom ≫ g).val.app Y (1 : S.obj.obj Y) =
      S.obj.map (hT.to Y) a • g.val.app Y (1 : S.obj.obj Y) := by
  change (g.val.app Y).hom ((1 : S.obj.obj Y) * S.obj.map (hT.to Y) a) =
    S.obj.map (hT.to Y) a • (g.val.app Y).hom (1 : S.obj.obj Y)
  refine Eq.trans ?_ ((g.val.app Y).hom.map_smul (S.obj.map (hT.to Y) a) (1 : S.obj.obj Y))
  exact congrArg (g.val.app Y).hom
    ((one_mul (M := (S.obj.obj Y : Type _)) _).trans (mul_one _).symm)

/-- Morphisms from the unit module to `N` are determined by the image of `1` over a terminal
object `T` of the site, and every section of `N` over `T` arises. -/
def unitHomAddEquiv (N : SheafOfModules.{u} S) : (unit S ⟶ N) ≃+ N.val.obj T where
  toFun s := s.val.app T (1 : S.obj.obj T)
  invFun x := N.unitHomEquiv.symm (PresheafOfModules.sectionsMk (M := N.val)
    (fun Y => N.val.map (hT.to Y) x) (fun Y Z f => by
      rw [← PresheafOfModules.map_comp_apply, hT.hom_ext (hT.to Y ≫ f)]))
  left_inv s := by
    apply N.unitHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext Y
    change N.val.map (hT.to Y) (s.val.app T (1 : S.obj.obj T)) = s.val.app Y (1 : S.obj.obj Y)
    have h := PresheafOfModules.naturality_apply s.val (hT.to Y) (1 : S.obj.obj T)
    exact h.symm.trans (congrArg (ConcreteCategory.hom (s.val.app Y))
      (map_one (S.obj.map (hT.to Y)).hom))
  right_inv x := by
    change (N.unitHomEquiv (N.unitHomEquiv.symm (PresheafOfModules.sectionsMk (M := N.val)
      (fun Y => N.val.map (hT.to Y) x) _))).val T = x
    rw [Equiv.apply_symm_apply]
    change N.val.map (hT.to T) x = x
    rw [PresheafOfModules.congr_map_apply _ (hT.hom_ext (hT.to T) (𝟙 T)),
      PresheafOfModules.map_id]
    rfl
  map_add' _ _ := rfl

theorem unitHomAddEquiv_apply (N : SheafOfModules.{u} S) (s : unit S ⟶ N) :
    unitHomAddEquiv hT N s = s.val.app T (1 : S.obj.obj T) := rfl

/-- Multiplication by `a` acts on morphisms out of the unit through multiplication by `a` on
their values over the terminal object. -/
theorem unitHomAddEquiv_scalarEnd_comp (N : SheafOfModules.{u} S) (a : S.obj.obj T)
    (s : unit S ⟶ N) :
    unitHomAddEquiv hT N ((scalarEnd hT a).asHom ≫ s) = a • unitHomAddEquiv hT N s := by
  refine (scalarEnd_comp_app_one hT a s T).trans ?_
  have h1 : S.obj.map (hT.to T) = 𝟙 _ := by rw [hT.hom_ext (hT.to T) (𝟙 T), S.obj.map_id]
  rw [h1]
  rfl

end Scalar

end Free

end Langlands.Cohomology.ArtinComparison
