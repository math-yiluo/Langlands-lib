import Langlands.Stabilization.Global.HeckeKernels

/-! # Localization kernels for products of dual centres: proof

A decomposition `∑ i, u_i ∘ p_i = 1` of the character module through modules with cyclic
action gives, by precomposition on complex points, morphisms of Galois modules whose
composites add up to the identity of the dual centre. On cohomology the identity then
factors additively through the localization kernels of the factors, which vanish by the
cyclic case of `KerOneStatement`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Global

open CategoryTheory Coefficient Endoscopy.Data Endoscopy.Parameter Galois GaloisCohomology
  ProfiniteCohomology

universe u

namespace HeckeCentre

/-! ### Additivity and naturality of coefficient maps -/

section Cohomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]

set_option backward.isDefEq.respectTransparency false in
-- The coefficient map `g : A ⟶ A'` is used at type `Rep.res (.id G) A ⟶ A'`, which is a
-- definitional but not a reducible equality.
/-- Restriction along a continuous homomorphism commutes with coefficient maps. -/
private theorem coeffMap_comp_map {A A' : Rep.{u} k G} [IsSmoothRep A] [IsSmoothRep A']
    (g : A ⟶ A') (φ : H →ₜ* G) (n : ℕ) :
    coeffMap g n ≫ map φ (𝟙 (Rep.res (φ : H →* G) A')) n =
      map φ (𝟙 (Rep.res (φ : H →* G) A)) n ≫
        coeffMap ((Rep.resFunctor (φ : H →* G)).map g) n := by
  rw [coeffMap_eq, coeffMap_eq, ← map_comp, ← map_comp]
  rfl

/-- If the morphisms `α i ≫ β i` add up to the identity of `A`, a class of `A` whose images
under all the `α i` vanish is zero. -/
private theorem eq_zero_of_sum_eq_id {A : Rep.{u} k G} [IsSmoothRep A] {ι : Type*}
    (s : Finset ι) (B : ι → Rep.{u} k G) [∀ i, IsSmoothRep (B i)] (α : ∀ i, A ⟶ B i)
    (β : ∀ i, B i ⟶ A) (h : ∑ i ∈ s, α i ≫ β i = 𝟙 A) {n : ℕ} (x : cohomology A n)
    (hx : ∀ i ∈ s, (coeffMap (α i) n).hom x = 0) : x = 0 := by
  have h1 : x = (coeffMap (∑ i ∈ s, α i ≫ β i) n).hom x := by
    rw [h, coeffMap_id]
    rfl
  rw [h1, ProfiniteCohomology.cohomologyMap_finsetSum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [coeffMap_comp, ModuleCat.comp_apply, hx i hi, map_zero]

end Cohomology

/-- Local maps preserve the vanishing of a class under a coefficient map. -/
private theorem localCohomologyMap_coeffMap_eq_zero {k K E Kv Ωv : Type u} [CommRing k]
    [Field K] [Field E] [Field Kv] [Field Ωv] [Algebra K E] [Algebra K Kv] [Algebra Kv Ωv]
    [Algebra K Ωv] [IsScalarTower K Kv Ωv] [IsGalois K E] (ι : E →ₐ[K] Ωv)
    {A B : Rep.{u} k Gal(E/K)} [IsSmoothRep A] [IsSmoothRep B] (f : A ⟶ B) {n : ℕ}
    {x : cohomology A n} (hx : (localCohomologyMap Kv ι A n).hom x = 0) :
    (localCohomologyMap Kv ι B n).hom ((coeffMap f n).hom x) = 0 := by
  unfold localCohomologyMap at hx ⊢
  rw [← ModuleCat.comp_apply, coeffMap_comp_map, ModuleCat.comp_apply, hx, map_zero]

/-! ### Precomposition on complex points -/

section Precomposition

variable {F : Type} [Field F]

/-- Precomposition with an equivariant map `u : N → M` of character modules, as a morphism
from the complex points of the dual centre for `M` to those for `N`. -/
private def precomp {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Gal(AlgebraicClosure F/F) M}
    {σ : Representation ℤ Gal(AlgebraicClosure F/F) N} (u : N →ₗ[ℤ] M)
    (hu : ∀ g n, u (σ g n) = ρ g (u n)) : centreRep ρ ⟶ centreRep σ :=
  Rep.ofHom ⟨LinearMap.lcomp ℤ (Additive ℂˣ) u, fun g => by
    ext z n
    simp [hu]⟩

variable {M : Type} [AddCommGroup M] (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)

/-- A cyclic image gives one factor, the identity. -/
theorem cyclicPieces_of_isCyclic [Module.Finite ℤ M]
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (h : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ ρ.ker)) : CyclicPieces ρ :=
  ⟨1, fun _ =>
    { N := M
      σ := ρ
      smooth := hρ
      cyclic := h
      project := LinearMap.id
      includeMap := LinearMap.id
      project_action := fun _ _ => rfl
      include_action := fun _ _ => rfl }, fun m => by simp⟩

/-- Under the cyclic case of `KerOneStatement`, a decomposition into factors with cyclic
action forces a trivial localization kernel. -/
theorem subsingleton_kerOne (hK : KerOneStatement) [NumberField F]
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))) (hP : CyclicPieces ρ) :
    Subsingleton (kerOne ρ hρ) := by
  obtain ⟨n, P, hP⟩ := hP
  have := centreRep_smooth ρ hρ
  have hs : ∀ i, IsSmoothRep (centreRep (P i).σ) := fun i => centreRep_smooth (P i).σ (P i).smooth
  let α : ∀ i, centreRep ρ ⟶ centreRep (P i).σ := fun i =>
    precomp (P i).includeMap (P i).include_action
  let β : ∀ i, centreRep (P i).σ ⟶ centreRep ρ := fun i =>
    precomp (P i).project (P i).project_action
  have hsum : ∑ i, α i ≫ β i = 𝟙 (centreRep ρ) := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro m
    rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
    change (∑ i, @id (M →ₗ[ℤ] Additive ℂˣ) ((α i ≫ β i).hom.toLinearMap z)) m =
      (@id (M →ₗ[ℤ] Additive ℂˣ) z) m
    rw [LinearMap.sum_apply]
    change ∑ i, (@id (M →ₗ[ℤ] Additive ℂˣ) z) ((P i).includeMap ((P i).project m)) =
      (@id (M →ₗ[ℤ] Additive ℂˣ) z) m
    rw [← map_sum, hP m]
  have hpiece : ∀ i, ∀ x ∈ kerOne ρ hρ, (coeffMap (α i) 1).hom x = 0 := by
    intro i x hx
    have hx' : x ∈ absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1 := hx
    have hmem : (coeffMap (α i) 1).hom x ∈ kerOne (P i).σ (P i).smooth := by
      change _ ∈ absoluteSha (PlaceEmbeddings.standard F) (centreRep (P i).σ) 1
      rw [mem_absoluteSha] at hx' ⊢
      exact ⟨fun v => localCohomologyMap_coeffMap_eq_zero _ (α i) (hx'.1 v),
        fun w hw => localCohomologyMap_coeffMap_eq_zero _ (α i) (hx'.2 w hw)⟩
    have := (hK (P i).σ (P i).smooth).2 (P i).cyclic
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨_, hmem⟩ : kerOne (P i).σ (P i).smooth) 0)
  have h0 : ∀ y : kerOne ρ hρ, y = 0 := fun y =>
    Subtype.ext (eq_zero_of_sum_eq_id Finset.univ (fun i => centreRep (P i).σ) α β hsum y.1
      fun i _ => hpiece i y.1 y.2)
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩

end Precomposition

end HeckeCentre

open HeckeCentre

/-- `HeckeKernelsStatement`: localization kernels for products of dual centres with
factorwise cyclic action vanish, and Arthur's coefficient (3.2.4) becomes (3.2.6). -/
theorem heckeKernels : HeckeKernelsStatement.{u} := by
  intro hK
  have hloc : ∀ {F M : Type} [Field F] [NumberField F] [AddCommGroup M] [Module.Finite ℤ M]
      (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
      (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))),
      (IsCyclic (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) → CyclicPieces ρ) ∧
      (CyclicPieces ρ → Subsingleton (kerOne ρ hρ)) :=
    fun ρ hρ => ⟨cyclicPieces_of_isCyclic ρ hρ, subsingleton_kerOne ρ hK hρ⟩
  refine ⟨hloc, ?_⟩
  intro W _ _ F _ _ L a D A hG hH
  have hGo : A.G.kernelOrder = 1 := by
    have := (hloc A.G.ρ A.G.smooth).2 hG
    exact Nat.card_unique
  have hHo : A.H.kernelOrder = 1 := by
    have := (hloc A.H.ρ A.H.smooth).2 hH
    exact Nat.card_unique
  have hk : k A = 1 := by
    rw [k, hGo, hHo, Nat.cast_one, div_one]
  refine ⟨hGo, hHo, hk, ?_⟩
  rw [arthurCoefficient, hk, mul_one]

end Langlands.Stabilization.Global
