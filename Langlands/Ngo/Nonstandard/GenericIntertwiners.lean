import Langlands.Ngo.Nonstandard.IntermediateCaps
import Langlands.Ngo.Counting.PerverseLisse

/-! # Intertwiners on the lisse open of a support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

universe u w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open LisseMonodromy Scheme.FiniteEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

private theorem homology_end_bijective {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K : DerivedCategory C} (m : ℤ) {A : C}
    (e : K ≅ (DerivedCategory.singleFunctor C m).obj A) :
    Function.Bijective ((DerivedCategory.homologyFunctor C m).mapEnd K) := by
  let S := DerivedCategory.singleFunctor C m
  let H := DerivedCategory.homologyFunctor C m
  have hS := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful S).map_bijective A A
  have hSH := ((CategoryTheory.Functor.FullyFaithful.id C).ofIso
    (DerivedCategory.singleFunctorCompHomologyFunctorIso C m).symm).map_bijective A A
  have hH : Function.Bijective (H.map : (S.obj A ⟶ S.obj A) → _) :=
    (Function.Bijective.of_comp_iff _ hS).mp hSH
  have h : Function.Bijective (H.mapEnd (S.obj A)) :=
    (End.homEquiv (X := H.obj (S.obj A))).symm.bijective.comp
      (hH.comp (End.homEquiv (X := S.obj A)).bijective)
  apply (Function.Bijective.of_comp_iff' (H.mapIso e).conj.bijective _).mp
  have eq : (H.mapIso e).conj ∘ H.mapEnd K = H.mapEnd (S.obj A) ∘ e.conj :=
    funext fun f => End.ext (H.map_conj e f).symm
  rw [eq]
  exact h.comp e.conj.bijective

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}} {k : Type u} [Field k]
    (K : Heart ℓ U) (d : ℕ) (hl : LisseCohomology ℓ K.obj)

/-- Apply ordinary cohomology and pass to the corresponding adic local system. -/
def genericEnd (f : End K) : End (lisseOfPerverse d K hl) :=
  End.homEquiv.symm ⟨(adicSheafEquivCondensedMod ℓ U).inverse.map
    ((ordinary ℓ U (-(d : ℤ))).map f.asHom.hom)⟩

/-- A lisse perverse object is recovered, including its endomorphisms,
from ordinary cohomology in the negative of the dimension. -/
theorem genericEnd_bijective [IrreducibleSpace U] (a : U ⟶ Spec (.of k))
    (hd : topologicalKrullDim U = (d : ℕ∞)) : Function.Bijective (genericEnd K d hl) := by
  obtain ⟨e⟩ := iso_shiftedAdic d K a hd hl
  let F := (heart ℓ U).ι ⋙ (boundedConstructible (coeff ℓ U)).ι
  let H := DerivedCategory.homologyFunctor (Modules ℓ U) (-(d : ℤ))
  let G := (adicSheafEquivCondensedMod ℓ U).inverse
  let A := lisseOfPerverse d K hl
  have h₁ : Function.Bijective (H.mapEnd (F.obj K)) :=
    homology_end_bijective (-(d : ℤ)) ((boundedConstructible (coeff ℓ U)).ι.mapIso e)
  have h₂ : Function.Bijective (H.map : (F.obj K ⟶ F.obj K) → _) :=
    (End.homEquiv (X := H.obj (F.obj K))).bijective.comp
      (h₁.comp (End.homEquiv (X := F.obj K)).symm.bijective)
  let T := (adicLisseSheaf ℓ U).ι
  have h₃ := (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful T).map_bijective A A
  apply (Function.Bijective.of_comp_iff' (h₃.comp (End.homEquiv (X := A)).bijective) _).mp
  exact ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _).comp
    (h₂.comp (((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F).map_bijective K K).comp
      (End.homEquiv (X := K)).bijective))

variable {Γ : Type w} [Group Γ] {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    {Ω : Type u} [Field Ω] {t : Spec (.of (AlgebraicClosure Ω)) ⟶ U}
    {M : LisseMonodromy ℓ U Ω}

/-- A group acting on the geometric stalk realizes the monodromy operators
when every loop acts there as some element of the group. -/
def CoversMonodromy (M : LisseMonodromy ℓ U Ω) (t : Spec (.of (AlgebraicClosure Ω)) ⟶ U)
    (A : LisseSheaf ℓ U) (ψ : Representation (PadicAlgCl ℓ) Γ V)
    (s : StalkSpace t A ≃ₗ[PadicAlgCl ℓ] V) : Prop :=
  ∀ g : Aut (fiber t), ∃ γ : Γ, ∀ z, s (M.rep t A g z) = ψ γ (s z)

/-- Every intertwiner for the covering action has a unique lisse lift. -/
theorem CoversMonodromy.unique_lift {A : LisseSheaf ℓ U} {ψ : Representation (PadicAlgCl ℓ) Γ V}
    {s : StalkSpace t A ≃ₗ[PadicAlgCl ℓ] V} (cover : CoversMonodromy M t A ψ s)
    (hm : M.IsEquivalenceAt t) (f : Representation.IntertwiningMap ψ ψ) :
    ∃! p : End A, ∀ z, s (((WeilCoefficients.toModuleCat ℓ).map
      ((lisseStalk ℓ t).map p.asHom)).hom z) = f (s z) := by
  let φ := s.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ s.toLinearMap
  have hφ (g : Aut (fiber t)) (z : StalkSpace t A) :
      φ (M.rep t A g z) = M.rep t A g (φ z) := by
    obtain ⟨γ, hγ⟩ := cover g
    apply s.injective
    rw [hγ]
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, hγ]
    exact DFunLike.congr_fun (f.isIntertwining' γ) (s z)
  obtain ⟨p, hp⟩ := hm.full φ hφ
  refine ⟨End.homEquiv.symm p, ?_, ?_⟩
  · intro z
    change s (((WeilCoefficients.toModuleCat ℓ).map ((lisseStalk ℓ t).map p)).hom z) = _
    rw [hp]
    exact s.apply_symm_apply _
  · intro q hq
    apply End.ext
    apply hm.faithful
    apply (WeilCoefficients.toModuleCat ℓ).map_injective
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => s.injective ?_
    change _ = s (((WeilCoefficients.toModuleCat ℓ).map ((lisseStalk ℓ t).map p)).hom z)
    rw [hq, hp]
    exact (s.apply_symm_apply _).symm

/-- The identification of the adic and condensed fibres commutes with all
endomorphisms of the perverse object. -/
def IsGenericStalkComparison (b : U) (m : ℤ)
    (p : StalkSpace t (lisseOfPerverse d K hl) ≃ₗ[PadicAlgCl ℓ] (heartStalk ℓ b m).obj K) : Prop :=
  ∀ (f : End K) z, p (((WeilCoefficients.toModuleCat ℓ).map
    ((lisseStalk ℓ t).map (genericEnd K d hl f).asHom)).hom z) =
      ((heartStalk ℓ b m).map f.asHom).hom (p z)

/-- Realize an intertwiner on the perverse restriction to the open. -/
theorem CoversMonodromy.unique_perverse [IrreducibleSpace U] (a : U ⟶ Spec (.of k))
    (hd : topologicalKrullDim U = (d : ℕ∞)) {b : U} {m : ℤ}
    {p : StalkSpace t (lisseOfPerverse d K hl) ≃ₗ[PadicAlgCl ℓ] (heartStalk ℓ b m).obj K}
    {e : (heartStalk ℓ b m).obj K ≃ₗ[PadicAlgCl ℓ] V} {ψ : Representation (PadicAlgCl ℓ) Γ V}
    (cmp : IsGenericStalkComparison K d hl b m p)
    (cover : CoversMonodromy M t (lisseOfPerverse d K hl) ψ (p.trans e))
    (hm : M.IsEquivalenceAt t) (f : Representation.IntertwiningMap ψ ψ) :
    ∃! q : End K, ∀ z, e (((heartStalk ℓ b m).map q.asHom).hom z) = f (e z) := by
  obtain ⟨q, hq, uq⟩ := cover.unique_lift hm f
  have bij := genericEnd_bijective K d hl a hd
  obtain ⟨r, rfl⟩ := bij.2 q
  refine ⟨r, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := p.surjective y
    rw [← cmp r z]
    exact hq z
  · intro r' hr'
    apply bij.1
    apply uq
    intro z
    rw [LinearEquiv.trans_apply, cmp r' z]
    exact hr' _

section Intermediate

open Support CondensedQbarGeometricEvaluation

variable {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y]
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]
    [TopologicalSpace.NoetherianSpace U]
    {W : Type (u+1)} [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
    {B : ℤ → Heart ℓ X} {x y : X} {n : ℤ}
    [∀ m, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x m)]
    [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y n)]

/-- A regular lisse chart supplies the unique lifting condition on the
open from comparison of the fibres and coverage of its monodromy. -/
theorem HasIntermediateCaps.of_regular (a : U ⟶ Spec (.of k))
    (hd : topologicalKrullDim U = (d : ℕ∞)) {j : U ⟶ Y} [IsOpenImmersion j]
    {h : PreservesHeart ℓ j} {I : Heart ℓ U ⥤ Heart ℓ Y} {R : Heart ℓ Y}
    (ext : IsIntermediateExtension (restrictHeart ℓ j h) I) (noB : NoBoundary (restrictHeart ℓ j h) R)
    (lisse : LisseCohomology ℓ ((restrictHeart ℓ j h).obj R).obj)
    {b : U} {c : Y} {r : ℤ}
    (e : (heartStalk ℓ b (n + r)).obj ((restrictHeart ℓ j h).obj R) ≃ₗ[PadicAlgCl ℓ]
      supportRow ℓ B y n)
    (s : ∀ m, (heartStalk ℓ c (m + r)).obj R ≃ₗ[PadicAlgCl ℓ] supportRow ℓ B x m)
    {ψ : Representation (PadicAlgCl ℓ) Γ (supportRow ℓ B y n)} {i : V →ₗ[PadicAlgCl ℓ] W}
    {p : StalkSpace (geometricPoint U b) (lisseOfPerverse d _ lisse) ≃ₗ[PadicAlgCl ℓ]
      (heartStalk ℓ b (n + r)).obj ((restrictHeart ℓ j h).obj R)}
    (cmp : IsGenericStalkComparison _ d lisse b (n + r) p)
    (cover : CoversMonodromy (regularMonodromy ℓ U (U.residueField b)) (geometricPoint U b)
      (lisseOfPerverse d _ lisse) ψ (p.trans e))
    (caps : ∀ v : V, ∃ q : End R,
      (∀ z, e (((heartStalk ℓ b (n + r)).map ((restrictHeart ℓ j h).map q.asHom)).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) (i v) • e z) ∧
      ∀ m z, s m (((heartStalk ℓ c (m + r)).map q.asHom).hom z) =
        ExteriorAlgebra.ι (PadicAlgCl ℓ) v • s m z) : HasIntermediateCaps ℓ B x y n ψ i := by
  refine ⟨Y, U, inferInstance, inferInstance, j, inferInstance, h, I, R, c, b, r, e, s,
    ext, noB, ?_, caps⟩
  exact CoversMonodromy.unique_perverse _ d lisse a hd cmp cover
    (regularMonodromy_equivalence (geometricPoint U b))

end Intermediate

end Langlands.Ngo.Nonstandard
