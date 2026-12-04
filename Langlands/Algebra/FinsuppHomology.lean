import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Homology of finitely supported families of cochain complexes of modules -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option autoImplicit false

universe u

namespace Langlands.Algebra.FinsuppHomology

variable (R : Type u) [CommRing R] (B : Type u)

/-- Finitely supported `B`-indexed families, as an endofunctor of modules. -/
def functor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (B →₀ M)
  map f := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)
  map_id M := by
    ext x b
    rfl
  map_comp f g := by
    ext x b
    rfl

instance functor_additive : (functor R B).Additive where
  map_add {_ _ f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Finsupp.ext
    intro b
    rfl

variable {R B}

theorem functor_map_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.Exact) :
    (S.map (functor R B)).Exact := by
  classical
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hS ⊢
  intro x hx
  let x' : B →₀ S.X₂ := x
  have hx' : ∀ b, S.g (x' b) = 0 := fun b =>
    congrArg (fun y : B →₀ S.X₃ => y b) hx
  let s : S.X₂ → S.X₁ := fun m => if h : m ∈ LinearMap.range S.f.hom ∧ m ≠ 0 then
    h.1.choose else 0
  have hs : ∀ m, S.g m = 0 → S.f (s m) = m := by
    intro m hm
    by_cases h0 : m = 0
    · simp [s, h0]
    · have h : m ∈ LinearMap.range S.f.hom ∧ m ≠ 0 := ⟨hS hm, h0⟩
      simp only [s, dite_eq_left_of_eq_true (eq_true h)]
      exact h.1.choose_spec
  refine ⟨(Finsupp.mapRange s (by simp [s]) x' : B →₀ S.X₁), ?_⟩
  change Finsupp.mapRange.linearMap S.f.hom (Finsupp.mapRange s (by simp [s]) x') = x'
  apply Finsupp.ext
  intro b
  exact hs (x' b) (hx' b)

instance functor_preservesHomology : (functor R B).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ functor_map_exact

variable (R B)

/-- The inclusion of the family supported at `b`. -/
def single (b : B) : 𝟭 (ModuleCat.{u} R) ⟶ functor R B where
  app M := ModuleCat.ofHom (Finsupp.lsingle b)
  naturality _ _ f := by
    ext x
    change Finsupp.single b (f x) = Finsupp.mapRange f.hom (map_zero _) (Finsupp.single b x)
    rw [Finsupp.mapRange_single]

variable {R B}

/-- The inclusion of a cochain complex as the family supported at `b`. -/
def singleChain (C : CochainComplex (ModuleCat.{u} R) ℕ) (b : B) :
    C ⟶ ((functor R B).mapHomologicalComplex _).obj C where
  f i := (single R B b).app (C.X i)
  comm' i j _ := ((single R B b).naturality (C.d i j)).symm

/-- Homology commutes with finitely supported families: the inclusions of the summands
induce a bijection from finitely supported families of cohomology classes. -/
theorem lsum_homologyMap_bijective (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    Function.Bijective (Finsupp.lsum ℕ (fun b : B =>
      (HomologicalComplex.homologyMap (singleChain C b) n).hom)) := by
  let S := C.sc n
  let e := S.mapHomologyIso (functor R B)
  let i := S.mapHomologyIso (𝟭 (ModuleCat.{u} R))
  have h (b : B) : HomologicalComplex.homologyMap (singleChain C b) n =
      i.hom ≫ (single R B b).app S.homology ≫ e.inv :=
    ShortComplex.homologyMap_mapNatTrans S (single R B b)
  let m : (B →₀ ↑(S.map (𝟭 (ModuleCat.{u} R))).homology) →ₗ[R]
      ↑((functor R B).obj S.homology) := Finsupp.mapRange.linearMap i.hom.hom
  have hl : Finsupp.lsum ℕ (fun b : B =>
      (HomologicalComplex.homologyMap (singleChain C b) n).hom) = e.inv.hom ∘ₗ m := by
    apply Finsupp.lhom_ext
    intro b x
    rw [Finsupp.lsum_single, h b]
    change e.inv.hom (Finsupp.single b (i.hom.hom x)) =
      e.inv.hom (Finsupp.mapRange i.hom.hom (map_zero _) (Finsupp.single b x))
    exact congrArg (fun y => e.inv.hom y) Finsupp.mapRange_single.symm
  have hm : Function.Bijective m := (Finsupp.mapRange.linearEquiv i.toLinearEquiv).bijective
  have he : Function.Bijective e.inv.hom := ConcreteCategory.bijective_of_isIso e.inv
  rw [hl]
  exact he.comp hm

end Langlands.Algebra.FinsuppHomology
