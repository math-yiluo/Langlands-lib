import Langlands.BaseChange.Unitary.IntegralBlockProduct
import Langlands.GroupScheme.Rational.Characters

/-! # Point tests for the product of integral block groups -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.GroupScheme

variable {X : Scheme.{u}} {I : Type u} [Finite I] {G H T : I → GroupScheme X}

section Kernel
variable {L M N : GroupScheme X}

/-- Factorization through the composite with a kernel inclusion. -/
theorem mem_range_kernel_comp (p : M ⟶ L) (δ : M ⟶ N) {V : Over X} (x : V ⟶ L.X) :
    x ∈ (SubgroupFunctor.range (kernelι δ ≫ p)).carrier V ↔
      ∃ y : V ⟶ M.X, y ≫ p.hom.hom = x ∧ y ≫ δ.hom.hom = 1 := by
  simp only [SubgroupFunctor.mem_range, Grp.comp_hom_hom]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z ≫ (kernelι δ).hom.hom, Category.assoc _ _ _, (mem_range_kernelι_iff δ _).mp ⟨z,rfl⟩⟩
  · rintro ⟨y,rfl,hy⟩
    obtain ⟨z,rfl⟩ := (mem_range_kernelι_iff δ y).mpr hy
    exact ⟨z,(Category.assoc _ _ _).symm⟩
end Kernel

variable (p : pi H ⟶ pi G) (f : ∀ i, H i ⟶ G i)
  (hp : ∀ i, p ≫ Limits.Pi.π G i = Limits.Pi.π H i ≫ f i)

include hp in
theorem piPoints_component {V : Over X} (x : V ⟶ (pi H).X) (i : I) :
    piPointsEquiv G V (x ≫ p.hom.hom) i = piPointsEquiv H V x i ≫ (f i).hom.hom := by
  rw [piPointsEquiv_apply, piPointsEquiv_apply, Category.assoc, ← Grp.comp_hom_hom, hp,
    Grp.comp_hom_hom, Category.assoc]

include hp in
theorem piPoints_mem_range {V : Over X} (x : V ⟶ (pi G).X) :
    x ∈ (SubgroupFunctor.range p).carrier V ↔
      ∀ i, piPointsEquiv G V x i ∈ (SubgroupFunctor.range (f i)).carrier V := by
  simp only [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨piPointsEquiv H V y i, (piPoints_component p f hp y i).symm⟩
  · intro h
    choose y hy using h
    obtain ⟨z,rfl⟩ := (piPointsEquiv H V).surjective y
    exact ⟨z,(piPointsEquiv G V).injective (funext fun i => (piPoints_component p f hp z i).trans (hy i))⟩

include hp in
theorem piPoints_mem_range_kernel (δ : pi H ⟶ pi T) (d : ∀ i, H i ⟶ T i)
    (hδ : ∀ i, δ ≫ Limits.Pi.π T i = Limits.Pi.π H i ≫ d i) {V : Over X} (x : V ⟶ (pi G).X) :
    x ∈ (SubgroupFunctor.range (kernelι δ ≫ p)).carrier V ↔
      ∀ i, piPointsEquiv G V x i ∈ (SubgroupFunctor.range (kernelι (d i) ≫ f i)).carrier V := by
  simp only [mem_range_kernel_comp]
  constructor
  · rintro ⟨y,rfl,hy⟩ i
    refine ⟨piPointsEquiv H V y i, (piPoints_component p f hp y i).symm, ?_⟩
    rw [← piPoints_component δ d hδ y i, hy, map_one]
    rfl
  · intro h
    choose y hy hz using h
    obtain ⟨z,rfl⟩ := (piPointsEquiv H V).surjective y
    refine ⟨z,(piPointsEquiv G V).injective (funext fun i => (piPoints_component p f hp z i).trans (hy i)),
      (piPointsEquiv T V).injective ?_⟩
    rw [map_one]
    exact funext fun i => (piPoints_component δ d hδ z i).trans (hz i)

/-- Extension of a point to a section over the base. -/
def ExtendsToSection {V : Over X} {G : GroupScheme X} (x : V ⟶ G.X) : Prop :=
  ∃ y : Over.mk (𝟙 X) ⟶ G.X, V.hom ≫ y.left = x.left

theorem piPoints_extends {V : Over X} (x : V ⟶ (pi G).X) :
    ExtendsToSection (G := pi G) x ↔ ∀ i, ExtendsToSection (G := G i) (piPointsEquiv G V x i) := by
  let a : V ⟶ Over.mk (𝟙 X) := Over.homMk V.hom (Category.comp_id _)
  have he {L : GroupScheme X} (z : V ⟶ L.X) : ExtendsToSection (G := L) z ↔
      ∃ y : Over.mk (𝟙 X) ⟶ L.X, a ≫ y = z := by
    exact exists_congr fun _ => ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg Over.Hom.left h⟩
  simp only [he]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨piPointsEquiv G _ y i, (congrFun (piPointsEquiv_naturality G a y) i).symm⟩
  · intro h
    choose y hy using h
    obtain ⟨z,rfl⟩ := (piPointsEquiv G _).surjective y
    exact ⟨z,(piPointsEquiv G V).injective ((piPointsEquiv_naturality G a z).trans (funext hy))⟩

end Langlands.GroupScheme

namespace Langlands.BaseChange.Unitary.IntegralBlockProduct

open GroupScheme

variable {A : Type u} [CommRing A] {n : ℕ} {I : Type u} [Finite I] (D : I → IntegralBlockOrbit A n)
  {V : Over (Spec (CommRingCat.of A))}

/-- Read product points in the restricted groups of each multiplier factor. -/
def points (V : Over (Spec (CommRingCat.of A))) :
    (V ⟶ (ambient D).X) ≃* (∀ i, V ⟶ (D i).ambient.X) :=
  piPointsEquiv (fun i => (D i).ambient) V

variable (x : V ⟶ (ambient D).X)

theorem extends_iff : ExtendsToSection (G := ambient D) x ↔
    ∀ i, ExtendsToSection (G := (D i).ambient) (points D V x i) :=
  piPoints_extends (G := fun i => (D i).ambient) x

theorem triangular_iff : x ∈ (SubgroupFunctor.range (embed D)).carrier V ↔
    ∀ i, points D V x i ∈ (SubgroupFunctor.range (D i).embed).carrier V :=
  piPoints_mem_range (G := fun i => (D i).ambient) (H := fun i => (D i).triangular)
    (embed D) (fun i => (D i).embed) (embed_π D) x

private theorem comp_square {S : Scheme.{u}} {G H T G' H' T' : GroupScheme S}
    {t : T ⟶ H} {p : H ⟶ G} {t' : T' ⟶ H'} {p' : H' ⟶ G'}
    {π : G ⟶ G'} {ρ : H ⟶ H'} {τ : T ⟶ T'}
    (ht : t ≫ ρ = τ ≫ t') (hp : p ≫ π = ρ ≫ p') : (t ≫ p) ≫ π = τ ≫ t' ≫ p' := by
  rw [Category.assoc, hp, ← Category.assoc, ht, Category.assoc]

theorem diagonal_iff : x ∈ (SubgroupFunctor.range (incl D ≫ embed D)).carrier V ↔
    ∀ i, points D V x i ∈ (SubgroupFunctor.range ((D i).incl ≫ (D i).embed)).carrier V :=
  piPoints_mem_range (G := fun i => (D i).ambient) (H := fun i => ((D i).diag n).toGrp)
    (incl D ≫ embed D) (fun i => (D i).incl ≫ (D i).embed)
    (fun i => comp_square (incl_π D i) (embed_π D i)) x

theorem unitriangular_iff : x ∈ (SubgroupFunctor.range (kernelι (proj D) ≫ embed D)).carrier V ↔
    ∀ i, points D V x i ∈ (SubgroupFunctor.range (kernelι (D i).proj ≫ (D i).embed)).carrier V :=
  piPoints_mem_range_kernel (G := fun i => (D i).ambient) (H := fun i => (D i).triangular)
    (T := fun i => ((D i).diag n).toGrp) (embed D) (fun i => (D i).embed) (embed_π D)
    (proj D) (fun i => (D i).proj) (proj_π D) x

end Langlands.BaseChange.Unitary.IntegralBlockProduct
