import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-! # Restricted products of group extensions

For a family of group extensions `1 → A i → E i → G i → 1` and subgroups `L i ≤ E i`, the
restricted product of the `E i` relative to the `L i` is an extension of the restricted product
of the `G i` relative to the images of the `L i` by the restricted product of the `A i` relative
to the preimages of the `L i`. When almost all `L i` meet the kernel trivially, the kernel
consists of the families of finite support, and a family of homomorphisms `A i → C` to a
commutative group has a product on it. No topology is used: Mathlib defines restricted products
of groups in `Mathlib.Topology.Algebra.RestrictedProduct.Basic` without any topology. -/

namespace Langlands.GroupTheory

open Filter Set
open scoped RestrictedProduct

variable {ι : Type*} {A E G : ι → Type*} [∀ i, Group (A i)] [∀ i, Group (E i)]
  [∀ i, Group (G i)] (S : ∀ i, GroupExtension (A i) (E i) (G i)) (L : ∀ i, Subgroup (E i))

/-- The kernel of the restricted product of extensions: the restricted product of the kernels
relative to the preimages of the subgroups `L i`. -/
abbrev RestrictedKernel : Type _ := Πʳ i, [A i, (L i).comap (S i).inl]

/-- The base of the restricted product of extensions: the restricted product of the bases
relative to the images of the subgroups `L i`. -/
abbrev RestrictedBase : Type _ := Πʳ i, [G i, (L i).map (S i).rightHom]

/-- The componentwise inclusion of the restricted kernel. -/
def restrictedInl : RestrictedKernel S L →* Πʳ i, [E i, L i] :=
  RestrictedProduct.mapAlongMonoidHom A E id tendsto_id (fun i => (S i).inl)
    (Eventually.of_forall fun _ _ ha => ha)

/-- The componentwise projection to the restricted base. -/
def restrictedRightHom : Πʳ i, [E i, L i] →* RestrictedBase S L :=
  RestrictedProduct.mapAlongMonoidHom E G id tendsto_id (fun i => (S i).rightHom)
    (Eventually.of_forall fun i _ he => Subgroup.mem_map_of_mem (S i).rightHom he)

@[simp] theorem restrictedInl_apply (a : RestrictedKernel S L) (i : ι) :
    restrictedInl S L a i = (S i).inl (a i) :=
  rfl

@[simp] theorem restrictedRightHom_apply (e : Πʳ i, [E i, L i]) (i : ι) :
    restrictedRightHom S L e i = (S i).rightHom (e i) :=
  rfl

/-- **The restricted product of a family of group extensions.** -/
def restrictedProductExtension :
    GroupExtension (RestrictedKernel S L) (Πʳ i, [E i, L i]) (RestrictedBase S L) where
  inl := restrictedInl S L
  rightHom := restrictedRightHom S L
  inl_injective a b hab := RestrictedProduct.ext _ _ fun i =>
    (S i).inl_injective (congrArg (fun x : Πʳ i, [E i, L i] => x i) hab)
  range_inl_eq_ker_rightHom := by
    ext e
    rw [MonoidHom.mem_ker]
    constructor
    · rintro ⟨a, rfl⟩
      exact RestrictedProduct.ext _ _ fun i => (S i).rightHom_inl (a i)
    · intro he
      have h1 : ∀ i, e i ∈ (S i).inl.range := fun i => by
        rw [(S i).range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        exact congrArg (fun x : RestrictedBase S L => x i) he
      choose a ha using h1
      refine ⟨RestrictedProduct.mk a ?_, RestrictedProduct.ext _ _ fun i => ha i⟩
      filter_upwards [e.eventually] with i hi
      change (S i).inl (a i) ∈ L i
      rw [ha i]
      exact hi
  rightHom_surjective g := by
    have h1 : ∀ i, ∃ e : E i, (S i).rightHom e = g i ∧
        (g i ∈ (L i).map (S i).rightHom → e ∈ L i) := fun i => by
      by_cases hg : g i ∈ (L i).map (S i).rightHom
      · obtain ⟨e, he, heg⟩ := hg
        exact ⟨e, heg, fun _ => he⟩
      · obtain ⟨e, he⟩ := (S i).rightHom_surjective (g i)
        exact ⟨e, he, fun h => absurd h hg⟩
    choose e he hel using h1
    refine ⟨RestrictedProduct.mk e ?_, RestrictedProduct.ext _ _ fun i => he i⟩
    filter_upwards [g.eventually] with i hi using hel i hi

/-- The restricted product of central extensions is central. -/
theorem restrictedProductExtension_central
    (hS : ∀ i, (S i).inl.range ≤ Subgroup.center (E i)) :
    (restrictedProductExtension S L).inl.range ≤ Subgroup.center (Πʳ i, [E i, L i]) := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro e
  exact RestrictedProduct.ext _ _ fun i => Subgroup.mem_center_iff.mp (hS i ⟨a i, rfl⟩) (e i)

section Diagonal

variable {E₀ : Type*} [Group E₀] (φ : ∀ i, E₀ →* E i)

/-- The subgroup of the elements whose images lie in `L i` for almost all `i`. -/
def eventuallyMemSubgroup : Subgroup E₀ where
  carrier := {e | ∀ᶠ i in cofinite, φ i e ∈ L i}
  one_mem' := show ∀ᶠ i in cofinite, φ i 1 ∈ L i from
    Eventually.of_forall fun i => by rw [map_one]; exact one_mem _
  mul_mem' {x y} hx hy := show ∀ᶠ i in cofinite, φ i (x * y) ∈ L i by
    have hx' : ∀ᶠ i in cofinite, φ i x ∈ L i := hx
    have hy' : ∀ᶠ i in cofinite, φ i y ∈ L i := hy
    filter_upwards [hx', hy'] with i h1 h2
    rw [map_mul]
    exact mul_mem h1 h2
  inv_mem' {x} hx := show ∀ᶠ i in cofinite, φ i x⁻¹ ∈ L i by
    have hx' : ∀ᶠ i in cofinite, φ i x ∈ L i := hx
    filter_upwards [hx'] with i h1
    rw [map_inv]
    exact inv_mem h1

variable {L φ} in
theorem mem_eventuallyMemSubgroup {e : E₀} :
    e ∈ eventuallyMemSubgroup L φ ↔ ∀ᶠ i in cofinite, φ i e ∈ L i :=
  Iff.rfl

variable {L φ} in
/-- Almost-everywhere membership of the images is tested on generators. -/
theorem eventually_mem_of_closure_eq_top {s : Set E₀} (hs : Subgroup.closure s = ⊤)
    (h : ∀ e ∈ s, ∀ᶠ i in cofinite, φ i e ∈ L i) (e : E₀) :
    ∀ᶠ i in cofinite, φ i e ∈ L i := by
  have hle : Subgroup.closure s ≤ eventuallyMemSubgroup L φ := (Subgroup.closure_le _).mpr h
  rw [hs] at hle
  exact hle (Subgroup.mem_top e)

/-- The diagonal homomorphism into a restricted product. -/
def restrictedDiagonal (hφ : ∀ e, ∀ᶠ i in cofinite, φ i e ∈ L i) : E₀ →* Πʳ i, [E i, L i] where
  toFun e := RestrictedProduct.mk (fun i => φ i e) (hφ e)
  map_one' := RestrictedProduct.ext _ _ fun i => map_one (φ i)
  map_mul' x y := RestrictedProduct.ext _ _ fun i => map_mul (φ i) x y

@[simp] theorem restrictedDiagonal_apply (hφ : ∀ e, ∀ᶠ i in cofinite, φ i e ∈ L i) (e : E₀)
    (i : ι) : restrictedDiagonal L φ hφ e i = φ i e :=
  rfl

variable {L φ} in
/-- If homomorphisms `ψ i : G₀ → G i` are covered by the `φ i` through a surjection
`p : E₀ → G₀`, the image of every element of `G₀` in `G i` lies in the image of `L i` for almost
all `i`. -/
theorem eventually_mem_map_rightHom {G₀ : Type*} [Group G₀] (p : E₀ →* G₀)
    (hp : Function.Surjective p) (hφ : ∀ e, ∀ᶠ i in cofinite, φ i e ∈ L i)
    (ψ : ∀ i, G₀ →* G i) (hψ : ∀ i e, (S i).rightHom (φ i e) = ψ i (p e)) (g : G₀) :
    ∀ᶠ i in cofinite, ψ i g ∈ (L i).map (S i).rightHom := by
  obtain ⟨e, rfl⟩ := hp g
  filter_upwards [hφ e] with i hi
  rw [← hψ i e]
  exact Subgroup.mem_map_of_mem _ hi

end Diagonal

section Product

variable {C : Type*} [CommGroup C] (m : ∀ i, A i →* C)

/-- If almost all `L i` meet the kernel trivially, every element of the restricted kernel has
finite support. -/
theorem RestrictedKernel.eventually_eq_one
    (hL : ∀ᶠ i in cofinite, (L i).comap (S i).inl = ⊥) (a : RestrictedKernel S L) :
    ∀ᶠ i in cofinite, a i = 1 := by
  filter_upwards [hL, a.eventually] with i hi hai
  have h1 : a i ∈ (L i).comap (S i).inl := hai
  rwa [hi, Subgroup.mem_bot] at h1

theorem RestrictedKernel.hasFiniteMulSupport
    (hL : ∀ᶠ i in cofinite, (L i).comap (S i).inl = ⊥) (a : RestrictedKernel S L) :
    (Function.mulSupport fun i => m i (a i)).Finite := by
  have h1 : ∀ᶠ i in cofinite, m i (a i) = 1 := by
    filter_upwards [RestrictedKernel.eventually_eq_one S L hL a] with i hi
    rw [hi, map_one]
  exact eventually_cofinite.mp h1

/-- **The product map on the restricted kernel**: the product over all `i` of the images
`m i (a i)`, defined when almost all `L i` meet the kernel trivially. -/
noncomputable def restrictedKernelProd (hL : ∀ᶠ i in cofinite, (L i).comap (S i).inl = ⊥) :
    RestrictedKernel S L →* C where
  toFun a := ∏ᶠ i, m i (a i)
  map_one' := finprod_eq_one_of_forall_eq_one fun i => map_one (m i)
  map_mul' a b := by
    have h1 : (fun i => m i ((a * b) i)) = fun i => m i (a i) * m i (b i) :=
      funext fun i => map_mul (m i) (a i) (b i)
    rw [h1]
    exact finprod_mul_distrib (RestrictedKernel.hasFiniteMulSupport S L m hL a)
      (RestrictedKernel.hasFiniteMulSupport S L m hL b)

theorem restrictedKernelProd_apply (hL : ∀ᶠ i in cofinite, (L i).comap (S i).inl = ⊥)
    (a : RestrictedKernel S L) : restrictedKernelProd S L m hL a = ∏ᶠ i, m i (a i) :=
  rfl

/-- The product map on a family supported at one index. -/
theorem restrictedKernelProd_mulSingle [DecidableEq ι]
    (hL : ∀ᶠ i in cofinite, (L i).comap (S i).inl = ⊥) (i : ι) (a : A i) :
    restrictedKernelProd S L m hL
      (RestrictedProduct.mulSingle (fun i => (L i).comap (S i).inl) i a) = m i a := by
  rw [restrictedKernelProd_apply, finprod_eq_single _ i fun j hj => by
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj, map_one]]
  rw [RestrictedProduct.mulSingle_eq_same]

end Product

end Langlands.GroupTheory
