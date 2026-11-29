import Langlands.CategoryTheory.Galois.KernelGeneration
import Mathlib.CategoryTheory.Galois.Equivalence
import Mathlib.CategoryTheory.Galois.ContAction

/-!
# Comparing a functor of Galois categories through fundamental groups

Let `Φ : C ⥤ D` be a functor of Galois categories with fibre functors `F` on `C` and `F'` on `D`,
together with an isomorphism `τ : Φ ⋙ F' ≅ F` and a homomorphism `h : Aut F' →* Aut F` for which
`τ` is equivariant. Let `P` be a property of objects of `C` closed under the finite operations.
This module gives group-theoretic criteria for `Φ` to be fully faithful on the objects with `P`
and for every object of `D` to be isomorphic to the image of an object with `P`:

* (image condition) for every `E` with `P`, every `g : Aut F` agrees on `F.obj E` with `h σ`
  for some `σ : Aut F'`;
* (kernel condition) for every object `Y` of `D` there is `E` with `P` such that every `σ` with
  `h σ` acting trivially on `F.obj E` acts trivially on `F'.obj Y`.

The image condition gives full faithfulness (`map_bijective_of_forall_exists_mem_fiberKernel`),
and the two together give essential surjectivity (`exists_iso_of_forall_exists_mem_fiberKernel`).
The proofs use Mathlib's description of a Galois category as the category of finite continuous
`Aut F`-sets (`PreGaloisCategory.functorToContAction`).
-/

open CategoryTheory Limits PreGaloisCategory

open scoped FintypeCatDiscrete

namespace Langlands.CategoryTheory.Galois

universe u₁ u₂ u₃ u₄ w

attribute [local instance] FintypeCat.fintype

section Coproduct

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- The inclusions of the summands of a binary coproduct are injective on fibres. -/
theorem injective_map_inl_and_inr (X Y : C) :
    Function.Injective (F.map (coprod.inl : X ⟶ X ⨿ Y)) ∧
      Function.Injective (F.map (coprod.inr : Y ⟶ X ⨿ Y)) := by
  have hc := isColimitOfHasBinaryCoproductOfPreservesColimit (F ⋙ FintypeCat.incl) X Y
  have h := (Types.binaryCofan_isColimit_iff _).mp ⟨hc⟩
  exact ⟨h.1, h.2.1⟩

/-- An automorphism acting trivially on the fibre of `X ⨿ Y` acts trivially on the fibres of `X`
and of `Y`. -/
theorem fiberKernel_coprod_le (X Y : C) :
    fiberKernel F (X ⨿ Y) ≤ fiberKernel F X ⊓ fiberKernel F Y := by
  intro σ hσ
  have hσ' := (mem_fiberKernel_iff F).mp hσ
  refine ⟨(mem_fiberKernel_iff F).mpr fun x => ?_, (mem_fiberKernel_iff F).mpr fun y => ?_⟩
  · apply (injective_map_inl_and_inr F X Y).1
    rw [← mulAction_naturality, hσ']
  · apply (injective_map_inl_and_inr F X Y).2
    rw [← mulAction_naturality, hσ']

end Coproduct

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] {F : C ⥤ FintypeCat.{w}}
  [FiberFunctor F] {D : Type u₃} [Category.{u₄} D] [GaloisCategory D] {F' : D ⥤ FintypeCat.{w}}
  [FiberFunctor F'] (Φ : C ⥤ D) (τ : Φ ⋙ F' ≅ F) (h : Aut F' →* Aut F)

omit [GaloisCategory C] [FiberFunctor F] [GaloisCategory D] [FiberFunctor F'] in
/-- If `g⁻¹ * h σ` acts trivially on `F.obj E`, then `h σ` and `g` act in the same way on every
point of `F.obj E`. -/
theorem exists_smul_eq_of_mem_fiberKernel {E : C} {g : Aut F} {σ : Aut F'}
    (hg : g⁻¹ * h σ ∈ fiberKernel F E) (x : F.obj E) : h σ • x = g • x := by
  have := (mem_fiberKernel_iff F).mp hg x
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this

/-- **Full faithfulness from the image condition.** Suppose `τ` is equivariant along `h`, `P` is
inherited by binary coproducts, and for every `E` with `P` every `g : Aut F` agrees on `F.obj E`
with `h σ` for some `σ : Aut F'`. Then `Φ` is bijective on morphisms between objects with `P`. -/
theorem map_bijective_of_forall_exists_mem_fiberKernel
    (hτ : ∀ (σ : Aut F') (X : C) (y : F'.obj (Φ.obj X)),
      τ.hom.app X (σ • y) = h σ • τ.hom.app X y)
    (P : ObjectProperty C) (hcoprod : ∀ X Y : C, P X → P Y → P (X ⨿ Y))
    (ha : ∀ E : C, P E → ∀ g : Aut F, ∃ σ : Aut F', g⁻¹ * h σ ∈ fiberKernel F E)
    {E E' : C} (hE : P E) (hE' : P E') :
    Function.Bijective fun φ : E ⟶ E' => Φ.map φ := by
  have hnat {X Y : C} (φ : X ⟶ Y) (y : F'.obj (Φ.obj X)) :
      τ.hom.app Y (F'.map (Φ.map φ) y) = F.map φ (τ.hom.app X y) :=
    ConcreteCategory.congr_hom (τ.hom.naturality φ) y
  have hinv (X : C) (x : F.obj X) : τ.hom.app X (τ.inv.app X x) = x :=
    ConcreteCategory.congr_hom (τ.inv_hom_id_app X) x
  have hinv' (X : C) (y : F'.obj (Φ.obj X)) : τ.inv.app X (τ.hom.app X y) = y :=
    ConcreteCategory.congr_hom (τ.hom_inv_id_app X) y
  refine ⟨fun φ φ' hφ => ?_, fun ψ => ?_⟩
  · apply F.map_injective
    ext x
    obtain ⟨y, rfl⟩ : ∃ y, τ.hom.app E y = x := ⟨τ.inv.app E x, hinv E x⟩
    rw [← hnat, ← hnat]
    exact congrArg (fun χ => τ.hom.app E' (F'.map χ y)) hφ
  · let u : F.obj E → F.obj E' := fun x => τ.hom.app E' (F'.map ψ (τ.inv.app E x))
    have hu : ∀ (g : Aut F) (x : F.obj E), u (g • x) = g • u x := by
      intro g x
      obtain ⟨σ, hσ⟩ := ha _ (hcoprod E E' hE hE') g
      have hσE := exists_smul_eq_of_mem_fiberKernel h ((fiberKernel_coprod_le F E E' hσ).1)
      have hσE' := exists_smul_eq_of_mem_fiberKernel h ((fiberKernel_coprod_le F E E' hσ).2)
      rw [← hσE, ← hσE']
      obtain ⟨y, rfl⟩ : ∃ y, τ.hom.app E y = x := ⟨τ.inv.app E x, hinv E x⟩
      simp only [u]
      rw [← hτ, hinv', hinv', ← mulAction_naturality, hτ]
    obtain ⟨φ, hφ⟩ := exists_map_eq_of_smul_comm F u hu
    refine ⟨φ, F'.map_injective ?_⟩
    ext y
    apply (show Function.Injective (τ.hom.app E') from fun a b hab => by
      rw [← hinv' E' a, ← hinv' E' b, hab])
    change τ.hom.app E' (F'.map (Φ.map φ) y) = τ.hom.app E' (F'.map ψ y)
    rw [hnat, hφ]
    simp only [u, hinv']

/-- **Essential surjectivity from the image and kernel conditions.** Suppose `τ` is equivariant
along `h` and `P` holds for the terminal and the initial object and is inherited by binary
products, binary coproducts, subobjects and quotients. Suppose that for every `E` with `P`
every `g : Aut F` agrees on `F.obj E` with some `h σ`, and that for every object `Y` of `D` there
is `E` with `P` such that every `σ` with `h σ` acting trivially on `F.obj E` acts trivially on
`F'.obj Y`. Then every object of `D` is isomorphic to `Φ.obj E` for some `E` with `P`. -/
theorem exists_iso_of_forall_exists_mem_fiberKernel
    (hτ : ∀ (σ : Aut F') (X : C) (y : F'.obj (Φ.obj X)),
      τ.hom.app X (σ • y) = h σ • τ.hom.app X y)
    (P : ObjectProperty C) (hterm : P (⊤_ C)) (hprod : ∀ X Y : C, P X → P Y → P (X ⨯ Y))
    (hinit : P (⊥_ C)) (hcoprod : ∀ X Y : C, P X → P Y → P (X ⨿ Y))
    (hmono : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], P Y → P X)
    (hepi : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y)
    (ha : ∀ E : C, P E → ∀ g : Aut F, ∃ σ : Aut F', g⁻¹ * h σ ∈ fiberKernel F E)
    (hb : ∀ Y : D, ∃ E : C, P E ∧ ∀ σ : Aut F', h σ ∈ fiberKernel F E → σ ∈ fiberKernel F' Y)
    (Y : D) : ∃ E : C, P E ∧ Nonempty (Φ.obj E ≅ Y) := by
  obtain ⟨E₀, hE₀, hb₀⟩ := hb Y
  choose s hs using ha E₀ hE₀
  let q := MulAction.toPermHom (Aut F) (F.obj E₀)
  have hq (g : Aut F) : q (h (s g)) = q g := by
    have := hs g
    rw [fiberKernel, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  have hkey (σ σ' : Aut F') (hσ : q (h σ) = q (h σ')) (y : F'.obj Y) : σ • y = σ' • y := by
    have hmem : h (σ⁻¹ * σ') ∈ fiberKernel F E₀ := by
      rw [fiberKernel, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, hσ,
        inv_mul_cancel]
    have := (mem_fiberKernel_iff F').mp (hb₀ _ hmem) y
    rw [mul_smul, inv_smul_eq_iff] at this
    exact this.symm
  have hone (g : Aut F) (hg : q g = 1) (y : F'.obj Y) : s g • y = y := by
    rw [hkey (s g) 1 (by rw [hq, hg, map_one, map_one]), one_smul]
  let act : MulAction (Aut F) (F'.obj Y) :=
    { smul := fun g y => s g • y
      one_smul := fun y => hone 1 (map_one q) y
      mul_smul := fun g k y => by
        change s (g * k) • y = s g • s k • y
        rw [← mul_smul]
        exact hkey _ _ (by rw [hq, map_mul, map_mul, map_mul, hq, hq]) y }
  have hact (g : Aut F) (y : F'.obj Y) : g • y = s g • y := rfl
  let U : OpenSubgroup (Aut F) := OpenSubgroup.iInfOfFinite
    (fun v : F.obj E₀ => ⟨MulAction.stabilizer (Aut F) v, stabilizer_isOpen (Aut F) v⟩)
  have hX : (Action.FintypeCat.ofMulAction (Aut F) (F'.obj Y)).IsContinuous := by
    refine Action.trivialOnSet_le_isContinuous U _ fun g hg => ?_
    have hqg : q g = 1 := by
      ext v
      exact (OpenSubgroup.iInfOfFinite_le _ v hg : g ∈ MulAction.stabilizer (Aut F) v)
    ext y
    exact hone g hqg y
  let X : ContAction FintypeCat (Aut F) := ⟨_, hX⟩
  let E := (functorToContAction F).objPreimage X
  let i := (functorToContAction F).objObjPreimageIso X
  let j := (ObjectProperty.ι _ ⋙ forget₂ (Action FintypeCat (Aut F)) FintypeCat).mapIso i
  let a : F.obj E → F'.obj Y := fun x => j.hom x
  let b : F'.obj Y → F.obj E := fun y => j.inv y
  have hji (x : F.obj E) : b (a x) = x := ConcreteCategory.congr_hom j.hom_inv_id x
  have hij (y : F'.obj Y) : a (b y) = y := ConcreteCategory.congr_hom j.inv_hom_id y
  have hjeq (g : Aut F) (x : F.obj E) : a (g • x) = s g • a x :=
    ConcreteCategory.congr_hom (i.hom.hom.comm g) x
  have hE : P E := by
    refine mem_of_fiberKernel_le (F := F) P hterm hprod hinit hcoprod hmono hepi hE₀ fun g hg => ?_
    refine (mem_fiberKernel_iff F).mpr fun x => ?_
    have hqg : q g = 1 := hg
    rw [← hji (g • x), hjeq, hone g hqg, hji]
  have hinv (x : F.obj E) : τ.hom.app E (τ.inv.app E x) = x :=
    ConcreteCategory.congr_hom (τ.inv_hom_id_app E) x
  have hinv' (z : F'.obj (Φ.obj E)) : τ.inv.app E (τ.hom.app E z) = z :=
    ConcreteCategory.congr_hom (τ.hom_inv_id_app E) z
  let c : F'.obj (Φ.obj E) → F'.obj Y := fun z => a (τ.hom.app E z)
  let c' : F'.obj Y → F'.obj (Φ.obj E) := fun y => τ.inv.app E (b y)
  have hcc' (y : F'.obj Y) : c (c' y) = y := by
    change a (τ.hom.app E (τ.inv.app E (b y))) = y
    rw [hinv, hij]
  have hc'c (z : F'.obj (Φ.obj E)) : c' (c z) = z := by
    change τ.inv.app E (b (a (τ.hom.app E z))) = z
    rw [hji, hinv']
  have hc (σ : Aut F') (z : F'.obj (Φ.obj E)) : c (σ • z) = σ • c z := by
    change a (τ.hom.app E (σ • z)) = σ • a (τ.hom.app E z)
    rw [hτ, hjeq]
    exact hkey _ _ (hq (h σ)) _
  have hc' (σ : Aut F') (y : F'.obj Y) : c' (σ • y) = σ • c' y := by
    conv_lhs => rw [← hcc' y, ← hc, hc'c]
  obtain ⟨f, hf⟩ := exists_map_eq_of_smul_comm F' c hc
  obtain ⟨f', hf'⟩ := exists_map_eq_of_smul_comm F' c' hc'
  refine ⟨E, hE, ⟨⟨f, f', F'.map_injective ?_, F'.map_injective ?_⟩⟩⟩
  · ext z
    rw [F'.map_comp, ConcreteCategory.comp_apply, hf, hf', hc'c, F'.map_id]
    rfl
  · ext y
    rw [F'.map_comp, ConcreteCategory.comp_apply, hf', hf, hcc', F'.map_id]
    rfl

end Langlands.CategoryTheory.Galois
