import Mathlib.CategoryTheory.Galois.Basic
import Langlands.GroupTheory.UniqueSylow

/-!
# Automorphisms of a fibre functor acting trivially on fibres

Let `F` be a fibre functor on a pre-Galois category `C`. An automorphism `σ` of `F` acts on every
fibre `F.obj X` (Mathlib's `MulAction (Aut F) (F.obj X)`). This module records when triviality of
the action on fibres propagates along the finite operations of `C`:

* if `prod.lift f₁ f₂ : X ⟶ E₁ ⨯ E₂` is a monomorphism (for instance `X = E₁ ⨯ E₂`, or `f₁ = f₂` a
  monomorphism), then `σ` acts trivially on `F.obj X` as soon as it does on `F.obj E₁` and
  `F.obj E₂`;
* the same holds if `coprod.desc f₁ f₂ : E₁ ⨿ E₂ ⟶ X` is an epimorphism (for instance
  `X = E₁ ⨿ E₂`, or `f₁ = f₂` an epimorphism);
* `σ` acts trivially on the fibre of a terminal object.

The same facts are also stated for `fiberKernel F X`, the kernel of the action of `Aut F` on
`F.obj X` (a normal subgroup): the kernel for `X` contains the intersection of the kernels for
`E₁` and `E₂` in the first two situations, and it is `⊤` for a terminal object.

The second part transfers the closure properties of `Langlands.GroupTheory.UniqueSylow` to the
images of a subgroup `S ≤ Aut F` in the permutation groups of fibres: if triviality of the action
of every `σ ∈ S` on `F.obj E₁` and `F.obj E₂` implies triviality on `F.obj X`, and the images of
`S` in the permutations of `F.obj E₁` and `F.obj E₂` have a unique Sylow `p`-subgroup (`p` prime or
zero), then so does the image of `S` in the permutations of `F.obj X`. This is the group theory
behind Katz's observation that the coverings whose geometric monodromy group has a unique
`p`-Sylow subgroup are stable under the operations of a Galois category (Katz 1986, (1.3.1)–(1.3.3),
pp. 74–76).
-/

open CategoryTheory Limits PreGaloisCategory

namespace Langlands.CategoryTheory.Galois

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{w})

/-- The automorphism `σ` of `F` acts trivially on the fibre `F.obj X`. -/
def FixesFiber (σ : Aut F) (X : C) : Prop :=
  ∀ x : F.obj X, σ • x = x

/-- An automorphism acts trivially on the fibre of `X` exactly when its image in the permutations
of `F.obj X` is the identity. -/
theorem fixesFiber_iff_toPermHom_eq_one (σ : Aut F) (X : C) :
    FixesFiber F σ X ↔ MulAction.toPermHom (Aut F) (F.obj X) σ = 1 := by
  simp only [FixesFiber, Equiv.Perm.ext_iff, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Equiv.Perm.coe_one, id_eq]

/-- The kernel of the action of `Aut F` on the fibre `F.obj X`: the automorphisms of `F` acting
trivially on `F.obj X`. -/
def fiberKernel (X : C) : Subgroup (Aut F) :=
  (MulAction.toPermHom (Aut F) (F.obj X)).ker

/-- An automorphism lies in the kernel of the action on the fibre of `X` exactly when it acts
trivially on that fibre. -/
theorem mem_fiberKernel_iff {σ : Aut F} {X : C} : σ ∈ fiberKernel F X ↔ FixesFiber F σ X := by
  rw [fiberKernel, MonoidHom.mem_ker, fixesFiber_iff_toPermHom_eq_one]

/-- The kernel of the action on a fibre is a normal subgroup. -/
instance fiberKernel_normal (X : C) : (fiberKernel F X).Normal :=
  MonoidHom.normal_ker _

variable [PreGaloisCategory C] [FiberFunctor F]

/-- The fibre of a binary product is identified with the product of the fibres by the two
projections. -/
theorem fiberBinaryProductEquiv_apply {X Y : C} (z : F.obj (X ⨯ Y)) :
    fiberBinaryProductEquiv F X Y z = (F.map prod.fst z, F.map prod.snd z) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (fiberBinaryProductEquiv F X Y).symm.surjective z
  simp

/-- An element of the fibre of a binary coproduct comes from the fibre of one of the two
summands. -/
theorem exists_eq_map_inl_or_inr {X Y : C} (z : F.obj (X ⨿ Y)) :
    (∃ a : F.obj X, F.map coprod.inl a = z) ∨ ∃ b : F.obj Y, F.map coprod.inr b = z := by
  have hc := isColimitOfHasBinaryCoproductOfPreservesColimit (F ⋙ FintypeCat.incl) X Y
  have h := ((Types.binaryCofan_isColimit_iff _).mp ⟨hc⟩).2.2
  have hz : z ∈ Set.range ((F ⋙ FintypeCat.incl).map (coprod.inl : X ⟶ X ⨿ Y)) ∪
      Set.range ((F ⋙ FintypeCat.incl).map (coprod.inr : Y ⟶ X ⨿ Y)) := by
    have hz' : z ∈ (⊤ : Set _) := Set.mem_univ z
    rw [← h.sup_eq_top] at hz'
    exact hz'
  rcases hz with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact Or.inl ⟨a, ha⟩
  · exact Or.inr ⟨b, hb⟩

/-- Triviality of the action on fibres propagates along a morphism `X ⟶ E₁ ⨯ E₂` that is a
monomorphism. -/
theorem fixesFiber_of_mono_prodLift {X E₁ E₂ : C} (f₁ : X ⟶ E₁) (f₂ : X ⟶ E₂)
    [Mono (prod.lift f₁ f₂)] {σ : Aut F} (h₁ : FixesFiber F σ E₁) (h₂ : FixesFiber F σ E₂) :
    FixesFiber F σ X := by
  intro x
  have hinj : Function.Injective (F.map (prod.lift f₁ f₂)) :=
    injective_of_mono (FintypeCat.incl.map (F.map (prod.lift f₁ f₂)))
  apply hinj
  rw [← mulAction_naturality]
  apply (fiberBinaryProductEquiv F E₁ E₂).injective
  rw [fiberBinaryProductEquiv_apply, fiberBinaryProductEquiv_apply, ← mulAction_naturality,
    ← mulAction_naturality, h₁, h₂]

/-- Triviality of the action on fibres propagates along a morphism `E₁ ⨿ E₂ ⟶ X` that is an
epimorphism. -/
theorem fixesFiber_of_epi_coprodDesc {X E₁ E₂ : C} (f₁ : E₁ ⟶ X) (f₂ : E₂ ⟶ X)
    [Epi (coprod.desc f₁ f₂)] {σ : Aut F} (h₁ : FixesFiber F σ E₁) (h₂ : FixesFiber F σ E₂) :
    FixesFiber F σ X := by
  intro x
  obtain ⟨z, rfl⟩ := surjective_on_fiber_of_epi F (coprod.desc f₁ f₂) x
  rw [mulAction_naturality]
  congr 1
  rcases exists_eq_map_inl_or_inr F z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mulAction_naturality, h₁]
  · rw [mulAction_naturality, h₂]

/-- Every automorphism of `F` acts trivially on the fibre of a terminal object. -/
theorem fixesFiber_of_isTerminal {T : C} (hT : IsTerminal T) (σ : Aut F) : FixesFiber F σ T := by
  have hFT : IsTerminal (F.obj T) := hT.isTerminalObj F
  intro x
  have := hFT.hom_ext (FintypeCat.homMk (X := FintypeCat.of PUnit.{w + 1}) fun _ => σ • x)
    (FintypeCat.homMk (X := FintypeCat.of PUnit.{w + 1}) fun _ => x)
  exact congrArg (fun g => g PUnit.unit) this

/-- In terms of kernels: if `prod.lift f₁ f₂ : X ⟶ E₁ ⨯ E₂` is a monomorphism, the kernel of the
action on the fibre of `X` contains the intersection of the kernels for `E₁` and `E₂`. -/
theorem fiberKernel_inf_le_of_mono_prodLift {X E₁ E₂ : C} (f₁ : X ⟶ E₁) (f₂ : X ⟶ E₂)
    [Mono (prod.lift f₁ f₂)] : fiberKernel F E₁ ⊓ fiberKernel F E₂ ≤ fiberKernel F X :=
  fun _ hσ => (mem_fiberKernel_iff F).mpr (fixesFiber_of_mono_prodLift F f₁ f₂
    ((mem_fiberKernel_iff F).mp hσ.1) ((mem_fiberKernel_iff F).mp hσ.2))

/-- In terms of kernels: if `coprod.desc f₁ f₂ : E₁ ⨿ E₂ ⟶ X` is an epimorphism, the kernel of
the action on the fibre of `X` contains the intersection of the kernels for `E₁` and `E₂`. -/
theorem fiberKernel_inf_le_of_epi_coprodDesc {X E₁ E₂ : C} (f₁ : E₁ ⟶ X) (f₂ : E₂ ⟶ X)
    [Epi (coprod.desc f₁ f₂)] : fiberKernel F E₁ ⊓ fiberKernel F E₂ ≤ fiberKernel F X :=
  fun _ hσ => (mem_fiberKernel_iff F).mpr (fixesFiber_of_epi_coprodDesc F f₁ f₂
    ((mem_fiberKernel_iff F).mp hσ.1) ((mem_fiberKernel_iff F).mp hσ.2))

/-- The action on the fibre of a terminal object has kernel `⊤`. -/
theorem fiberKernel_eq_top_of_isTerminal {T : C} (hT : IsTerminal T) : fiberKernel F T = ⊤ :=
  eq_top_iff.mpr fun σ _ => (mem_fiberKernel_iff F).mpr (fixesFiber_of_isTerminal F hT σ)

omit [PreGaloisCategory C] [FiberFunctor F] in
/-- **Unique Sylow subgroups of monodromy images.** Let `S` be a subgroup of `Aut F`, `p` prime
or zero, and `X`, `E₁`, `E₂` objects such that every `σ ∈ S` acting trivially on the fibres of
`E₁` and `E₂` acts trivially on the fibre of `X`. If the images of `S` in the permutations of
`F.obj E₁` and of `F.obj E₂` have a unique Sylow `p`-subgroup, so does its image in the
permutations of `F.obj X`. -/
theorem subsingleton_sylow_map_toPermHom {p : ℕ} (hp : p.Prime ∨ p = 0) (S : Subgroup (Aut F))
    {X E₁ E₂ : C} (h : ∀ σ ∈ S, FixesFiber F σ E₁ → FixesFiber F σ E₂ → FixesFiber F σ X)
    (h₁ : Subsingleton (Sylow p (S.map (MulAction.toPermHom (Aut F) (F.obj E₁)))))
    (h₂ : Subsingleton (Sylow p (S.map (MulAction.toPermHom (Aut F) (F.obj E₂))))) :
    Subsingleton (Sylow p (S.map (MulAction.toPermHom (Aut F) (F.obj X)))) := by
  have hrange (Y : C) : S.map (MulAction.toPermHom (Aut F) (F.obj Y)) =
      ((MulAction.toPermHom (Aut F) (F.obj Y)).comp S.subtype).range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [hrange] at h₁ h₂ ⊢
  refine Langlands.GroupTheory.subsingleton_sylow_range_of_ker_le hp
    ((MulAction.toPermHom (Aut F) (F.obj X)).comp S.subtype)
    ((MulAction.toPermHom (Aut F) (F.obj E₁)).comp S.subtype)
    ((MulAction.toPermHom (Aut F) (F.obj E₂)).comp S.subtype) ?_
  intro σ hσ
  have hσ₁ : σ ∈ ((MulAction.toPermHom (Aut F) (F.obj E₁)).comp S.subtype).ker := hσ.1
  have hσ₂ : σ ∈ ((MulAction.toPermHom (Aut F) (F.obj E₂)).comp S.subtype).ker := hσ.2
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
    ← fixesFiber_iff_toPermHom_eq_one] at hσ₁ hσ₂ ⊢
  exact h σ σ.2 hσ₁ hσ₂

end Langlands.CategoryTheory.Galois
