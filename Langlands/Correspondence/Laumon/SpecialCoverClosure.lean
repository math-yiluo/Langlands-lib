import Langlands.Correspondence.Laumon.GmKummerModel
import Langlands.Correspondence.Laumon.SpecialCovers
import Langlands.CategoryTheory.Galois.FiberActionKernel

/-!
# Closure of special covers under the operations of the Galois category

Katz (1986), (1.3.3), p. 75, states that the special coverings of `𝔾_m` (tame at zero, with a
geometric monodromy group having a unique `p`-Sylow subgroup) form a full Galois subcategory of
the finite étale coverings tame at zero, the class of finite groups with a unique `p`-Sylow
subgroup being stable under subgroups, quotients and finite products ((1.3.1), p. 74). This module
proves the corresponding stability properties for `specialCover k e`, for a fixed end `e`: tame at
`e.opposite`, with a unique Sylow `p`-subgroup of the geometric monodromy group at
`gmEndPoint k e`. They are stated inside the category of all finite étale covers of `𝔾_m`:

* a cover `X` is special as soon as there are special covers `E₁` and `E₂` such that, at every
  geometric point, every automorphism of the fibre functor acting trivially on the fibres of `E₁`
  and `E₂` acts trivially on the fibre of `X` (`specialCover_of_fixesFiber`);
* hence special covers are stable under subobjects, quotients, binary products and coproducts,
  fibre products and isomorphisms, and the terminal and initial covers are special.

Tameness passes to `X` because it is triviality of the action of the wild inertia on the fibres
at `gmEndPoint k e.opposite`; the monodromy condition passes by
`Langlands.CategoryTheory.Galois.subsingleton_sylow_map_toPermHom`, the characteristic of `k`
being prime or zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Langlands.CategoryTheory.Galois

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

/-- **Special covers from fibrewise triviality.** If `E₁` and `E₂` are special relative to `e` and,
at every geometric point `t` of `𝔾_m`, every automorphism of the fibre functor at `t` acting
trivially on the fibres of `E₁` and `E₂` acts trivially on the fibre of `X`, then `X` is special
relative to `e`. -/
theorem specialCover_of_fixesFiber (e : FourierEnd) {X E₁ E₂ : (gmOpen k : Scheme.{u}).FiniteEtale}
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ gmOpen k)
      (σ : Aut (Scheme.FiniteEtale.fiber t)),
      FixesFiber (Scheme.FiniteEtale.fiber t) σ E₁ → FixesFiber (Scheme.FiniteEtale.fiber t) σ E₂ →
        FixesFiber (Scheme.FiniteEtale.fiber t) σ X)
    (h₁ : specialCover k e E₁) (h₂ : specialCover k e E₂) : specialCover k e X := by
  refine ⟨fun σ hσ => h _ _ (h₁.1 σ hσ) (h₂.1 σ hσ), ?_⟩
  have hp : (ringChar k).Prime ∨ ringChar k = 0 := CharP.char_is_prime_or_zero k (ringChar k)
  exact subsingleton_sylow_map_toPermHom _ hp _ (fun σ _ => h _ σ) h₁.2 h₂.2

/-- A cover on whose geometric fibres every automorphism of every fibre functor acts trivially is
special: it is tame, and its geometric monodromy group is trivial. -/
theorem specialCover_of_forall_fixesFiber (e : FourierEnd) {X : (gmOpen k : Scheme.{u}).FiniteEtale}
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ gmOpen k)
      (σ : Aut (Scheme.FiniteEtale.fiber t)), FixesFiber (Scheme.FiniteEtale.fiber t) σ X) :
    specialCover k e X := by
  refine ⟨fun σ _ => h _ _, ?_⟩
  have hS : Subsingleton (gmGeometricMonodromyGroup k (gmEndPoint k e) X) := by
    constructor
    rintro ⟨_, σ, -, rfl⟩ ⟨_, τ, -, rfl⟩
    apply Subtype.ext
    change MulAction.toPermHom _ _ σ = MulAction.toPermHom _ _ τ
    rw [(fixesFiber_iff_toPermHom_eq_one _ σ X).mp (h _ σ),
      (fixesFiber_iff_toPermHom_eq_one _ τ X).mp (h _ τ)]
  exact ⟨fun P Q => Sylow.ext (Subsingleton.elim _ _)⟩

/-- A cover with a morphism `prod.lift f₁ f₂ : X ⟶ E₁ ⨯ E₂` that is a monomorphism into a product
of special covers is special. -/
theorem specialCover_of_mono_prodLift (e : FourierEnd)
    {X E₁ E₂ : (gmOpen k : Scheme.{u}).FiniteEtale} (f₁ : X ⟶ E₁) (f₂ : X ⟶ E₂)
    [Mono (prod.lift f₁ f₂)] (h₁ : specialCover k e E₁) (h₂ : specialCover k e E₂) :
    specialCover k e X :=
  specialCover_of_fixesFiber e (fun _ _ => fixesFiber_of_mono_prodLift _ f₁ f₂) h₁ h₂

/-- A cover with a morphism `coprod.desc f₁ f₂ : E₁ ⨿ E₂ ⟶ X` that is an epimorphism from a
coproduct of special covers is special. -/
theorem specialCover_of_epi_coprodDesc (e : FourierEnd)
    {X E₁ E₂ : (gmOpen k : Scheme.{u}).FiniteEtale} (f₁ : E₁ ⟶ X) (f₂ : E₂ ⟶ X)
    [Epi (coprod.desc f₁ f₂)] (h₁ : specialCover k e E₁) (h₂ : specialCover k e E₂) :
    specialCover k e X :=
  specialCover_of_fixesFiber e (fun _ _ => fixesFiber_of_epi_coprodDesc _ f₁ f₂) h₁ h₂

/-- **Subobjects.** A cover with a monomorphism into a special cover is special. -/
theorem specialCover_of_mono (e : FourierEnd) {X E : (gmOpen k : Scheme.{u}).FiniteEtale}
    (f : X ⟶ E) [Mono f] (h : specialCover k e E) : specialCover k e X := by
  have : Mono (prod.lift f f) := mono_of_mono_fac (prod.lift_fst f f)
  exact specialCover_of_mono_prodLift e f f h h

/-- **Quotients.** A cover receiving an epimorphism from a special cover is special. -/
theorem specialCover_of_epi (e : FourierEnd) {X E : (gmOpen k : Scheme.{u}).FiniteEtale}
    (f : E ⟶ X) [Epi f] (h : specialCover k e E) : specialCover k e X := by
  have : Epi (coprod.desc f f) := epi_of_epi_fac (coprod.inl_desc f f)
  exact specialCover_of_epi_coprodDesc e f f h h

/-- A cover isomorphic to a special cover is special. -/
theorem specialCover_of_iso (e : FourierEnd) {X Y : (gmOpen k : Scheme.{u}).FiniteEtale}
    (i : X ≅ Y) (h : specialCover k e X) : specialCover k e Y :=
  specialCover_of_mono e i.inv h

/-- Special covers are closed under isomorphisms. -/
instance specialCover_isClosedUnderIsomorphisms (e : FourierEnd) :
    (specialCover k e).IsClosedUnderIsomorphisms :=
  ⟨fun i h => specialCover_of_iso e i h⟩

/-- **Binary products.** The product of two special covers is special. -/
theorem specialCover_prod (e : FourierEnd) {E₁ E₂ : (gmOpen k : Scheme.{u}).FiniteEtale}
    (h₁ : specialCover k e E₁) (h₂ : specialCover k e E₂) : specialCover k e (E₁ ⨯ E₂) := by
  have : Mono (prod.lift (prod.fst : E₁ ⨯ E₂ ⟶ E₁) prod.snd) := by
    rw [prod.lift_fst_snd]
    infer_instance
  exact specialCover_of_mono_prodLift e prod.fst prod.snd h₁ h₂

/-- **Fibre products.** The fibre product of two special covers over any cover is special. -/
theorem specialCover_pullback (e : FourierEnd) {E₁ E₂ Z : (gmOpen k : Scheme.{u}).FiniteEtale}
    (f : E₁ ⟶ Z) (g : E₂ ⟶ Z) (h₁ : specialCover k e E₁) (h₂ : specialCover k e E₂) :
    specialCover k e (pullback f g) := by
  have : Mono (prod.lift (pullback.fst f g) (pullback.snd f g)) :=
    ⟨fun u v huv => pullback.hom_ext (by simpa using huv =≫ prod.fst)
      (by simpa using huv =≫ prod.snd)⟩
  exact specialCover_of_mono_prodLift e (pullback.fst f g) (pullback.snd f g) h₁ h₂

/-- **Binary coproducts.** The coproduct of two special covers is special. -/
theorem specialCover_coprod (e : FourierEnd) {E₁ E₂ : (gmOpen k : Scheme.{u}).FiniteEtale}
    (h₁ : specialCover k e E₁) (h₂ : specialCover k e E₂) : specialCover k e (E₁ ⨿ E₂) := by
  have : Epi (coprod.desc (coprod.inl : E₁ ⟶ E₁ ⨿ E₂) coprod.inr) := by
    rw [coprod.desc_inl_inr]
    infer_instance
  exact specialCover_of_epi_coprodDesc e coprod.inl coprod.inr h₁ h₂

/-- **The terminal cover.** A terminal finite étale cover (for instance `𝔾_m` itself) is
special. -/
theorem specialCover_of_isTerminal (e : FourierEnd) {T : (gmOpen k : Scheme.{u}).FiniteEtale}
    (hT : IsTerminal T) : specialCover k e T :=
  specialCover_of_forall_fixesFiber e fun _ σ => fixesFiber_of_isTerminal _ hT σ

/-- **The initial cover.** An initial finite étale cover (the empty cover) is special. -/
theorem specialCover_of_isInitial (e : FourierEnd) {I : (gmOpen k : Scheme.{u}).FiniteEtale}
    (hI : IsInitial I) : specialCover k e I := by
  refine specialCover_of_forall_fixesFiber e fun t σ x => ?_
  have : IsEmpty ((Scheme.FiniteEtale.fiber t).obj I) :=
    (PreGaloisCategory.initial_iff_fiber_empty (Scheme.FiniteEtale.fiber t) I).mp ⟨hI⟩
  exact isEmptyElim x

end Langlands.Henniart.Laumon
