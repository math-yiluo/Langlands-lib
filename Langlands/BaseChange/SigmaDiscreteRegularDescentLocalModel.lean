import Langlands.BaseChange.SigmaDiscreteSeriesRingTransport
import Langlands.Representation.Category.UniverseLift

/-! # Regular σ-descent from an isomorphic local model

A regular σ-lift on a model `(F₀, E₀, σ₀)` of the coefficient data `(F, E, σ)`, given by a
compatible pair of bicontinuous ring isomorphisms `F₀ ≃+* F` and `E₀ ≃+* E`, yields the
conclusion of `SigmaDiscreteRegularDescentStatement` for `(F, E, σ)`: an irreducible
admissible square-integrable representation of `GL_n(F)`, together with a constant for any
prescribed σ-intertwiner. Its space is the universe lift `ULift.{uV} V₀` of the space `V₀` of
the base representation `π₀` on the model, a type in `Type (max uV₀ uV)` for any universe
`uV`. When `V₀ : Type 0`, as in the reduction of `SigmaDiscreteRegularDescentStatement`, this
is `Type uV`, an arbitrary universe.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uF₀ uE₀ uV uV₀ uW

namespace Langlands.BaseChange

open MeasureTheory JacquetLanglands

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type uE} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {F₀ : Type uF₀} [Field F₀] [ValuativeRel F₀] [TopologicalSpace F₀]
  [IsNonarchimedeanLocalField F₀]
  {E₀ : Type uE₀} [CommRing E₀] [Algebra F₀ E₀] [TopologicalSpace E₀] [IsTopologicalRing E₀]
  {n : ℕ}
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [TotallyDisconnectedSpace (GeneralLinear n F)]
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]
  [T2Space (GeneralLinear n F₀)] [LocallyCompactSpace (GeneralLinear n F₀)]
  [TotallyDisconnectedSpace (GeneralLinear n F₀)]
  [T2Space (GeneralLinear n E₀)] [LocallyCompactSpace (GeneralLinear n E₀)]
  [TotallyDisconnectedSpace (GeneralLinear n E₀)]

/-- Pulling a representation back along the entrywise isomorphism of a ring isomorphism and then
along that of its inverse gives back the representation, with the identity linear map. -/
def compGeneralLinearRingEquivSymmEquiv (b : E₀ ≃+* E) (hb : Continuous b)
    (hb' : Continuous b.symm) {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear n E) W) :
    Representation.Equiv ((ρ.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom).comp
      (generalLinearRingEquiv (n := n) b.symm hb' hb).toMonoidHom) ρ :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ W) fun g => by
    have hg : generalLinearRingEquiv (n := n) b hb hb'
        (generalLinearRingEquiv (n := n) b.symm hb' hb g) = g := by
      ext i j
      exact b.apply_symm_apply _
    ext w
    change ρ (generalLinearRingEquiv (n := n) b hb hb'
      (generalLinearRingEquiv (n := n) b.symm hb' hb g)) w = ρ g w
    rw [hg]

/-- **Regular σ-descent from a local model.** Let `a : F₀ ≃+* F` and `b : E₀ ≃+* E` be
bicontinuous ring isomorphisms compatible with the structure maps and carrying `σ₀` to `σ`. Let
`ρ` be an irreducible admissible representation of `GL_n(E)` and `A` a σ-intertwiner of `ρ`. If
the pullback of `ρ` to `GL_n(E₀)`, with some σ₀-intertwiner, is a regular σ₀-lift of an
irreducible square-integrable representation `π₀` of `GL_n(F₀)`, then `ρ`, with `A`, is a
regular σ-lift of some irreducible admissible square-integrable representation `π` of `GL_n(F)`
on a space in `Type (max uV₀ uV)`, namely the transport of `π₀`. -/
theorem exists_isRegularSigmaLift_of_ringEquiv
    (a : F₀ ≃+* F) (b : E₀ ≃+* E) (ha : Continuous a) (ha' : Continuous a.symm)
    (hb : Continuous b) (hb' : Continuous b.symm)
    (hab : ∀ x : F₀, b (algebraMap F₀ E₀ x) = algebraMap F E (a x))
    {σ₀ : E₀ ≃ₐ[F₀] E₀} {σ : E ≃ₐ[F] E} (hσ : ∀ x : E₀, b (σ₀ x) = σ (b x))
    (hF : Continuous (algebraMap F E)) {l : ℕ}
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear n E) W} (hρ : IsAdmissible ρ) (hI : ρ.IsIrreducible)
    (A : SigmaIntertwiner σ n ρ)
    {V₀ : Type uV₀} [AddCommGroup V₀] [Module ℂ V₀]
    {π₀ : Representation ℂ (GeneralLinear n F₀) V₀} {hπ₀ : IsAdmissible π₀}
    (hI₀ : π₀.IsIrreducible) (hS₀ : IsSquareIntegrable π₀)
    {hρ₀ : IsAdmissible (ρ.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom)}
    {A₀ : SigmaIntertwiner σ₀ n (ρ.comp (generalLinearRingEquiv (n := n) b hb hb').toMonoidHom)}
    {c₀ : ℂ} (h : IsRegularSigmaLift σ₀ l π₀ hπ₀ _ hρ₀ A₀ c₀) :
    ∃ (V : Type (max uV₀ uV)) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π) (c : ℂ),
      π.IsIrreducible ∧ IsSquareIntegrable π ∧ IsRegularSigmaLift σ l π hπ ρ hρ A c := by
  let κa := generalLinearRingEquiv (n := n) a.symm ha' ha
  let κb := generalLinearRingEquiv (n := n) b hb hb'
  let κb' := generalLinearRingEquiv (n := n) b.symm hb' hb
  have hab' (x : F) : b.symm (algebraMap F E x) = algebraMap F₀ E₀ (a.symm x) := by
    apply b.injective
    rw [b.apply_symm_apply, hab, a.apply_symm_apply]
  have hσ' (x : E) : b.symm (σ x) = σ₀ (b.symm x) := by
    apply b.injective
    rw [b.apply_symm_apply, hσ, b.apply_symm_apply]
  have hF₀ : Continuous (algebraMap F₀ E₀) := by
    have hfun : (algebraMap F₀ E₀ : F₀ → E₀) = b.symm ∘ algebraMap F E ∘ a := by
      funext x
      change algebraMap F₀ E₀ x = b.symm (algebraMap F E (a x))
      rw [← hab, b.symm_apply_apply]
    rw [hfun]
    exact hb'.comp (hF.comp ha)
  have hπ₁ : IsAdmissible (π₀.comp κa.toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv π₀ κa hπ₀
  have hρ₁ : IsAdmissible ((ρ.comp κb.toMonoidHom).comp κb'.toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv _ κb' hρ₀
  have h₁ := h.pullbackRingEquiv a.symm b.symm ha' ha hb' hb hab' hσ' hF hF₀ hπ₁ hρ₁
  let eπ := universeLiftEquiv.{uV} (π₀.comp κa.toMonoidHom)
  have hπ : IsAdmissible (universeLiftRepresentation.{uV} (π₀.comp κa.toMonoidHom)) :=
    (isAdmissible_universeLift_iff _).2 hπ₁
  have h₂ := h₁.transport hπ eπ hρ (compGeneralLinearRingEquivSymmEquiv b hb hb' ρ)
  obtain ⟨c, hc⟩ := h₂.exists_of_isIrreducible hI A
  refine ⟨ULift.{uV} V₀, inferInstance, inferInstance, _, hπ, c, ?_, ?_, hc⟩
  · exact (isIrreducible_universeLift_iff _).2
      ((isIrreducible_comp_continuousMulEquiv_iff π₀ κa).2 hI₀)
  · exact (isSquareIntegrable_iff_of_equiv eπ).1
      (isSquareIntegrable_comp_continuousMulEquiv κa hS₀)

end Langlands.BaseChange
