import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Induction.ConjugateParabolic
import Langlands.Representation.Whittaker.Algebraic
import Langlands.Cohomology.Continuous.InnerConjugation

/-! # Change of group variable and values in normalized smooth induction -/

noncomputable section

namespace Langlands.Endoscopy.InductionTransport

open Induction Aubert.General.GroupTransport Whittaker

universe u v w x

variable {G : Type u} [Group G] [TopologicalSpace G]
  {P Q R U U' : Subgroup G} {α β : G ≃ₜ* G}
  {V : Type v} {W : Type w} {X : Type x}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {χ : SmoothCharacter ℂ P} {η : SmoothCharacter ℂ Q} {ζ : SmoothCharacter ℂ R}
  {σ : Representation ℂ P V} {τ : Representation ℂ Q W} {υ : Representation ℂ R X}

/-- The two compatibility conditions concern the normalizing character and the untwisted action
separately. The inducing representation may already include a spectral parameter. -/
structure Change (α : G ≃ₜ* G) (χ : SmoothCharacter ℂ P) (η : SmoothCharacter ℂ Q)
    (σ : Representation ℂ P V) (τ : Representation ℂ Q W) where
  carries : ∀ g : G, g ∈ P ↔ α g ∈ Q
  character : ∀ p : P, η.toMonoidHom (subgroupEquiv α carries p) = χ.toMonoidHom p
  value : V ≃ₗ[ℂ] W
  intertwines : ∀ (p : P) (v : V), value (σ p v) = τ (subgroupEquiv α carries p) (value v)

/-- Reverse both changes of variables. -/
def Change.symm (d : Change α χ η σ τ) : Change α.symm η χ τ σ where
  carries g := by simpa using (d.carries (α.symm g)).symm
  character q := by
    have h := d.character ((subgroupEquiv α d.carries).symm q)
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    exact h.symm
  value := d.value.symm
  intertwines q w := by
    apply d.value.injective
    have h := d.intertwines ((subgroupEquiv α d.carries).symm q) (d.value.symm w)
    rw [ContinuousMulEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
    rw [LinearEquiv.apply_symm_apply]
    exact h.symm

/-- First apply `d`, then `d'`. -/
def Change.trans (d : Change α χ η σ τ) (d' : Change β η ζ τ υ) :
    Change (α.trans β) χ ζ σ υ where
  carries g := (d.carries g).trans (d'.carries (α g))
  character p := (d'.character (subgroupEquiv α d.carries p)).trans (d.character p)
  value := d.value.trans d'.value
  intertwines p v := (congrArg d'.value (d.intertwines p v)).trans (d'.intertwines _ _)

/-- The actual normalized function module. -/
abbrev Sections (χ : SmoothCharacter ℂ P) (σ : Representation ℂ P V) :=
  SmoothFunctions P (twist χ.toMonoidHom σ)

/-- Postcompose the values before changing the group variable. -/
def Change.onValues (d : Change α χ η σ τ) :
    (twist χ.toMonoidHom σ).IntertwiningMap
      ((twist η.toMonoidHom τ).comp (subgroupEquiv α d.carries).toMonoidHom) where
  toLinearMap := d.value.toLinearMap
  isIntertwining' p := by
    apply LinearMap.ext
    intro v
    change d.value ((χ.toMonoidHom p : ℂ) • σ p v) =
      (η.toMonoidHom (subgroupEquiv α d.carries p) : ℂ) •
        τ (subgroupEquiv α d.carries p) (d.value v)
    rw [map_smul, d.character, d.intertwines]

variable [IsTopologicalGroup G]

/-- The inverse of precomposition by `α` turns the postcomposed function into
`g ↦ d.value (f (α.symm g))`. The target action is restricted along `α`. -/
def Change.forward (d : Change α χ η σ τ) :
    (normalizedSmoothInduced P χ σ).IntertwiningMap
      ((normalizedSmoothInduced Q η τ).comp α.toMonoidHom) :=
  let E := precomposeSmoothInducedGroupEquiv (σ := twist η.toMonoidHom τ)
    (τ := (twist η.toMonoidHom τ).comp (subgroupEquiv α d.carries).toMonoidHom)
    α (subgroupEquiv α d.carries).toMulEquiv (fun _ => rfl) (fun _ => rfl)
  E.symm.toIntertwiningMap.comp (smoothInducedMap P d.onValues)

/-- Normalized transport with the reverse change as inverse. -/
def Change.pullback (d : Change α χ η σ τ) :
    (normalizedSmoothInduced P χ σ).Equiv
      ((normalizedSmoothInduced Q η τ).comp α.toMonoidHom) where
  toIntertwiningMap := d.forward
  invFun := d.symm.forward
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change d.value.symm (d.value (f.1.1 (α.symm (α g)))) = f.1.1 g
    rw [α.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change d.value (d.value.symm (f.1.1 (α (α.symm g)))) = f.1.1 g
    rw [α.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The full character-equivariant dual transports by precomposing with the inverse
of a twisted equivalence. The inverse map precomposes with the equivalence. -/
def functionalTransport {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}
    (α : G ≃ₜ* G) (E : ρ.Equiv (ρ'.comp α.toMonoidHom))
    (ψ : U →* ℂˣ) (ψ' : U' →* ℂˣ) (h : ∀ g : G, g ∈ U ↔ α g ∈ U')
    (hψ : ∀ n : U, ψ' (subgroupEquiv α h n) = ψ n) :
    functionals U ψ ρ ≃ₗ[ℂ] functionals U' ψ' ρ' where
  toFun ℓ := ⟨ℓ.val.comp E.symm.toLinearMap, by
    intro n w
    obtain ⟨m, rfl⟩ := (subgroupEquiv α h).surjective n
    change ℓ.val (E.symm ((ρ'.comp α.toMonoidHom) (m : G) w)) =
      (ψ' (subgroupEquiv α h m) : ℂ) * ℓ.val (E.symm w)
    rw [hψ]
    refine (congrArg ℓ.val (Representation.IntertwiningMap.isIntertwining _ _ E.symm.toIntertwiningMap (m : G) w)).trans ?_
    exact ℓ.property m _⟩
  invFun ℓ := ⟨ℓ.val.comp E.toLinearMap, by
    intro n v
    change ℓ.val (E (ρ (n : G) v)) = (ψ n : ℂ) * ℓ.val (E v)
    rw [← hψ]
    refine (congrArg ℓ.val (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap (n : G) v)).trans ?_
    exact ℓ.property (subgroupEquiv α h n) _⟩
  left_inv ℓ := by
    apply Subtype.ext
    ext v
    change ℓ.val (E.symm (E v)) = ℓ.val v
    rw [Representation.Equiv.symm_apply_apply]
  right_inv ℓ := by
    apply Subtype.ext
    ext w
    change ℓ.val (E (E.symm w)) = ℓ.val w
    rw [Representation.Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Whittaker transport on the normalized inductions. -/
def Change.whittaker (d : Change α χ η σ τ)
    (ψ : U →* ℂˣ) (ψ' : U' →* ℂˣ) (h : ∀ g : G, g ∈ U ↔ α g ∈ U')
    (hψ : ∀ n : U, ψ' (subgroupEquiv α h n) = ψ n) :
    functionals U ψ (normalizedSmoothInduced P χ σ) ≃ₗ[ℂ]
      functionals U' ψ' (normalizedSmoothInduced Q η τ) :=
  functionalTransport α d.pullback ψ ψ' h hψ

/-- Transport with identity on values, for conjugation by an element of the
ambient group and a representation on the very same space. -/
def innerChange (ε : G) (h : ∀ g : G, g ∈ P ↔ ε * g * ε⁻¹ ∈ Q)
    (hc : ∀ p : P, η.toMonoidHom (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) =
      χ.toMonoidHom p) {τ₀ : Representation ℂ Q V}
    (ht : ∀ p : P, τ₀ (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) = σ p) :
    Change (Continuous.innerConjugationEquiv ε) χ η σ τ₀ where
  carries := h
  character := hc
  value := LinearEquiv.refl _ _
  intertwines p v := congrArg (fun A : Module.End ℂ V => A v) (ht p).symm

/-- The ordinary equivariant map `L(ε)` of AGIKMS Theorem 1.8.1(1). -/
def leftTranslation (ε : G) (h : ∀ g : G, g ∈ P ↔ ε * g * ε⁻¹ ∈ Q)
    (hc : ∀ p : P, η.toMonoidHom (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) =
      χ.toMonoidHom p) {τ₀ : Representation ℂ Q V}
    (ht : ∀ p : P, τ₀ (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) = σ p) :
    (normalizedSmoothInduced P χ σ).Equiv (normalizedSmoothInduced Q η τ₀) :=
  conjugateSmoothInducedEquiv (σ := twist χ.toMonoidHom σ) (τ := twist η.toMonoidHom τ₀)
    ε (subgroupEquiv (Continuous.innerConjugationEquiv ε) h).toMulEquiv (fun _ => rfl)
    (by
      intro p
      change (η.toMonoidHom (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) : ℂ) •
        τ₀ (subgroupEquiv (Continuous.innerConjugationEquiv ε) h p) =
        (χ.toMonoidHom p : ℂ) • σ p
      rw [hc, ht])

section Haar

open Aubert.General

/-- For actual closed radicals, matching the positive half moduli follows from
transport of conjugation on the radicals. No character matching input is needed. -/
def Change.ofRadical {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {A B N N' : Subgroup H}
    (a : H ≃ₜ* H) (h : ∀ g : H, g ∈ A ↔ a g ∈ B) (hn : ∀ g : H, g ∈ N ↔ a g ∈ N')
    (c : IsClosed (N : Set H)) (c' : IsClosed (N' : Set H))
    (r : A ≤ Subgroup.normalizer (N : Set H)) (r' : B ≤ Subgroup.normalizer (N' : Set H))
    (s : Representation ℂ A V) (t : Representation ℂ B W) (T : V ≃ₗ[ℂ] W)
    (ht : ∀ (p : A) (v : V), T (s p v) = t (subgroupEquiv a h p) (T v)) :
    Change a (inductionCharacter N A c r) (inductionCharacter N' B c' r') s t where
  carries := h
  character p := (closedHalfCharacter_transport a hn h c' c r' r p).symm
  value := T
  intertwines := ht

end Haar

end Langlands.Endoscopy.InductionTransport
