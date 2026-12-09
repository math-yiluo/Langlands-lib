import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLinearity
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingStatement

/-!
# Theorem II.2.1 of Kazhdan and Patterson at the finite places, from its global inputs

The space `V_θ` spanned by the residues `θ f`, `f ∈ 𝓕₀(ω)`, is isotypic of type the image
`V₀ = I(V(P))` of the standard intertwining integral as soon as

* `θ` is linear on `𝓕₀(ω)` (`IsKPExceptionalResidue.map_add_smul`) and commutes with right
  translation (`KPExceptionalResidueStatement`);
* `𝓕₀(ω)` is spanned by the images of maps `T : V(P) → 𝓕₀(ω)` intertwining with right translation
  along which `θ` kills the kernel of `I` (`KPExceptionalResidueLocalFactorizationStatement`);
* some `θ f` is nonzero (`KPExceptionalResidueNonvanishingStatement`).

Indeed each such `T` gives the map `Φ_T : V₀ → V_θ`, `I x ↦ θ (T x)`, which intertwines `V₀` with
right translation. By linearity and the spanning hypothesis on `𝓕₀(ω)`, every `θ f` belongs to the
span of the ranges of the `Φ_T`. Since some `θ f` is nonzero, some `Φ_T` is nonzero. The first part of the module proves this for an arbitrary surjective
intertwining map `q : V → V₀` in place of `I`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

section Factorization

variable {R M M₂ M₃ : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- A linear map vanishing on the kernel of a surjective linear map `q` factors through `q`. -/
theorem exists_comp_eq_of_surjective (q : M →ₗ[R] M₂) (hq : Function.Surjective q)
    (f : M →ₗ[R] M₃) (h : ∀ x, q x = 0 → f x = 0) : ∃ φ : M₂ →ₗ[R] M₃, ∀ x, φ (q x) = f x :=
  ⟨(LinearMap.ker q).liftQ f (fun x hx => LinearMap.mem_ker.mpr (h x (LinearMap.mem_ker.mp hx))) ∘ₗ (q.quotKerEquivOfSurjective hq).symm,
    fun x => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply,
        Submodule.liftQ_apply]⟩

end Factorization

section Isotypic

variable {G X V V₀ V' : Type*} [Group G] [Group X] [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀]
  [Module ℂ V₀] [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}

/-- `IsRightTranslationIsotypic` through `rightTranslationIntertwiners`. -/
theorem isRightTranslationIsotypic_iff (ρ : Representation ℂ G V) (j : G →* X)
    (W : Submodule ℂ (X → ℂ)) :
    IsRightTranslationIsotypic ρ j W ↔
      (∃ T ∈ rightTranslationIntertwiners ρ j W, T ≠ 0) ∧
        W ≤ ⨆ T ∈ rightTranslationIntertwiners ρ j W, LinearMap.range T :=
  Iff.rfl

/-- Let `θ` be a map on functions on `X`, linear on a subspace `F` and commuting there with right
translation through `j : G →* X`, and let `q : V → V₀` be a surjective intertwining map of
representations of `G` whose kernel lies in the kernel of an intertwining map `I` from `V`. If `F`
is spanned by the images of the maps `T : V → F` that intertwine with right translation and along
which `θ` kills the kernel of `I`, and `θ` does not vanish on `F`, then the span of `θ '' F` is
isotypic of type `V₀`. -/
theorem isRightTranslationIsotypic_of_factorization (ρ₀ : Representation ℂ G V₀) (j : G →* X)
    (I : ρ.IntertwiningMap ρ') (q : V →ₗ[ℂ] V₀) (hq : Function.Surjective q)
    (hqρ : ∀ g x, q (ρ g x) = ρ₀ g (q x)) (hqI : ∀ x, q x = 0 → I x = 0) (F : Submodule ℂ (X → ℂ)) (θ : (X → ℂ) → X → ℂ)
    (hadd : ∀ f ∈ F, ∀ f' ∈ F, θ (f + f') = θ f + θ f')
    (hsmul : ∀ (a : ℂ), ∀ f ∈ F, θ (a • f) = a • θ f)
    (hequiv : ∀ f ∈ F, ∀ g, θ (Whittaker.rightTranslation ℂ X (j g) f) =
      Whittaker.rightTranslation ℂ X (j g) (θ f))
    (hspan : F ≤ ⨆ T ∈ {T ∈ rightTranslationIntertwiners ρ j F | ∀ x, I x = 0 → θ (T x) = 0},
      LinearMap.range T)
    (hne : ∃ f ∈ F, θ f ≠ 0) :
    IsRightTranslationIsotypic ρ₀ j (Submodule.span ℂ (θ '' F)) := by
  rw [isRightTranslationIsotypic_iff]
  set W := Submodule.span ℂ (θ '' F)
  set N := ⨆ Φ ∈ rightTranslationIntertwiners ρ₀ j W, LinearMap.range Φ
  -- Each admissible `T` gives an intertwining map `Φ` with `Φ (q x) = θ (T x)`.
  have hΦ : ∀ T ∈ {T ∈ rightTranslationIntertwiners ρ j F | ∀ x, I x = 0 → θ (T x) = 0},
      ∃ Φ ∈ rightTranslationIntertwiners ρ₀ j W, ∀ x, Φ (q x) = θ (T x) := by
    rintro T ⟨⟨hTF, hTρ⟩, hTq⟩
    let θT : V →ₗ[ℂ] (X → ℂ) :=
      { toFun := fun x => θ (T x)
        map_add' := fun x y => by rw [map_add, hadd _ (hTF x) _ (hTF y)]
        map_smul' := fun a x => by rw [map_smul, hsmul a _ (hTF x), RingHom.id_apply] }
    obtain ⟨Φ, hΦq⟩ := exists_comp_eq_of_surjective q hq θT fun x hx => hTq x (hqI x hx)
    refine ⟨Φ, ⟨fun y => ?_, fun g y => ?_⟩, hΦq⟩
    · obtain ⟨x, rfl⟩ := hq y
      rw [hΦq]
      exact Submodule.subset_span ⟨T x, hTF x, rfl⟩
    · obtain ⟨x, rfl⟩ := hq y
      change Φ (ρ₀ g (q x)) = _
      rw [← hqρ, hΦq, hΦq]
      change θ (T (ρ g x)) = _
      rw [hTρ, hequiv _ (hTF x)]
      rfl
  -- Every `θ f`, `f ∈ F`, lies in the span `N` of the images of the intertwining maps.
  have hθN : ∀ f ∈ F, θ f ∈ N := by
    have hθ0 : θ 0 = 0 := by
      have h := hsmul 0 0 F.zero_mem
      rwa [zero_smul, zero_smul] at h
    let F' : Submodule ℂ (X → ℂ) :=
      { carrier := {f | f ∈ F ∧ θ f ∈ N}
        add_mem' := fun {f f'} hf hf' => ⟨F.add_mem hf.1 hf'.1, by
          rw [hadd f hf.1 f' hf'.1]; exact N.add_mem hf.2 hf'.2⟩
        zero_mem' := ⟨F.zero_mem, by rw [hθ0]; exact N.zero_mem⟩
        smul_mem' := fun a {f} hf => ⟨F.smul_mem a hf.1, by
          rw [hsmul a f hf.1]; exact N.smul_mem a hf.2⟩ }
    have hle : F ≤ F' := hspan.trans <| iSup₂_le fun T hT => by
      rintro _ ⟨x, rfl⟩
      obtain ⟨Φ, hΦW, hΦq⟩ := hΦ T hT
      refine ⟨hT.1.1 x, ?_⟩
      change θ (T x) ∈ N
      rw [← hΦq]
      exact (le_iSup₂ (f := fun Φ (_ : Φ ∈ rightTranslationIntertwiners ρ₀ j W) =>
        LinearMap.range Φ) Φ hΦW) (LinearMap.mem_range_self Φ (q x))
    exact fun f hf => (hle hf).2
  have hWN : W ≤ N := Submodule.span_le.mpr <| by
    rintro _ ⟨f, hf, rfl⟩
    exact hθN f hf
  refine ⟨?_, hWN⟩
  by_contra h
  push Not at h
  obtain ⟨f, hf, hθf⟩ := hne
  have hN : N = ⊥ := iSup₂_eq_bot.mpr fun Φ hΦW => by rw [h Φ hΦW, LinearMap.range_zero]
  have := hθN f hf
  rw [hN, Submodule.mem_bot] at this
  exact hθf this

end Isotypic

section Assembly

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

/-- **Kazhdan–Patterson, Theorem II.2.1, at the finite places, from its inputs.** The residues of
the Eisenstein series commuting with right translation (`KPExceptionalResidueStatement`), their
local factorization through the image of the intertwining integral
(`KPExceptionalResidueLocalFactorizationStatement`) and their nonvanishing
(`KPExceptionalResidueNonvanishingStatement`) imply `KPThetaFiniteComponentStatement`. -/
theorem kpThetaFiniteComponentStatement_of_inputs
    (hres : KPExceptionalResidueStatement.{u})
    (hfac : KPExceptionalResidueLocalFactorizationStatement.{u})
    (hnv : KPExceptionalResidueNonvanishingStatement.{u}) :
    KPThetaFiniteComponentStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε ω l hω hl hexc χ hχ Λ hΛ Eis U
    hchamber hmero θ hθ v Dv hDv P hP g hg U' μ hμ I hI
  have hres' := (hres K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl hexc χ hχ Λ
    hΛ Eis U hchamber hmero).2 θ hθ
  have hlin := hθ.map_add_smul _ _ _ _ _ _ _ _ hω hl hchamber hmero fun i j hij => (hΛ i j hij).1
  have hfac' := hfac K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl hexc χ hχ Λ hΛ
    Eis U hchamber hmero θ hθ v Dv hDv P hP g hg μ hμ
  have hnv' := hnv K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl hexc χ hχ Λ hΛ
    Eis U hchamber hmero θ hθ
  let _ := Dv.topology
  refine isRightTranslationIsotypic_of_factorization _ _ I I.toLinearMap.rangeRestrict
    (LinearMap.surjective_rangeRestrict _) ?_ ?_ _ θ hlin.1 hlin.2
    (fun f hf h => (hres' f hf).2 _) ?_ ?_
  · exact fun g x => Subtype.ext (LinearMap.congr_fun (I.isIntertwining' g) x)
  · exact fun x hx => congrArg Subtype.val hx
  -- The inputs are stated in other modules; their types agree with the goal up to proofs only.
  · with_reducible exact hfac' I hI
  · with_reducible exact hnv'

/-- `KPThetaFiniteComponentStatement` follows from the existence and right-translation
equivariance of the residues (`KPExceptionalResidueStatement`), their local factorization through
the image of the intertwining integral (`KPExceptionalResidueLocalFactorizationStatement`) and
their nonvanishing (`KPExceptionalResidueNonvanishingStatement`), all at the same universe. -/
def KPThetaFiniteComponentReduction : Prop :=
  KPExceptionalResidueStatement.{u} → KPExceptionalResidueLocalFactorizationStatement.{u} →
    KPExceptionalResidueNonvanishingStatement.{u} → KPThetaFiniteComponentStatement.{u}

theorem kpThetaFiniteComponentReduction : KPThetaFiniteComponentReduction.{u} :=
  fun hres hfac hnv => kpThetaFiniteComponentStatement_of_inputs hres hfac hnv

end Assembly

end Langlands.KazhdanPatterson
