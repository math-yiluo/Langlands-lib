import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The two homeomorphism conditions on the identification of a place factor fix
one topology on the local cover. -/
theorem kpLocalTopology_eq {X Y : Type*} [t : TopologicalSpace X]
    {t₁ t₂ : TopologicalSpace Y} {e : X → Y}
    (h : @IsHomeomorph _ _ t t₁ e) (h' : @IsHomeomorph _ _ t t₂ e) : t₁ = t₂ := by
  have h₁ : TopologicalSpace.coinduced e t = t₁ := by
    let := t₁
    exact (h.homeomorph e).coinduced_eq
  have h₂ : TopologicalSpace.coinduced e t = t₂ := by
    let := t₂
    exact (h'.homeomorph e).coinduced_eq
  exact h₁.symm.trans h₂

/-- Choice of local splitting data inducing a fixed topology does not affect lifting. -/
theorem IsKPCharacterLift.change_split {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n r : ℕ} {hn : (n : F) ≠ 0}
    {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D D' : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε ρ π) (ht : D.topology = D'.topology) :
    IsKPCharacterLift hn K H c D' ε ρ π := by
  unfold IsKPCharacterLift at h ⊢
  convert h using 1
  all_goals repeat' first | exact ht.symm | congr! 1

/-- Precomposing all local intertwiners with a representation equivalence preserves
both the existence of a nonzero map and the closed span of their images. -/
theorem IsKPL2RightTranslationIsotypic.of_precomp_equiv
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
    [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
    {G : Type*} [Group G] {W W' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W']
    {τ : Representation ℂ G W} {τ' : Representation ℂ G W'}
    {j : G →* D.cocycle.Extension} {V : Submodule ℂ (Lp ℂ 2 ν)}
    (h : IsKPL2RightTranslationIsotypic ν hν τ' j V) (e : τ.Equiv τ') :
    IsKPL2RightTranslationIsotypic ν hν τ j V := by
  have he (g) (x) : e.toLinearEquiv (τ g x) = τ' g (e.toLinearEquiv x) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x
  let E := e.toLinearEquiv.toLinearMap
  have ht (T : W' →ₗ[ℂ] Lp ℂ 2 ν) (hT : ∀ g x, T (τ' g x) = kpL2RightAction ν hν (j g) (T x))
      (g : G) (x : W) : (T.comp E) (τ g x) = kpL2RightAction ν hν (j g) (T.comp E x) := by
    change T (e.toLinearEquiv (τ g x)) = _
    rw [he, hT]
    rfl
  obtain ⟨⟨T, ⟨hV, hT⟩, hn⟩, hspan⟩ := h
  constructor
  · refine ⟨T.comp E, ⟨fun x => hV _, ht T hT⟩, fun hzero => hn ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    exact LinearMap.congr_fun hzero y
  · refine hspan.trans (Submodule.topologicalClosure_mono ?_)
    refine iSup_le fun S => iSup_le fun hS => ?_
    refine le_iSup_of_le (S.comp E) (le_iSup_of_le ⟨fun x => hS.1 _, ht S hS.2⟩ ?_)
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    exact ⟨y, rfl⟩

end Langlands.KazhdanPatterson
