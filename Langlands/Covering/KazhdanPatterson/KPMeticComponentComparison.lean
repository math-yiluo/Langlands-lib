import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Representation.IsotypicRestriction
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple

/-! # Quotient tests for witnesses of local components -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open CompactSplitting

section Algebra
open scoped _root_.MonoidAlgebra
variable {H : Type*} [Group H]
  {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module ℂ A] [Module ℂ B] [Module ℂ C]
  {ρ : Representation ℂ H A} {π : Representation ℂ H B} {σ : Representation ℂ H C}

/-- Precomposing the entire family of intertwiners with an epimorphism preserves
both the nonvanishing and the spanning property. -/
theorem componentWitness_of_surjection (q : ρ.IntertwiningMap π)
    (hq : Function.Surjective q)
    (h : (∃ f : π.IntertwiningMap σ, f.toLinearMap ≠ 0) ∧ isotypicPart π σ = ⊤) :
    (∃ f : ρ.IntertwiningMap σ, f.toLinearMap ≠ 0) ∧ isotypicPart ρ σ = ⊤ := by
  obtain ⟨⟨f, hf⟩, htop⟩ := h
  constructor
  · refine ⟨f.comp q, fun he => hf ?_⟩
    ext b
    obtain ⟨a, rfl⟩ := hq b
    exact LinearMap.congr_fun he a
  · apply top_unique
    rw [← htop]
    refine iSup_le fun g => ?_
    apply le_trans _ (range_le_isotypicPart ρ σ (g.comp q))
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hq b
    exact ⟨a, rfl⟩

/-- Any spanning source has the irreducible type as a quotient. The source
itself can be reducible. -/
theorem exists_surjection_of_componentWitness [π.IsIrreducible]
    (h : (∃ f : π.IntertwiningMap σ, f.toLinearMap ≠ 0) ∧ isotypicPart π σ = ⊤)
    (hρ : isotypicPart ρ σ = ⊤) :
    ∃ q : ρ.IntertwiningMap π, Function.Surjective q := by
  obtain ⟨⟨f, hf⟩, htop⟩ := h
  have him : isotypicComponent ℂ[H] σ.asModule π.asModule = ⊤ := by
    apply top_unique
    intro x _
    exact (mem_isotypicPart_iff_modulePart π σ (σ.asModuleEquiv x)).mp (by rw [htop]; exact Submodule.mem_top)
  have : IsSemisimpleModule ℂ[H] σ.asModule := by
    have hs : IsSemisimpleModule ℂ[H] (isotypicComponent ℂ[H] σ.asModule π.asModule) :=
      inferInstance
    rw [him] at hs
    exact (Submodule.topEquiv (R := ℂ[H]) (M := σ.asModule)).isSemisimpleModule_iff.mp hs
  let F := Representation.IntertwiningMap.equivLinearMapAsModule π σ f
  have hinj : Function.Injective F :=
    (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right (fun he => hf (by rw [he]; rfl))
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property F hinj LinearMap.id
  let P := (Representation.IntertwiningMap.equivLinearMapAsModule σ π).symm p
  by_contra hnone
  have hle : isotypicPart ρ σ ≤ LinearMap.ker P.toLinearMap := by
    refine iSup_le fun g => ?_
    have he : P.comp g = 0 := (Representation.IsIrreducible.surjective_or_eq_zero (P.comp g)).resolve_left
      (fun hsurj => hnone ⟨_, hsurj⟩)
    rintro _ ⟨a, rfl⟩
    exact DFunLike.congr_fun he a
  rw [hρ] at hle
  apply hf
  ext b
  have hb : P (f b) = 0 := hle (Submodule.mem_top (x := f b))
  have hid : P (f b) = b := LinearMap.congr_fun hp (π.asModuleEquiv.symm b)
  rw [← hid, hb, map_zero, map_zero]
end Algebra

attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup
  kpGlobalLiftSmoothGroup kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
  finitePlaceLocalArtinCompletionValuativeRel finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r' : ℕ}
  {S : CuspidalOperatorRealization K r'} {v : HeightOneSpectrum (𝓞 K)}
  (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W}

local notation "φ" => Matrix.GeneralLinearGroup.map (n := Fin (r' + 1)) ev.toRingHom

/-- The representation is a quotient of some normalized induction satisfying the
block character test in `IsKPMeticRepresentation`. No irreducibility condition
is imposed on the induction or its quotient. -/
def HasKPMeticQuotientPresentation {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) {r : ℕ}
    (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
    (ρ : Representation ℂ (GeneralLinear r F) A),
    IsKPMeticRepresentation n ρ ∧ ∃ q : ρ.IntertwiningMap π, Function.Surjective q

namespace IsCuspidalRealizationLocalComponent

/-- A quotient map onto a component provides another witness after transport. -/
theorem of_surjection
    {ρ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) U}
    (hπ : IsCuspidalRealizationLocalComponent S v (π.comp φ))
    (q : ρ.IntertwiningMap π) (hq : Function.Surjective q) :
    IsCuspidalRealizationLocalComponent S v (ρ.comp φ) := by
  let q' : Representation.IntertwiningMap (ρ.comp φ) (π.comp φ) :=
    ⟨q.toLinearMap, fun g => q.isIntertwining' (φ g)⟩
  exact componentWitness_of_surjection q' hq hπ

/-- An irreducible component detects all witnesses by a quotient test over the
adic absolute value completion. -/
theorem iff_surjection
    (ρ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) U)
    (hπ : IsCuspidalRealizationLocalComponent S v (π.comp φ)) (hi : π.IsIrreducible) :
    IsCuspidalRealizationLocalComponent S v (ρ.comp φ) ↔
      ∃ q : ρ.IntertwiningMap π, Function.Surjective q := by
  refine ⟨fun hρ => ?_, fun ⟨q, hq⟩ => hπ.of_surjection ev q hq⟩
  have hs : Function.Surjective φ := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map ev.symm.toRingHom g, ?_⟩
    ext i j
    simp
  have := Induction.isIrreducible_comp_of_surjective π φ hs hi
  obtain ⟨q, hq⟩ := exists_surjection_of_componentWitness hπ hρ.2
  refine ⟨⟨q.toLinearMap, ?_⟩, hq⟩
  intro g
  obtain ⟨g, rfl⟩ := hs g
  exact q.isIntertwining' g

/-- Two irreducible witnesses identify the same representation. -/
theorem nonempty_equiv
    {ρ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) U}
    (hπ : IsCuspidalRealizationLocalComponent S v (π.comp φ))
    (hρ : IsCuspidalRealizationLocalComponent S v (ρ.comp φ))
    (hi : π.IsIrreducible) (hj : ρ.IsIrreducible) : Nonempty (π.Equiv ρ) := by
  obtain ⟨q, hq⟩ := (hρ.iff_surjection ev π hj).mp hπ
  have hn : Nontrivial ρ.asModule := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion)) ρ.asModule
  have : Nontrivial U := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  refine ⟨q.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero q).resolve_right ?_)⟩
  intro he
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  obtain ⟨x, rfl⟩ := hq u
  exact hu (DFunLike.congr_fun he x)

/-- A metic source suffices for the existential local premise even if only
its quotient is known to be an actual irreducible component. -/
theorem metic_of_surjection {n : ℕ}
    {ρ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) U}
    (hπ : IsCuspidalRealizationLocalComponent S v (π.comp φ))
    (hmet : IsKPMeticRepresentation n ρ) (q : ρ.IntertwiningMap π)
    (hq : Function.Surjective q) : IsKPMeticLocalComponent n S v ev :=
  ⟨U, _, _, ρ, hπ.of_surjection ev q hq, hmet⟩

/-- For an irreducible component the local existential test is precisely the
existence of a metic quotient presentation. -/
theorem metic_iff_quotient_presentation {n : ℕ}
    (hπ : IsCuspidalRealizationLocalComponent S v (π.comp φ)) (hi : π.IsIrreducible) :
    IsKPMeticLocalComponent n S v ev ↔ HasKPMeticQuotientPresentation n π := by
  constructor
  · rintro ⟨A, hA, mA, ρ, hρ, hm⟩
    exact ⟨A, hA, mA, ρ, hm, (hπ.iff_surjection ev ρ hi).mp hρ⟩
  · rintro ⟨A, hA, mA, ρ, hm, q, hq⟩
    exact hπ.metic_of_surjection ev hm q hq

end IsCuspidalRealizationLocalComponent
end Langlands.KazhdanPatterson
