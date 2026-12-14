import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismProof
import Langlands.Algebra.HarishChandra.InvariantEvaluation
import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.Archimedean.GKStableQuotient
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationProof
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientProof
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionCompactAdmissibility
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionStatement
import Langlands.Representation.RealReductive.JacquetModuleExactnessProof
import Langlands.Representation.RealReductive.JacquetModuleFiniteLengthReductionProof
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesEquivalence
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFiniteGenerationProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesParameterFinitenessProof
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof

/-! # Finiteness of irreducibles at a fixed infinitesimal character -/

open Module

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra (IsSplitCartan)
open Langlands.Algebra.LieCentralRadical (baseChangeHom)
open Langlands.Archimedean
open Langlands.Archimedean.ConstituentCompression
open Langlands.Automorphic.PlaceComponent (restrictCompact restrictLie)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' uT uI

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem principalSeries_equiv {P : ParabolicPair R}
    {d d' : MinimalPrincipalSeriesData.{u, v, w} P}
    (hd : d.exponent = d'.exponent) (hσ : d.inducing.IsEquivalent d'.inducing)
    (Y : d.HarishChandraModule) (Y' : d'.HarishChandraModule) :
    Y.toGKModule.IsEquivalent Y'.toGKModule := by
  cases d with
  | mk σ ν hirr hu hfd =>
    cases d' with
    | mk τ ν' hirr' hu' hfd' =>
      change ν = ν' at hd
      subst ν'
      obtain ⟨E, hE⟩ := P.exists_normalizedInduction_equiv ν hσ
      exact isEquivalent_harishChandraModule E hE Y.isHarishChandraModule Y'.isHarishChandraModule

private theorem isAdmissibleGKModule_of_isAdmissibleLC {π : FrechetRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hπ : IsHarishChandraModuleOf R π ρ dπ) (hA : IsAdmissibleLC π.action R.maximalCompact) :
    IsAdmissibleGKModule ρ := by
  let σ : Representation ℂ R.maximalCompact π.Space :=
    π.linearRepresentation.comp R.maximalCompact.subtype
  have hσ : IsAdmissibleGKModule σ := hA
  let i : ρ.IntertwiningMap σ :=
    { toLinearMap := (harishChandraSpace R π).subtype
      isIntertwining' := fun k => LinearMap.ext (hπ.1 k) }
  exact hσ.of_injective i Subtype.val_injective

private theorem infinitesimalCharacter_eq_of_injective_intertwiner
    {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R} [Nontrivial X.Space]
    {χ ψ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hχ : HasSpecifiedInfinitesimalCharacter R X.lieAction χ)
    (hψ : HasSpecifiedInfinitesimalCharacter R Y.lieAction ψ)
    (f : X.Space →ₗ[ℂ] Y.Space) (hf : X.IsIntertwiner Y f) (hinj : Function.Injective f) :
    χ = ψ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
  have hfx : f x ≠ 0 := fun h => hx (hinj (h.trans f.map_zero.symm))
  ext z
  have hz := envelopingAction_intertwine X.lieAction Y.lieAction f hf.2 z.val x
  change f ((UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val) x) =
    (UniversalEnvelopingAlgebra.lift ℂ Y.lieAction z.val) (f x) at hz
  rw [hχ z, hψ z, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul] at hz
  exact smul_left_injective (R := ℂ) hfx hz

private theorem isGKConstituent_of_injective_intertwiner
    {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    (f : X.Space →ₗ[ℂ] Y.Space) (hf : X.IsIntertwiner Y f) (hinj : Function.Injective f) :
    IsGKConstituent Y.compactAction Y.lieAction X.compactAction X.lieAction := by
  classical
  let e := LinearEquiv.ofInjective f hinj
  have hW : IsGKSubmodule Y.compactAction Y.lieAction (LinearMap.range f) := by
    constructor
    · rintro k _ ⟨x, rfl⟩
      exact ⟨X.compactAction k x, hf.1 k x⟩
    · rintro Z _ ⟨x, rfl⟩
      exact ⟨X.lieAction Z x, hf.2 Z x⟩
  refine isOperatorConstituent_iff_exists_isGKSubquotientMap.mpr
    ⟨LinearMap.range f, hW, e.symm.toLinearMap, e.symm.surjective, ?_, ?_⟩
  · intro k y
    obtain ⟨x, rfl⟩ := e.surjective y
    apply e.injective
    change e (e.symm _) = e (X.compactAction k (e.symm (e x)))
    rw [e.apply_symm_apply, e.symm_apply_apply]
    exact Subtype.ext (hf.1 k x).symm
  · intro Z y
    obtain ⟨x, rfl⟩ := e.surjective y
    apply e.injective
    change e (e.symm _) = e (X.lieAction Z (e.symm (e x)))
    rw [e.apply_symm_apply, e.symm_apply_apply]
    exact Subtype.ext (hf.2 Z x).symm

set_option maxHeartbeats 600000 in
/-- A family of irreducibles covered by the constituents of finitely many
finite-length modules has finitely many isomorphism classes. -/
private theorem exists_fin_family_of_finite_length_cover
    {T : Type uT} (X : T → GKModule.{u, v, w} R) (hirr : ∀ t, (X t).IsIrreducible)
    {I : Type uI} [Finite I] (Y : I → GKModule.{u, v, w'} R)
    (hlen : ∀ i, (Y i).HasFiniteLength)
    (hcover : ∀ t, ∃ i, IsGKConstituent (Y i).compactAction (Y i).lieAction
      (X t).compactAction (X t).lieAction) :
    ∃ (m : ℕ) (reps : Fin m → T), ∀ t, ∃ j, (X t).IsEquivalent (X (reps j)) := by
  classical
  choose s hhead hlast using fun i => gkCompositionSeries (Y i).compactAction (Y i).lieAction
    (hlen i).1 (hlen i).2 ⊥ ⊤ bot_le
  let Idx (i : I) := Fin ((s i).length + 1)
  let Pairs := Σ i : I, Idx i × Idx i
  let : Finite Pairs := inferInstanceAs (Finite (Σ i : I, Fin ((s i).length + 1) ×
    Fin ((s i).length + 1)))
  -- The composition factors may live in a different universe from the irreducibles.
  let realizes (a : Pairs) (t : T) : Prop :=
    let W := s a.1 a.2.1
    let N := s a.1 a.2.2
    let Q := W.val.comap N.val.subtype
    let hQ := isGKSubmodule_comap_restrict W.prop N.prop
    let ρQ := (restrictCompact N.prop).quotient Q hQ.1
    let πQ := quotientLieAction (restrictLie N.prop) Q hQ.2
    ∃ e : (N.val ⧸ Q) ≃ₗ[ℂ] (X t).Space,
      (∀ k x, e (ρQ k x) = (X t).compactAction k (e x)) ∧
      ∀ Z x, e (πQ Z x) = (X t).lieAction Z (e x)
  have hrealizes (t : T) : ∃ a : Pairs, realizes a t := by
    obtain ⟨i, hi⟩ := hcover t
    let chain : Idx i →o GKStableSubspaces (Y i).compactAction (Y i).lieAction :=
      ⟨fun j => s i j, (s i).strictMono.monotone⟩
    have hbot : chain ⊥ = ⊥ := hhead i
    have htop : chain ⊤ = ⊤ := hlast i
    have ht : IsGKConstituent (restrictCompact (chain ⊤).prop) (restrictLie (chain ⊤).prop)
        (X t).compactAction (X t).lieAction := by
      rw [htop]
      exact hi.of_surjective
        (⊤ : GKStableSubspaces (Y i).compactAction (Y i).lieAction).val.subtype
        (fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩)
        (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨a, b, -, hab, hfactor⟩ :=
      exists_covBy_of_stableSubspace_constituent
        (inferInstance : WellFoundedLT (Idx i)) (inferInstance : WellFoundedGT (Idx i))
        chain hbot (hirr t) ht
    have hcov : s i a ⋖ s i b := by
      have hsucc : a.val + 1 = b.val := by
        have hlt : a.val < b.val := hab.lt
        refine eq_of_le_of_not_lt (Nat.succ_le_of_lt hlt) ?_
        intro hgap
        let c : Idx i := ⟨a.val + 1, hgap.trans b.isLt⟩
        exact hab.2 (show a < c from Nat.lt_succ_self _) (show c < b from hgap)
      let j : Fin (s i).length := ⟨a.val, by omega⟩
      have h₁ : j.castSucc = a := Fin.ext rfl
      have h₂ : j.succ = b := Fin.ext hsucc
      have hstep : s i j.castSucc ⋖ s i j.succ := (s i).step j
      simpa only [h₁, h₂] using hstep
    have : Nontrivial (X t).Space := (hirr t).1
    exact ⟨⟨i, a, b⟩, IsGKConstituent.exists_linearEquiv hfactor
      (isIrreducibleGKModule_stableQuotient_of_covBy hcov)⟩
  have hequiv {a : Pairs} {t t' : T} (h : realizes a t) (h' : realizes a t') :
      (X t).IsEquivalent (X t') := by
    obtain ⟨e, heK, heL⟩ := h
    obtain ⟨e', heK', heL'⟩ := h'
    refine ⟨e.symm.trans e', ⟨fun k x => ?_, fun Z x => ?_⟩⟩
    · obtain ⟨y, rfl⟩ := e.surjective x
      change e' (e.symm ((X t).compactAction k (e y))) =
        (X t').compactAction k (e' (e.symm (e y)))
      rw [← heK, e.symm_apply_apply, e.symm_apply_apply, heK']
    · obtain ⟨y, rfl⟩ := e.surjective x
      change e' (e.symm ((X t).lieAction Z (e y))) =
        (X t').lieAction Z (e' (e.symm (e y)))
      rw [← heL, e.symm_apply_apply, e.symm_apply_apply, heL']
  let Occurring := {a : Pairs // ∃ t, realizes a t}
  let : Fintype Occurring := Fintype.ofFinite Occurring
  choose representative hrep using fun a : Occurring => a.prop
  let enumerate := Fintype.equivFin Occurring
  refine ⟨_, representative ∘ enumerate.symm, ?_⟩
  intro t
  obtain ⟨a, ha⟩ := hrealizes t
  let b : Occurring := ⟨a, t, ha⟩
  refine ⟨enumerate b, ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hequiv ha (hrep b)

set_option maxHeartbeats 600000 in
/-- Finite-length constituent covers of the irreducibles at each character give the
finite lists of irreducibles in the finiteness statement. -/
theorem infinitesimalCharacterFiniteness_of_finite_length_cover
    (cover : ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
      [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        ∃ (m : ℕ) (Y : Fin m → GKModule.{u, v, w'} R), (∀ i, (Y i).HasFiniteLength) ∧
          ∀ X : GKModule.{u, v, w} R, X.IsIrreducible →
            HasSpecifiedInfinitesimalCharacter R X.lieAction χ →
            ∃ i, IsGKConstituent (Y i).compactAction (Y i).lieAction X.compactAction X.lieAction) :
    InfinitesimalCharacterFinitenessStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR χ
  let T := {X : GKModule.{u, v, w} R // X.IsIrreducible ∧
    HasSpecifiedInfinitesimalCharacter R X.lieAction χ}
  obtain ⟨m, Y, hlen, hcover⟩ := cover 𝔸 G R hR χ
  obtain ⟨r, reps, hrep⟩ := exists_fin_family_of_finite_length_cover
    (T := T) Subtype.val (fun t => t.2.1) Y hlen (fun t => hcover t.1 t.2.1 t.2.2)
  refine ⟨r, fun i => (reps i).1.Space, fun i => (reps i).1.addCommGroup,
    fun i => (reps i).1.complexModule, fun i => (reps i).1.compactAction,
    fun i => (reps i).1.lieAction, fun i => ⟨(reps i).1.compatible, (reps i).2⟩, ?_⟩
  intro X _ _ ρ d hX hI hχ
  let t : T := ⟨{ Space := X, compactAction := ρ, lieAction := d, compatible := hX }, hI, hχ⟩
  exact hrep t

set_option maxHeartbeats 600000 in
private theorem finite_length_cover_of_principalSeries
    (hSub : AlgebraicMinimalPrincipalSeriesSubrepresentationStatement.{u, v, w, w'})
    (hParam : MinimalPrincipalSeriesParameterFinitenessStatement.{u, v, w'})
    (hGen : MinimalPrincipalSeriesFiniteGenerationStatement.{u, v, w'})
    (hLength : FinitelyGeneratedAdmissibleGKFiniteLengthStatement.{u, v, max v w'})
    (hR : R.IsInnerType) {P : ParabolicPair R} (hP : P.IsMinimal)
    (hCenter : ∀ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule),
      ∃ ψ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R Y.lieAction ψ)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    ∃ (m : ℕ) (Z : Fin m → GKModule.{u, v, max v w'} R), (∀ i, (Z i).HasFiniteLength) ∧
      ∀ X : GKModule.{u, v, w} R, X.IsIrreducible →
        HasSpecifiedInfinitesimalCharacter R X.lieAction χ →
        ∃ i, IsGKConstituent (Z i).compactAction (Z i).lieAction X.compactAction X.lieAction := by
  classical
  obtain ⟨m, reps, hreps, hclassify⟩ := hParam 𝔸 G R hR P hP χ
  choose Y _ using hreps
  refine ⟨m, fun i => (Y i).toGKModule, fun i => ?_, fun X hI hχ => ?_⟩
  · let : FiniteDimensional ℂ (reps i).inducing.Space := (reps i).finiteDimensional
    have hAdm : IsAdmissibleLC (reps i).frechetRepresentation.action R.maximalCompact :=
      P.isAdmissibleLC_normalizedInductionRep (reps i).inducing (reps i).exponent
    exact hLength 𝔸 G R hR (Y i).toGKModule
      (isAdmissibleGKModule_of_isAdmissibleLC (Y i).isHarishChandraModule hAdm)
      (hGen 𝔸 G R hR P hP (reps i) (Y i))
  · have : Nontrivial X.Space := hI.1
    obtain ⟨d, W, f, hf, hinj⟩ := hSub 𝔸 G R hR P hP X hI χ hχ
    obtain ⟨ψ, hψ⟩ := hCenter d W
    have hχψ : χ = ψ := infinitesimalCharacter_eq_of_injective_intertwiner
      (X := X) (Y := W.toGKModule) hχ hψ f hf hinj
    subst ψ
    obtain ⟨i, hν, hσ⟩ := hclassify d W hψ
    obtain ⟨e, he⟩ := principalSeries_equiv hν hσ W (Y i)
    let g := e.toLinearMap.comp f
    have hg : X.IsIntertwiner (Y i).toGKModule g := by
      constructor
      · intro k x
        change e.toLinearMap (f (X.compactAction k x)) =
          (Y i).toGKModule.compactAction k (e.toLinearMap (f x))
        rw [hf.1, he.1]
      · intro Z x
        change e.toLinearMap (f (X.lieAction Z x)) =
          (Y i).toGKModule.lieAction Z (e.toLinearMap (f x))
        rw [hf.2, he.2]
    exact ⟨i, isGKConstituent_of_injective_intertwiner (X := X) (Y := (Y i).toGKModule)
      g hg (e.injective.comp hinj)⟩

set_option maxHeartbeats 600000 in
private theorem infinitesimalCharacterFiniteness_of_principalSeries
    (hSub : AlgebraicMinimalPrincipalSeriesSubrepresentationStatement.{u, v, w, 0})
    (hLength : FinitelyGeneratedAdmissibleGKFiniteLengthStatement.{u, v, v}) :
    InfinitesimalCharacterFinitenessStatement.{u, v, w} := by
  have hInduced := inducedInfinitesimalCharacter.{u, v, 0}
  apply infinitesimalCharacterFiniteness_of_finite_length_cover
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR χ
  obtain ⟨P, hP⟩ := exists_minimalParabolicPair R
  have hM := P.zeroLevi_isInnerType_of_leviGroup (langlandsDecomposition 𝔸 G R P hR).2.2.1
  obtain ⟨T, hT⟩ := P.exists_thetaStableCartan_zeroLevi hP
  obtain ⟨_, _, _, _, hTC, _, _, _, _, hInduce⟩ := hInduced 𝔸 G R P hR T hT
  let TC := (baseChangeHom (K := ℂ) T.incl).range
  change IsSplitCartan TC at hTC
  refine finite_length_cover_of_principalSeries hSub minimalPrincipalSeriesParameterFiniteness.{u, v, 0}
    minimalPrincipalSeriesFiniteGeneration hLength hR hP (fun d Y => ?_) χ
  obtain ⟨χσ, Λσ, hΛσ, hChar⟩ := d.exists_inducingHarishChandraParameter hM hTC
  obtain ⟨_, ψ, _, _, ρ, D, hHC, hψ⟩ := (hInduce d.inducing Λσ χσ hΛσ hChar).1 d.exponent
  change IsHarishChandraModuleOf R d.frechetRepresentation ρ D at hHC
  exact ⟨ψ, (Y.isHarishChandraModule.lieAction_eq hHC).symm ▸ hψ⟩

open Langlands.Algebra Langlands.Algebra.HarishChandra in
/-- At a fixed infinitesimal character only finitely many irreducible
`(𝔤, K)`-modules occur up to equivalence. -/
theorem infinitesimalCharacterFiniteness : InfinitesimalCharacterFinitenessStatement.{u, v, w} :=
  infinitesimalCharacterFiniteness_of_principalSeries
    algebraicMinimalPrincipalSeriesSubrepresentation.{u, v, w, 0}
    (finitelyGeneratedAdmissibleGKFiniteLengthReduction.{u, v, v}
      minimalParabolicPairExistence casselmanNilradicalQuotient osborneFiniteGeneration
      jacquetModuleExactness
      (jacquetModuleFiniteLengthReduction casselmanNilradicalQuotient splitCartanOfReductive
        harishChandraIsomorphism rootReflectionGroupFinite invariantEvaluation))

end Langlands.RealReductive
