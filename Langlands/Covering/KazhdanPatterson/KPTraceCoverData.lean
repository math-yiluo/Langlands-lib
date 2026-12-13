import Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceKernelGlobalizationProof
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology
import Langlands.Covering.KazhdanPatterson.KPScalarPowerLiftTransport
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement

/-! # Adelic covers with specified local data for trace comparison -/

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain NumberField KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- The arithmetic and topological data of the adelic cover used for trace comparison. -/
structure KPTraceCoverData (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ) where
  hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v))
  ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K
  hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹
  hTor : Function.Injective (typeATorusQuotientProjection r K)
  J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))
  hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v)
  s : ∀ v, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension
  hs : ∀ v (x : J v), (s v x).right = x.val
  topology : let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    ∀ v, TopologicalSpace (D.localCocycle v).Extension
  group : let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    ∀ v, @IsTopologicalGroup (D.localCocycle v).Extension (topology v) _
  levels : let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    ∀ᶠ v in cofinite, @IsOpen _ (topology v) (D.liftedLevel v : Set (D.localCocycle v).Extension)
  proj : let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    ∀ v, @IsLocalHomeomorph _ _ (topology v) _ (projection (D.localCocycle v))
  ε : FaithfulCoefficientCharacter (rootsOfUnity n K)

namespace KPTraceCoverData

variable {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ r c)

noncomputable abbrev datum :=
  WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c C.hc C.ρ C.hJ C.s C.hs

noncomputable abbrev rationalLift :=
  WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor

/-- Every local splitting at a finite place gives the topology from the adelic cover
in the determinant-twisted coordinates. -/
theorem isHomeomorph_twisted (v : HeightOneSpectrum (𝓞 K))
    (D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    @IsHomeomorph _ _ (C.topology (.inl v)) D.topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm) := by
  let : TopologicalSpace (C.datum.localCocycle (.inl v)).Extension := C.topology (.inl v)
  let : IsTopologicalGroup (C.datum.localCocycle (.inl v)).Extension := C.group (.inl v)
  obtain ⟨D', hD'⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c C.hc C.ρ C.hJ C.s C.hs v
    (C.proj (.inl v))
  let Φ := kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ
  obtain ⟨hf, hg⟩ := continuous_cover_equiv_of_projection (kpFinitePlace_natCast_ne_zero v)
    D D' Φ (ContinuousMulEquiv.refl _) (fun _ => rfl)
  let := D.topology
  let := D'.topology
  let j : (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension ≃ₜ*
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c C.hc C.ρ).Extension :=
    { Φ with continuous_toFun := hf, continuous_invFun := hg }
  exact j.symm.toHomeomorph.isHomeomorph.comp hD'

/-- Local splittings in twisted coordinates exist at every finite place. -/
theorem exists_twistedSplitting (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty (LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) := by
  let : TopologicalSpace (C.datum.localCocycle (.inl v)).Extension := C.topology (.inl v)
  let : IsTopologicalGroup (C.datum.localCocycle (.inl v)).Extension := C.group (.inl v)
  obtain ⟨D, _⟩ := exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c C.hc C.ρ C.hJ C.s C.hs v
    (C.proj (.inl v))
  exact ⟨LocalSplitData.comap (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ)
    (ContinuousMulEquiv.refl _) (fun _ => rfl) D⟩

end KPTraceCoverData

/-- Extension of the prescribed local characters to adelic cover data in rank at least two. -/
def KPTraceCoverDataExistenceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (r : ℕ), 1 < r →
  ∀ (c : ℤ) (ψ : (typeASteinbergProjection r (HeightOneSpectrum.adicAbv K v).Completion).ker →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ α a b, ψ (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)⁻¹ a b) →
  ∀ ε : FaithfulCoefficientCharacter (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion),
    ∃ C : KPTraceCoverData hζ r c, kpFinitePlaceKernelCharacter hζ v C.ρ = ψ ∧
      kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property = ε

theorem kpTraceCoverDataExistence : KPTraceCoverDataExistenceStatement := by
  intro K _ _ n _ hζ v r hr c ψ hψ ε
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = d + 2 := ⟨r - 2, by omega⟩
  obtain ⟨ρ, hcoeff, hρ⟩ := kpFinitePlaceKernelGlobalization K n hζ v d ψ hψ
  have hc (w : KTheory.NumberFieldPlace K) :
      (typeASteinbergProjection (d + 2) (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup (d + 2) (placeCompletion K w)) := by
    let : Infinite (placeCompletion K w) := Infinite.of_injective _ (algebraMap K _).injective
    exact (kpMilnorKernel (placeCompletion K w) d).1
  have hTor := typeATorusQuotientProjection_injective_of_milnorKernel (kpMilnorKernel K d)
  obtain ⟨Dv, _⟩ := exists_integral_localSplitData (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (kpFinitePlace_rootsOfUnity_pow v)
  obtain ⟨J, hJ, s, hs, τ, hgrp, hOpen, hπ, _⟩ :=
    kpNumberFieldCoverTopology K n hζ (d + 2) c hc ρ hcoeff v Dv
  let μ := kpFinitePlaceCoefficientEquiv hζ v
  let ε₀ : FaithfulCoefficientCharacter (rootsOfUnity n K) :=
    ⟨ε.val.comp μ.toMonoidHom, ε.property.comp μ.injective⟩
  refine ⟨⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, τ, hgrp, hOpen, hπ, ε₀⟩, hρ, ?_⟩
  exact Subtype.ext (MonoidHom.ext fun a => congrArg ε.val (μ.apply_symm_apply a))

end Langlands.KazhdanPatterson
