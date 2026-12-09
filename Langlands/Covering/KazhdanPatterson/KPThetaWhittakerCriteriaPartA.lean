import Langlands.Covering.KazhdanPatterson.KPLocalCuspidalWhittakerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerCriteriaStatement
import Langlands.Covering.KazhdanPatterson.KPWhittakerCuspidalPieceProof
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Part (a) of Theorem II.2.5 of Kazhdan and Patterson from local inputs

Part (a) of `KPThetaWhittakerCriteriaProperties` follows from two Library statements and one
local input. The statements are the isotypic decomposition of the residual space at the finite
places (`KPThetaFiniteComponentProperties`) and the smoothness of the residues
(`KPExceptionalResidueProperties`). The cuspidal piece of a representation with a Whittaker
functional is the proved theorem `kpWhittakerCuspidalPiece`. The local input is a realization of
`V₀(ω_v)` with irreducible image at every finite place with `|n|_v = 1`
(`KPFinitePlaceIrreducibleRealization`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

/-- A stable nonzero subspace of an irreducible representation is everything. -/
theorem submodule_eq_top_of_isIrreducible {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} (hπ : π.IsIrreducible) (W : Submodule ℂ V)
    (hW : ∀ g, ∀ w ∈ W, π g w ∈ W) (h0 : W ≠ ⊥) : W = ⊤ := by
  let W' : Subrepresentation π := ⟨W, fun g _ hv => hW g _ hv⟩
  rcases hπ.eq_bot_or_eq_top W' with h | h
  · exact (h0 (congrArg Subrepresentation.toSubmodule h)).elim
  · exact congrArg Subrepresentation.toSubmodule h

/-- A number field has a finite place `v` with `|n|_v = 1`. -/
theorem exists_adicAbv_natCast_eq_one {K : Type u} [Field K] [NumberField K] (n : ℕ) [NeZero n] :
    ∃ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 := by
  have hfin : {w : KTheory.NumberFieldPlace K | w ∉ kpNumberFieldTamePlaces (K := K) n}.Finite :=
    eventually_cofinite.mp (eventually_kpNumberFieldTamePlaces (K := K) n)
  have : Infinite (HeightOneSpectrum (𝓞 K)) := numberField_finitePlaces_infinite (K := K)
  obtain ⟨v, hv⟩ := (hfin.preimage Sum.inl_injective.injOn).infinite_compl.nonempty
  refine ⟨v, ?_⟩
  simpa [kpNumberFieldTamePlaces] using hv

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

/-- At the finite place `v` the local component `V₀(ω_v)` has an irreducible realization. There
are local splitting data `D_v` for `σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle` whose
topology makes `WeilHilbertSymbol.kpFinitePlaceCoverEquiv` a homeomorphism, and inducing data `P`
with the faithful character `ε ∘ ι_v⁻¹` whose central character agrees with `ω` through `j_v` on
the central elements that `j_v` sends to `kpPowerCenterPreimage`. There are also a lift `g` of
the longest permutation, a Haar measure `μ`, and an intertwiner `I` given by the standard
integral, such that the representation on the image of `I` is irreducible. These are the
realizations of `KPFinitePlaceWhittakerRankSatisfies` and `KPThetaFiniteComponentProperties`. -/
def KPFinitePlaceIrreducibleRealization (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ Dv : LocalSplitData (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)),
    @IsHomeomorph _ _ _ Dv.topology
      (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) ∧
  ∃ P : KPPrincipalSeriesCharacter (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlaceCoefficientCharacter hζ v ε hε),
    (∀ (z : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1))
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)))
      (hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs z.1.1 ∈
          kpPowerCenterPreimage D₀ c),
      P.centralCharacter z = ω ⟨_, hz⟩) ∧
  ∃ (g : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension)
    (hg : projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) g =
      GeneralLinear.permutation (r + 1) (HeightOneSpectrum.adicAbv K v).Completion Fin.revPerm),
    letI := Dv.topology
    let U' := kpIntertwiningSubgroup (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlace_natCast_ne_zero v) g
    letI : MeasurableSpace U' := kpIntertwiningBorel
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) Dv
      (kpFinitePlace_natCast_ne_zero v) g
    ∃ μ : Measure U', μ.IsHaarMeasure ∧
    ∃ I : KPPrincipalSeriesIntertwiner (kpFinitePlace_natCast_ne_zero v) P (P.weylTwist hg),
      HasKPIntertwiningIntegral (kpFinitePlace_natCast_ne_zero v) P hg μ I ∧
      (kpPrincipalSeriesIntertwinerImage (kpFinitePlace_natCast_ne_zero v)
        I).obj.representation.IsIrreducible

variable [CompactSpace (AdeleQuotient K)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K (r + 1) γ)
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)

set_option maxHeartbeats 400000 in
/-- **Part (a) of Theorem II.2.5 of Kazhdan and Patterson, from local inputs.** Assume the
isotypic decomposition `KPThetaFiniteComponentProperties` and the residue properties
`KPExceptionalResidueProperties` for this cover. Let
`ω`, `χ`, `Λ`, `Eis`, `U` and the residue `θ` be as in `KPThetaWhittakerCriteriaProperties`.
Suppose that `V₀(ω_v)` has an irreducible realization at every finite place `v` with
`|n|_v = 1`, and that the hypothesis of part (a) holds: at those places the Whittaker functionals
on `V₀(ω_v)` form a nonzero space. Then for every nontrivial continuous character `ψ` of `𝔸_K`
trivial on `K` some `f₀ ∈ 𝓕₀(ω)` has a Whittaker coefficient of `θ f₀` that is not identically
zero. -/
theorem exists_borelWhittakerCoefficient_ne_zero_of_irreducibleRealization
    (hfin : KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hres : KPExceptionalResidueProperties D₀ c hOpen hπ hA σ hσ ε)
    (ω : kpPowerCenterPreimage D₀ c →* ℂˣ) (l : Fin (r + 1) → ℝ)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) (hl : IsKPEisensteinExponent D₀ c ω l)
    (hωe : IsKPAdelicExceptionalCharacter D₀ c ω)
    (χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K)
    (hχ : ∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ)
    (hΛ : ∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : (Fin (r + 1) → ℂ) → ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (U : Set (Fin (r + 1) → ℂ))
    (hEis : ∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin (r + 1) → ℂ) → (D₀).cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
        Eis ν f = kpEisensteinSeries D₀ σ (F ν))
    (hmero : ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω, ∀ g : (D₀).cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f g) U)
    (θ : ((D₀).cocycle.Extension → ℂ) → (D₀).cocycle.Extension → ℂ)
    (hθ : IsKPExceptionalResidue D₀ (kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    (hreal : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      KPFinitePlaceIrreducibleRealization hζ c hc ρ hJ s hs ε hε ω v)
    (hWh : ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
      KPFinitePlaceWhittakerRankSatisfies hζ c hc ρ hJ s hs ε hε ω v (0 < ·))
    (ψ : AddChar (Adeles K) Circle) (hψc : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ x, ψ x ≠ 1) :
    ∃ f₀ ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω,
      (letI := (D₀).adelicTopology
       borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
          (θ f₀)) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_adicAbv_natCast_eq_one (K := K) n
  obtain ⟨Dv, hDv, P, hP, g, hg, μ, hμ, I, hI, hirr⟩ := hreal v hv
  have hn := kpFinitePlace_natCast_ne_zero (K := K) (n := n) v
  obtain ⟨ψv⟩ := Langlands.HarmonicAnalysis.nonempty_unitaryAdditiveCharacter
    (HeightOneSpectrum.adicAbv K v).Completion
  have hrank0 := hWh v hv Dv hDv P hP g hg μ hμ
  have hiso0 := hfin ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero θ hθ v Dv hDv P hP g hg μ hμ
  with_reducible have hrank := hrank0 I hI ψv
  with_reducible have hiso := hiso0 I hI
  have hne := fun h => hrank.ne' (Submodule.rank_eq_zero.mpr h)
  have hCusp : KPWhittakerCuspidalPieceStatement.{u} := kpWhittakerCuspidalPiece
  unfold KPWhittakerCuspidalPieceStatement at hCusp
  with_reducible
    have hcusp := hCusp _ _ _ _ _ _ _ _ _ hne
  have hsm := (hres ω l hω hl hωe χ hχ Λ hΛ Eis U hEis hmero).2 θ hθ
  have hθc := fun f (hf : f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω) => (hsm f hf).1.1
  have hθs : ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω, ∀ γ e,
      θ f (σ γ * e) = θ f e := fun f hf => (hsm f hf).1.2.2.1
  with_reducible
    have hmain := exists_borelWhittakerCoefficient_ne_zero_of_isRightTranslationIsotypic hζ v
      c hc ρ hJ s hs hOpen hπ σ hσ hA Dv _ (submodule_eq_top_of_isIrreducible hirr) hcusp
      (kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω) θ
      (fun f hf => hθc f (SetLike.mem_coe.mp hf))
      (fun f hf => hθs f (SetLike.mem_coe.mp hf)) hiso ψ hψc hψK hψ1
  obtain ⟨f, hf, hf0⟩ := hmain
  exact ⟨f, SetLike.mem_coe.mp hf, hf0⟩

end Properties

end Langlands.KazhdanPatterson
