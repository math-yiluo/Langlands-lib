import Langlands.Global.AdelicEisensteinContinuationLocalFrechet
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement
import Langlands.Covering.AdeleCovolumeHaar
import Langlands.Global.AdeleQuotientCompactProof

/-!
# Reduction of the local factorization of the residue map to the normalized long operator

`KPExceptionalResidueLocalFactorizationStatement` says that at a finite place `v` the space
`𝓕₀(ω)` of sections at an exceptional quasicharacter `ω` is spanned by the ranges of the maps
`T : V(P) → 𝓕₀(ω)` that intertwine the local principal series with right translation through
`j_v` and satisfy `θ (T x) = 0` whenever `I x = 0`, where `θ` is the residue of the Eisenstein
series and `I` the local long intertwining integral. Kazhdan and Patterson (§II.1, p. 114, and
§II.2, p. 118) derive this from two facts about the normalized long intertwining operator
`Ĩ_{w₀}(f, ω) = lim_{ω' → ω} (∏_{α>0} L((ω')_α^n))^{-1} I_{w₀}(f, ω')`:

* it factors at `v` through the local long intertwining integral (Proposition II.1.2 and the
  factorization on p. 114);
* it has the same kernel on `𝓕₀(ω)` as `f ↦ θ f` (p. 118).

The first fact is `KPExceptionalLongResidueLocalFactorizationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationStatement`): the
same spanning assertion with `θ` replaced by a limit `Ĩ` of the continued long intertwining
integral, normalized as the residues (`IsKPExceptionalResidue`). The second fact is the last
conjunct of `KPExceptionalGlobalKernelStatement`: `θ f = 0 ↔ Ĩ f = 0` for `f ∈ 𝓕₀(ω)`.
`KPEisensteinContinuationStatement` supplies a continued long intertwining integral with an open
dense domain of holomorphy, to which both statements apply. This module proves that the three
statements imply `KPExceptionalResidueLocalFactorizationStatement`; it does not prove any of
the three.

It proves

* `kpExceptionalResidueLocalFactorizationProperties_of_inputs`, the reduction for the supplied
  cover data, a lift `σ` of the rational points and an additive measure on `𝔸_K`, with `𝔸_K / K`
  compact;
* `kpExceptionalResidueLocalFactorizationStatement_of_inputs`, the reduction of the target.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Domains

/-- A limit in the sense of `IsKPExceptionalResidue` along a domain `U` is also a limit along every
smaller domain `U'`. -/
private theorem isKPExceptionalResidue_of_subset {K : Type u} [Field K] [NumberField K] {n : ℕ}
    [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {S : Set (D.cocycle.Extension → ℂ)} {Λ : Fin r → Fin r → ℂ → ℂ}
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U U' : Set (Fin r → ℂ)} {θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    (hθ : IsKPExceptionalResidue D S Λ Eis U θ) (hU'U : U' ⊆ U) :
    IsKPExceptionalResidue D S Λ Eis U' θ :=
  fun f hf g => (hθ f hf g).mono_left
    (nhdsWithin_mono _ fun _ hν => ⟨hU'U hν.1, hν.2⟩)

end Domains

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  (μA : @Measure (Adeles K) (borel (Adeles K)))

/-- **Reduction of the local factorization of the residue map.** For the supplied cover data, lift
`σ` of the rational points and measure `μA` on `𝔸_K`, with `𝔸_K / K` compact: the global kernel
properties (`KPExceptionalGlobalKernelProperties`), the continuation properties
(`KPEisensteinContinuationProperties`) and the local factorization of the normalized long
operator (`KPExceptionalLongResidueLocalFactorizationProperties`) imply
`KPExceptionalResidueLocalFactorizationProperties`. -/
theorem kpExceptionalResidueLocalFactorizationProperties_of_inputs
    [CompactSpace (AdeleQuotient K)]
    (hK : KPExceptionalGlobalKernelProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ hσ ε μA)
    (hC : KPEisensteinContinuationProperties D₀ c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ hσ ε μA)
    (hN : KPExceptionalLongResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε
      μA) :
    KPExceptionalResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hEisMer θ hθ v Dv hDv P hP g hg
  obtain ⟨Eis', Mw, U₀, hC'⟩ := hC
  have hdom := (hC' ω l hω hl).1
  have hmer := (hC' ω l hω hl).2.1
  have h0 : (0 : (D₀).cocycle.Extension → ℂ) ∈ kpEisensteinSections D₀ c σ hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω :=
    Submodule.zero_mem _
  have hUo : IsOpen U := (hEisMer 0 h0 1).1
  have hUd : Dense U := (hEisMer 0 h0 1).2.1
  have hU₀o : IsOpen (U₀ ω) := ((hmer 0 h0 1).2 Fin.revPerm).1
  have hU₀d : Dense (U₀ ω) := ((hmer 0 h0 1).2 Fin.revPerm).2.1
  have hU'o : IsOpen (U ∩ U₀ ω) := hUo.inter hU₀o
  have hU'd : Dense (U ∩ U₀ ω) := hUd.inter_of_isOpen_left hU₀d hUo
  have hIwdom : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
      ∀ F : (Fin r → ℂ) → (D₀).cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D₀) f F →
        ∀ (x : (D₀).cocycle.Extension) (t : Fin r → Ideles K),
          IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D₀ x) t →
          letI := (D₀).adelicTopology
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ
              (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ) μA
              Fin.revPerm (F ν) x =
            borelHeightCharacter (fun i => ν (Fin.rev i)) t * Mw Fin.revPerm ω ν f x := by
    intro ν hν f hf F hF x t ht
    have h := (hdom ν hν f hf F hF).2 Fin.revPerm x t ht
    have hrev : (fun i => ν ((Fin.revPerm : Equiv.Perm (Fin r))⁻¹ i)) =
        fun i => ν (Fin.rev i) := by
      funext i
      rfl
    rw [hrev] at h
    exact h
  have hIwMer : ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) hσ ω,
      ∀ x : (D₀).cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Mw Fin.revPerm ω ν f x) (U ∩ U₀ ω) :=
    fun f hf x => Langlands.Analysis.Meromorphic.IsMeromorphicOn.mono_of_isOpen_of_dense ((hmer f hf x).2 Fin.revPerm) hU'o hU'd
      Set.inter_subset_right
  have hK' := hK ω l hω hl hexc χ hχ Λ hΛ Eis (Mw Fin.revPerm ω) (U ∩ U₀ ω)
    (fun ν hν f hf F hF => ⟨hEis ν hν f hf F hF, hIwdom ν hν f hf F hF⟩)
    (fun f hf x => ⟨Langlands.Analysis.Meromorphic.IsMeromorphicOn.mono_of_isOpen_of_dense (hEisMer f hf x) hU'o hU'd Set.inter_subset_left,
      hIwMer f hf x⟩)
  have hker := hK'.2
  refine hK'.1.elim fun Ĩ hĨ => ?_
  have hθ' := isKPExceptionalResidue_of_subset hθ (Set.inter_subset_left (t := U₀ ω))
  intro U' μ hμ I hI
  have h2 := hN ω l hω hl hexc χ hχ Λ hΛ (Mw Fin.revPerm ω) (U ∩ U₀ ω) hIwdom hIwMer Ĩ hĨ
    v Dv hDv P hP g hg μ hμ
  -- The two statements elaborate the field structure of the completion at `v` with different
  -- (definitionally equal) proof arguments. Unifying the types of `I` at default transparency
  -- unfolds the abbreviation `KPPrincipalSeriesIntertwiner` and does not terminate in practice;
  -- at reducible transparency the arguments are compared directly.
  with_reducible refine le_trans (h2 I hI) ?_
  with_reducible refine biSup_mono fun T hT => ?_
  have hT1 := hT.1
  have hT2 := hT.2
  have hTx := hT1.1
  refine ⟨?_, fun x hx => ?_⟩
  · with_reducible exact hT1
  · with_reducible exact ((hker θ Ĩ hθ' hĨ (T x) (hTx x)).2.2).mpr (hT2 x hx)

end Properties

/-- **Reduction of `KPExceptionalResidueLocalFactorizationStatement`.** The global kernel
statement (`KPExceptionalGlobalKernelStatement`), the continuation of the Eisenstein series and
intertwining integrals (`KPEisensteinContinuationStatement`) and the local factorization of the
normalized long intertwining operator (`KPExceptionalLongResidueLocalFactorizationStatement`)
imply the local factorization of the residue map. -/
theorem kpExceptionalResidueLocalFactorizationStatement_of_inputs
    (hK : KPExceptionalGlobalKernelStatement.{u}) (hC : KPEisensteinContinuationStatement.{u})
    (hN : KPExceptionalLongResidueLocalFactorizationStatement.{u}) :
    KPExceptionalResidueLocalFactorizationStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have hμA := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  exact kpExceptionalResidueLocalFactorizationProperties_of_inputs hζ c hc ρ hJ s hs hOpen hπ
    (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    ε hε (adeleCovolumeHaar K)
    (hK K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    (hC K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε (adeleCovolumeHaar K) hε hμA)
    (hN K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε (adeleCovolumeHaar K) hμA)

end Langlands.KazhdanPatterson
