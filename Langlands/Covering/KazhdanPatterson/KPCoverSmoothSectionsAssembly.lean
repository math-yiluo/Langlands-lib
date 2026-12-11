import Langlands.Covering.CentralCoverTorusReduction
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceReduction
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothSectionsReduction
import Langlands.Covering.KazhdanPatterson.KPCoverTorusCommonDomain

/-!
# Assembly of the smooth Bernstein–Lapid statement on the Kazhdan–Patterson cover

This file reduces `KPCoverSmoothSectionsStatement`, Bernstein–Lapid, Theorem 2.3 (1), (3), (4)
and (6), for the Borel Eisenstein series of the adelic Kazhdan–Patterson cover of `GL_r` on all
smooth sections of finite level, to the following inputs:

* the `K_∞`-finite Bernstein–Lapid theorem on finite central coverings,
  `CoverEisensteinTheoremStatement`;
* the fixed-level parts of the smooth statement at the Kazhdan–Patterson cover,
  `KPCoverSmoothFixedLevelStatement`: `CoverSmoothFixedLevelFor` and
  `CoverSmoothIntertwiningFrechetFixedLevelFor` at the Kazhdan–Patterson datum;
* the common torus domain at the Kazhdan–Patterson cover, `KPCoverTorusCommonDomainStatement`.

Declarations:

* `KPCoverSmoothFixedLevelStatement` and `kpCoverSmoothFixedLevel_of_cover`, which derives it
  from the fixed-level statements on all finite central coverings,
  `CoverSmoothFixedLevelStatement` and `CoverSmoothIntertwiningFrechetFixedLevelStatement`.
* `kpCoverSmoothTorus_of_parts`: the inputs give `KPCoverSmoothTorusStatement`, by the per-covering
  reduction `coverSmoothTorusReduction` read at the Kazhdan–Patterson cover.
* `KPCoverSmoothSectionsAssemblyStatement` and its proof `kpCoverSmoothSectionsAssembly`: the
  inputs give `KPCoverSmoothSectionsStatement`, through `kpCoverEisensteinInstance_of_cover`,
  `kpCoverSmoothTorus_of_parts` and `kpCoverSmoothSections_of_torus`.
* `kpCoverSmoothSections_of_inputs`: the same conclusion with the common domain replaced by the
  inputs of `kpCoverTorusCommonDomainReduction` (the constant-term criterion
  `CoverTorusConstantTermCriterionStatement` and the intertwining singularity statement
  `KPCoverTorusIntertwiningSingularitiesStatement`) and the fixed-level parts by their
  statements on all finite central coverings.

None of the inputs is proved here.
-/

noncomputable section

universe u

open Filter CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GeneralLinear NumberField Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Covering.CentralCover

attribute [local instance] trivialCoefficientAction

/-- The fixed-level parts of the smooth Bernstein–Lapid statement at the adelic
Kazhdan–Patterson cover of `GL_r` over a number field `K`, of any degree `n ≥ 1`, with the data
of `KPCoverSmoothTorusStatement`: `CoverSmoothFixedLevelFor` (meromorphic continuation of the
Eisenstein series and of the intertwining operators on the smooth sections of one finite level
annihilated by one ideal of finite codimension) and `CoverSmoothIntertwiningFrechetFixedLevelFor`
(local Fréchet meromorphy of the fixed-level intertwining continuation). -/
def KPCoverSmoothFixedLevelStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (_hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))),
    letI := (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).adelicTopology
    letI := (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).adelic_isTopologicalGroup
      hOpen
    CoverSmoothFixedLevelFor.{u, u} K (kpLinearScheme K r)
        (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension
        (kpCoverProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))
        (kpCoverRationalLift (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
          (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)) ∧
      CoverSmoothIntertwiningFrechetFixedLevelFor.{u, u} K (kpLinearScheme K r)
        (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension
        (kpCoverProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))
        (kpCoverRationalLift (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
          (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor))

/-- The fixed-level statements on all finite central coverings give the fixed-level parts at
the Kazhdan–Patterson cover: the cover is a finite central covering
(`isFiniteCentralCovering_kpCoverProjection`) and `kpCoverRationalLift` is a rational lift
(`isRationalLift_kpCoverRationalLift`). -/
theorem kpCoverSmoothFixedLevel_of_cover (hfix : CoverSmoothFixedLevelStatement.{u, u})
    (hfrechet : CoverSmoothIntertwiningFrechetFixedLevelStatement.{u, u}) :
    KPCoverSmoothFixedLevelStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hπ' := isFiniteCentralCovering_kpCoverProjection D hOpen hπ
  have hσ' := isRationalLift_kpCoverRationalLift D σ hσ
  exact ⟨hfix K (kpLinearScheme K r) D.cocycle.Extension (kpCoverProjection D)
      (kpCoverRationalLift D σ) hπ' hσ',
    hfrechet K (kpLinearScheme K r) D.cocycle.Extension (kpCoverProjection D)
      (kpCoverRationalLift D σ) hπ' hσ'⟩

/-- The `K_∞`-finite theorem on finite central coverings, the fixed-level parts and the common
torus domain at the Kazhdan–Patterson cover give the split torus parts there, by the
per-covering reduction `coverSmoothTorusReduction`. -/
theorem kpCoverSmoothTorus_of_parts (hBL : CoverEisensteinTheoremStatement.{u, u})
    (hfix : KPCoverSmoothFixedLevelStatement.{u})
    (hdom : KPCoverTorusCommonDomainStatement.{u}) :
    KPCoverSmoothTorusStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hfixed, hfrechet⟩ := hfix K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ
  exact coverSmoothTorusReduction K (kpLinearScheme K r) D.cocycle.Extension
    (kpCoverProjection D) (kpCoverRationalLift D σ)
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D σ hσ) hBL hfixed hfrechet
    (hdom K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ)

/-- The `K_∞`-finite Bernstein–Lapid theorem on finite central coverings, the fixed-level
parts of the smooth statement at the Kazhdan–Patterson cover and the common torus domain there
imply the Bernstein–Lapid statement for all Kazhdan–Patterson Borel sections. -/
def KPCoverSmoothSectionsAssemblyStatement : Prop :=
  CoverEisensteinTheoremStatement.{u, u} → KPCoverSmoothFixedLevelStatement.{u} →
    KPCoverTorusCommonDomainStatement.{u} → KPCoverSmoothSectionsStatement.{u}

/-- Proof of `KPCoverSmoothSectionsAssemblyStatement`: the compact-finite instance comes from
`kpCoverEisensteinInstance_of_cover`, the split torus parts from `kpCoverSmoothTorus_of_parts`,
and `kpCoverSmoothSections_of_torus` combines them. -/
theorem kpCoverSmoothSectionsAssembly : KPCoverSmoothSectionsAssemblyStatement.{u} :=
  fun hBL hfix hdom =>
    kpCoverSmoothSections_of_torus (kpCoverEisensteinInstance_of_cover hBL)
      (kpCoverSmoothTorus_of_parts hBL hfix hdom)

/-- The Bernstein–Lapid statement for all Kazhdan–Patterson Borel sections from the
`K_∞`-finite theorem, the torus constant-term criterion and the Kazhdan–Patterson intertwining
singularity statement (which give the common torus domain by
`kpCoverTorusCommonDomainReduction`), and the fixed-level statements on all finite central
coverings. -/
theorem kpCoverSmoothSections_of_inputs (hBL : CoverEisensteinTheoremStatement.{u, u})
    (hct : CoverTorusConstantTermCriterionStatement.{u, u})
    (hsing : KPCoverTorusIntertwiningSingularitiesStatement.{u})
    (hfix : CoverSmoothFixedLevelStatement.{u, u})
    (hfrechet : CoverSmoothIntertwiningFrechetFixedLevelStatement.{u, u}) :
    KPCoverSmoothSectionsStatement.{u} :=
  kpCoverSmoothSectionsAssembly hBL (kpCoverSmoothFixedLevel_of_cover hfix hfrechet)
    (kpCoverTorusCommonDomainReduction hBL hct hsing)

end Langlands.KazhdanPatterson
