import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteTraceComparisonStatement
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis MeasureTheory.Measure Langlands.Unramified

/-- The selected linear terms are indexed without repetition by isobaric data,
with the same Euler polynomials almost everywhere. -/
def KPCommonLinearSpectrum (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (L : Type) : Prop :=
  ∃ (D : L → IsobaricData K) (s : ∀ l, SpectralSystem (Global.FinitePlace K) (D l).rank),
    Function.Injective D ∧ (∀ l, IsobaricData.HasSpectralSystem.{0, 0} (D l) (s l)) ∧
    ∀ l m, (s l).SameEulerPolynomials (s m)

/-- Vanishing of the spherical moments including all auxiliary terms away from
one designated system. -/
def KPDiscreteHeckeMoment (W : Type) {I : Type} (a : I → ℂ) : Prop :=
  ∃ (J : Type) (R : W → Type) (_ : ∀ w, Semiring (R w)) (_ : ∀ w, Algebra ℂ (R w))
    (χ : I ⊕ J → ∀ w, R w →ₐ[ℂ] ℂ) (b : J → ℂ),
    (∀ i i' w, χ (.inl i) w = χ (.inl i') w) ∧
    (∀ j i, ∃ w, χ (.inr j) w ≠ χ (.inl i) w) ∧
    (∀ w (h : R w), ∃ B : ℝ, ∀ k, ‖χ k w h‖ ≤ B) ∧
    (∀ w (h : R w), ∃ h' : R w, ∀ k, χ k w h' = starRingEnd ℂ (χ k w h)) ∧
    ∀ (T : Finset W) (h : ∀ w, R w),
      HasSum (fun k => Sum.elim a b k * ∏ w ∈ T, χ k w (h w)) 0

/-- Signed moments at fixed spectral labels with squared Hilbert norms as
the factors at infinity. A nonzero intertwiner from a linear-side factor
forces equality of the two squared-norm functions. -/
def KPDiscreteSquareComparison (W I L F : Type) (p : F → I ⊕ L → ℂ) : Prop :=
  ∃ (G : Type) (_ : Group G) (T : Type) (_ : AddCommGroup T) (_ : Module ℂ T)
    (H : I ⊕ L → Type) (_ : ∀ k, NormedAddCommGroup (H k)) (_ : ∀ k, InnerProductSpace ℂ (H k))
    (_ : ∀ k, CompleteSpace (H k)) (σ : ∀ k, G →* (H k →L[ℂ] H k))
    (κ : I ⊕ L → Type) (u : ∀ k, T →ₗ[ℂ] lp (fun _ : κ k => H k) 2)
    (d : I ⊕ L → ℝ) (z : L → ℂ),
    (∀ k g x, ‖σ k g x‖ = ‖x‖) ∧
    (∀ g t, ∃ t', ∀ k j, u k t' j = σ k g (u k t j)) ∧
    (∀ i, u (.inl i) ≠ 0) ∧
    (∀ i l (A : H (.inr l) →L[ℂ] H (.inl i)), A ≠ 0 →
      (∀ g x, A (σ (.inr l) g x) = σ (.inl i) g (A x)) →
      ∀ t, ‖u (.inl i) t‖ = ‖u (.inr l) t‖) ∧
    (∀ l, ‖z l‖ = 1) ∧
    ∀ r : ℝ, ∀ f t, KPDiscreteHeckeMoment W (fun k : I ⊕ L =>
      if d k = r then Sum.elim (fun _ => (1 : ℂ)) (fun l => -z l) k * p f k *
        (‖u k t‖ ^ 2 : ℝ) else 0)

set_option maxHeartbeats 2600000 in
/-- The comparison at fixed spectral labels on anti-genuine finite tests,
with isotypic components supplied on the cover side. -/
def KPRankTwoDiscreteMomentStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs).localCocycle
        v))) →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
  ∀ (ν : Measure (KPAutomorphicQuotient
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)))
    (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → IsFiniteMeasure ν →
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor
  ∀ (χ : Subgroup.center D.cocycle.Extension →* ℂˣ), (letI := D.adelicTopology; Continuous χ) →
    (∀ z : Subgroup.center D.cocycle.Extension, z.val ∈ kpAutomorphicSubgroup D σ → χ z = 1) →
  let central := fun X : Submodule ℂ (Lp ℂ 2 ν) =>
    ∀ z : Subgroup.center D.cocycle.Extension, ∀ w ∈ X, kpL2RightAction ν hν z.val w = (χ z : ℂ) • w
  ∀ V : Submodule ℂ (Lp ℂ 2 ν), IsKPDiscreteAutomorphicRepresentation ν hν ε V → central V →
  let common := fun (v : HeightOneSpectrum (𝓞 K)) (X : Submodule ℂ (Lp ℂ 2 ν)) =>
      ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ).Extension Wt)
        (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ))),
        @IsHomeomorph _ _ _ Dv.topology
          ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 hc ρ hJ s hs).trans
            (kpFinitePlaceTwistedCoverEquiv hζ v 0 hc ρ).symm) ∧
        τt.IsIrreducible ∧ (letI := Dv.topology; IsAdmissible τt) ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) V ∧
        IsKPL2RightTranslationIsotypic ν hν τt
          (kpFinitePlaceTwistedAdelicEmbedding hζ v 0 hc ρ hJ s hs) X
  ∀ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ v ∉ T, common v V) →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), T ⊆ S ∧
  let packet := {X | IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ central X ∧
    ∀ v ∉ S, common v X}
  ∀ A : Set (Submodule ℂ (Lp ℂ 2 ν)), V ∈ A → A ⊆ packet → A.Pairwise (fun X Y => X ⟂ Y) →
    (∀ X ∈ packet, X ≤ (sSup A).topologicalClosure) →
  let G := fun v : S => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  ∀ B : ∀ v : S, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ)),
    (∀ v : S, @IsHomeomorph _ _ _ (B v).topology
      ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 0 hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v.1 0 hc ρ).symm)) →
  letI : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  haveI : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (B v).totallyDisconnectedSpace
  letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  ∀ (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)]
    (U : A → S → Type) [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i v, IsKPL2RightTranslationIsotypic ν hν (π i v)
      (kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs) i.val ∧
        (π i v).IsIrreducible) →
  let e := fun v : S => (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε).val
  let Test := {f : ∀ v, SchwartzBruhat (G v) // ∀ v a x,
    f v (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ) a * x) = ((e v a : ℂ)⁻¹) * f v x}
  ∃ (L : Type) (_ : KPCommonLinearSpectrum K L)
    (Y : L → S → Type) (_ : ∀ l v, AddCommGroup (Y l v)) (_ : ∀ l v, Module ℂ (Y l v))
    (τ : ∀ l v, Representation ℂ (G v) (Y l v)) (ht : ∀ l v, IsAdmissible (τ l v)),
    (∀ l v, (τ l v).IsIrreducible ∧ ∀ a x, τ l v (inl (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ) a) x = (e v a : ℂ) • x) ∧
    KPDiscreteSquareComparison {v // v ∉ S} A L Test (fun f => Sum.elim
      (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f.val v))
      (fun l => ∏ v, Character.distribution (μ v) (τ l v) (ht l v) (f.val v)))

end Langlands.KazhdanPatterson
