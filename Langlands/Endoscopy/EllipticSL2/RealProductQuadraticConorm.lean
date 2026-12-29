import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticExpansion

/-! # Fixed translates with quadratic orbital decompositions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) [DecidableEq J] (π : H → J)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))

/-- Ordinary torus evaluation on the transferred tuple and unchanged finite test. -/
def transferredExpansion (c : H → LocalRow d W →₀ ℂ) (b : Row d W →₀ ℂ)
    (y : PureSource I S) : ℂ :=
  torusExpansion r c b (z := z) π (transfer μ dt (realLambda ∘ a) t y.1, y.2)

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Stabilization.TwistedElliptic
open Centralizer GaloisH1 StableIndexCount OrbitalAverage

variable {L : QuasiSplitChart K} {G : GroupScheme (Spec (CommRingCat.of K))}
  {τ : G ≅ G} {D : TwistedInnerForm τ L} {B : EllipticEndoscopy L}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {m : B.Measures D ha} {f : Test G} {g : B.FunctionSpace D}
  {P : positiveTwistedCentre τ → PureSource I S →₀ ℂ}

/-- Actual orbital decompositions for all corresponding translates of a fixed pair.
The regular coefficients and the measured singular coefficients may depend on the
linked conorm and its orbital data, and are common to all translates. -/
def QuadraticConorms (W : Set (Coordinates S)) (m : B.Measures D ha)
    (f : Test G) (g : B.FunctionSpace D) (P : positiveTwistedCentre τ → PureSource I S →₀ ℂ) :
    Prop :=
  ∀ (U : AdmissibleTriple D) (q : B.M.FPoints D), U.A.Links B D U.point q →
    ∀ R : B.OrbitalData D q, ∃ (b : Row d W →₀ ℂ)
        (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ),
      (∀ v, (fun j e => p j e v) = weights hz A (factors μ dt (realLambda ∘ a) t)
        (collect π fun k => c k v)) ∧
      (∀ l, U.pair.orbital (translate l f) =
        Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) (P l)) ∧
      (∀ l, R.orbital (shift B D (m.n l) g) =
        Finsupp.linearCombination ℂ (transferredExpansion r (z := z) π a t μ dt c b) (P l))

namespace QuadraticConorms

variable [Nonempty I] [NumberField.IsTotallyReal K]
  (hr : Function.Surjective r) (hW : IsOpen W) (hinj : Function.Injective z)
  (h : QuadraticConorms r hz A π a t μ dt W m f g P)
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ) (hs : ∀ i, θ i (torusMinusOne _) = -1)

include hr hW hinj hu hν h hs in
theorem conormSums {T : Finset (FinitePlace K)} {V : Set (Coordinates T)}
    (w : FinitePoints d T) (hV : V ∈ 𝓝 (localCoords w))
    (ξ : HeckeCharacter (Extension d)) (hξ : FiniteNormalization r V θ ξ)
    (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ)
    (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)
    (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k)) :
    ConormSums m f g (quadraticRows r θ a t ν ξ X s) (sourceSum r θ ∘ P)
      (transferSum r θ a t μ dt ∘ P) := by
  intro U q link R
  obtain ⟨b, p, c, hp, hf, hg⟩ := h U q link R
  refine ⟨quadraticExpansion r θ hz A p c a t ν ξ X x s b, ?_, ?_, ?_⟩
  · apply (quadraticExpansion_iff r θ hz A p c a t ν ξ X x s b).mpr
    exact (finiteOrbitInterpolation_measured_iff r θ hs w hV hr hz A p c a t ν π hW hinj
      μ dt hu hν ξ hξ X x s hX hx).mpr hp
  · intro l
    rw [hf, Function.comp_apply, sourceSum, Finsupp.linearCombination_mapDomain]
    refine congrArg (fun E => Finsupp.linearCombination ℂ E (P l)) (funext fun y => ?_)
    exact (quadraticExpansion_source r θ hs hz A p c a t ν ξ X x s hX b w hV hr hξ
      μ dt hu hν y).symm
  · intro l
    rw [hg, Function.comp_apply, transferSum, Finsupp.linearCombination_mapDomain]
    refine congrArg (fun E => Finsupp.linearCombination ℂ E (P l)) (funext fun y => ?_)
    exact (quadraticExpansion_target r θ hs hz A p c a t ν ξ X x s hX b w hV hr hξ π hx
      (transfer μ dt (realLambda ∘ a) t y.1) y.2).symm

variable (hdiag : ∀ k, DiagonalCentral (z (π k)))

include hr hW hinj hu hν h hdiag in
theorem matchesTranslates : MatchesTranslates m f g := by
  obtain ⟨x, hx⟩ := (centralLifts_iff r hz π).mpr hdiag
  let ϑ := fun i => continuousInverseRestriction (realChi (radicands r d i))
  have hϑ (i : I) : ϑ i (torusMinusOne _) = -1 := by
    have hc := realChi_isChi (radicands r d i)
    have he := (polarCharacter_unique _ (ϑ i) _ hc).mp
      ((continuousComparison_iff hc (ϑ i)).mpr rfl)
    exact (polarCharacter_isChi_iff _ _).mp (he ▸ hc)
  obtain ⟨ξ, _, hξ⟩ := exists_finiteNormalization r ϑ hϑ hr
  let T : Finset (FinitePlace K) := ∅
  let w : FinitePoints d T := fun _ => 1
  have hV : Set.univ ∈ 𝓝 (localCoords w) := Filter.univ_mem
  have hX (v : globalSamples r S d W) : atReal r (hilbertMap d (sampleUnit r v)) = v.val :=
    (exists_sample_unit r v).choose_spec
  have he := conormSums r hz A π a t ν μ dt hu hν hr hW hinj h ϑ hϑ
    w hV ξ (hξ T Set.univ) (sampleUnit r) x 1 hX hx
  exact he.matchesTranslates (quadratic_aligned r ϑ hϑ a t ν ξ (sampleUnit r) 1 μ dt hu hν
    hX P) rfl

open scoped CategoryTheory.MonObj in
include hr hW hinj hu hν h hdiag in
theorem averagedMatching (F : Inputs.{0}) {hG : IsConnectedReductive G}
    (hτ : IsQuasiSemisimple τ 1) (hreg : SplitRegular τ) (M : EllipticMeasures hG τ)
    (hf : IsTest hG f) (hg : B.TestFunction D g) :
    m.AveragedMatching M g f :=
  averaged F hτ hreg M m hf hg (matchesTranslates r hz A π a t ν «μ» dt hu hν hr hW hinj h hdiag)

end QuadraticConorms
end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
