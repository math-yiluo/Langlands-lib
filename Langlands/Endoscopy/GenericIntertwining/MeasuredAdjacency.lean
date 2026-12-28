import Langlands.Endoscopy.GenericIntertwining.CompactAdjunction
import Langlands.Endoscopy.GenericIntertwining.AlignedEquations
import Langlands.Representation.Unitary.Completion
import Langlands.Representation.Plancherel.CompactNormalizedInductionDuality
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace

namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General Plancherel.CompactInduction

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (K : OpenSubgroup G) {M : Subgroup G} {π : Representation ℂ M V}

namespace CompactRestriction

/-- Restriction followed by the canonical map into the Hilbert completion. -/
def continuous (b : InvariantPositiveForm π) (P : LeviParabolic M)
    (τ : Representation ℂ M V) : P.toParabolic.sections τ →ₗ[ℂ] C(K, b.HilbertCompletion) where
  toFun f :=
    ⟨fun k => b.toHilbert (P.toParabolic.eval τ f k),
      ((Induction.eval_isLocallyConstant P.P
        (twist P.toParabolic.half.toMonoidHom (τ.comp P.split.projection)) f).comp
        b.toHilbert).continuous.comp continuous_subtype_val⟩
  map_add' f g := by
    ext k
    exact map_add b.toHilbert (P.toParabolic.eval τ f k) (P.toParabolic.eval τ g k)
  map_smul' c f := by
    ext k
    exact map_smul b.toHilbert c (P.toParabolic.eval τ f k)

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hK : IsCompact (K : Set G)) (b : InvariantPositiveForm π)

/-- One common Hilbert space for the restrictions of all parabolics. -/
abbrev Space := Lp b.HilbertCompletion 2 (measure K hK)

theorem exists_embedding (P : LeviParabolic M) (τ : Representation ℂ M V)
    (hi : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val) :
    ∃ e : P.toParabolic.sections τ →ₗ[ℂ] Space K hK b,
      Function.Injective e ∧ IsCompactEmbedding K (RankinSelberg.normalizedCompactOpenHaar K hK)
        b P τ e := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : (measure K hK).IsOpenPosMeasure := (measure_isHaar K hK).toIsOpenPosMeasure
  let t := ContinuousMap.toLp (E := b.HilbertCompletion) 2 (measure K hK) ℂ
  refine ⟨t.toLinearMap.comp (continuous K b P τ), ?_, ?_⟩
  · intro f g he
    have ht : Function.Injective t := ContinuousMap.toLp_injective (measure K hK)
    have h : continuous K b P τ f = continuous K b P τ g := ht he
    apply P.toParabolic.restrictTo_injective K hi τ
    funext k
    exact b.toHilbert_injective (DFunLike.congr_fun h k)
  · intro f g
    change ⟪t (continuous K b P τ f), t (continuous K b P τ g)⟫_ℂ = _
    rw [L2.inner_def]
    refine Eq.trans ?_ (integral_subtype_comap (μ := RankinSelberg.normalizedCompactOpenHaar K hK)
      K.isOpen.measurableSet (fun k => b.inner (P.toParabolic.eval τ f k)
        (P.toParabolic.eval τ g k)))
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (measure K hK)
      (continuous K b P τ f), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (measure K hK)
      (continuous K b P τ g)] with k hf hg
    exact (congrArg₂ (inner ℂ) hf hg).trans
      (b.inner_toHilbert (P.toParabolic.eval τ f k) (P.toParabolic.eval τ g k))

end CompactRestriction

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureSpectral
open ClassicalTits ClassicalWeight ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily RationalWeyl

namespace PairAssembly.WeylWeights

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {D P : Parabolic G} {w : Lift D P} {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {m : ℕ} {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {π₀ : Representation ℂ D.M V}
    {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {x : PairAssembly.{u,v} F (ConductorExponent.base F) m}
    {W : x.WeylWeights w d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}

/-- Construct all the compact models, injectivity and reflected adjunction
from measured integrals accumulating on each outward edge separately. -/
theorem measuredAdjacency (hK : IsCompact (K : Set G))
    (b : InvariantPositiveForm π₀) (hs : IsSmooth π₀)
    (hr : ∀ i, conj (W.direction i) = W.direction i)
    (hc : ∀ β ∈ positiveWeights W.L, blockExponent W.wt β W.direction ≠ 0 ∧
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
      Nonempty (CenteredDecomposition (W.pair β)))
    (height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π₀ A q) T)
    (hint : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
      chamberDistance W.std D.M Q R = 1 →
      chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
      ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s, PairedIntegrals K Q R
        (W.twists π₀ A q z) (W.twists π₀ A q (-conj z)) (T z Q R) (T (-conj z) R Q)) :
    Nonempty (W.AdjacentData K π₀ A q T (fun _ => CompactRestriction.Space K hK b)) := by
  choose e hi he using fun Q hQ => CompactRestriction.exists_embedding K hK b Q
    (W.twists π₀ A q 0) ((height Q hQ).picture π₀ q W.twist).iwasawa
  refine ⟨⟨hr, hc, height, hm, e, hi, ?_⟩⟩
  intro Q hQ R hR h₁ h₂
  obtain ⟨s, h⟩ := hint Q hQ R hR h₁ h₂
  refine ⟨s, h.mono fun z hz => ?_⟩
  exact PairedIntegrals.pairing (B := fun _ => CompactRestriction.Space K hK b)
    b hs hr height e he T hQ hR z hz

end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
