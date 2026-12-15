import Langlands.Covering.KazhdanPatterson.KPStarProductLift
import Langlands.Covering.KazhdanPatterson.KPCompletionLiftReduction
import Langlands.Covering.KazhdanPatterson.KPLiftDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension

/-! # Reduction to star trace products at finite completions -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis IsDedekindDomain NumberField
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar determinant)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Existence of normalized comparisons with and without the distinguished place.
The auxiliary data are functions subject to the local coefficient norm condition. -/
def HasKPStarTraceProducts {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n r : ℕ} [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsAdmissible π) : Prop :=
    let G := K.pointwiseMul (determinantTwist H c)
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    letI : BorelSpace G.Extension := ⟨rfl⟩
    ∃ (μ : Measure (GeneralLinear r F)) (ν : Measure G.Extension) (_ : μ.IsHaarMeasure)
      (_ : ν.IsHaarMeasure),
    (∀ y : G.Extension, ∃ U : Set G.Extension, IsOpen U ∧ y ∈ U ∧ Set.InjOn (projection G) U ∧
      ∀ J ⊆ U, μ (projection G '' J) = ν J) ∧
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → KPGenuineSmoothRep.{0,0} G D.topology ε)
      (ha : ∀ i, IsAdmissible (L i).obj.representation)
      (χ : ∀ i, UnitaryCentralCharacter (L i).obj.representation),
    (∀ i, (L i).obj.IsIrreducible) ∧ (∀ i j, (χ i).character = (χ j).character) ∧
    ∃ (V S : Type) (_ : Fintype V) (_ : Fintype S) (X : V → Type)
      (R : ∀ v, S ⊕ ι → X v → ℂ) (A : ∀ v, X v → ℂ),
    (∀ v, KPTraceRangeNorm (R v) (A v)) ∧
    (∀ x : ∀ v, X v, ∑ a, ∏ v, R v (.inl a) (x v) = ∏ v, A v (x v)) ∧
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat G.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) →
      (∀ z, f z = kpStarPullback hn K H c ε ft z) →
      ∀ x : ∀ v, X v,
      ∑ i, Character.distribution ν (L i).obj.representation (ha i) ft * ∏ v, R v (.inr i) (x v) =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ f *
          ∏ v, A v (x v))

/-- Local form of the comparison input, allowing an equivalent model after twisting. -/
def KPStarProductsAtPairing {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) : Prop :=
  ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K := steinbergKPCocycle hc ψ n hn (fun a => Subtype.ext a.property) H 0
    ∀ (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
      (∀ a : Fˣ, a ^ n = 1 → ω a = 1) → (∀ z : Fˣ, ‖(ω z : ℂ)‖ = 1) →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      π.IsIrreducible → IsSquareIntegrable π → HasScalarCharacter π scalar ω →
    ∃ (χ : Fˣ →* ℂˣ) (τ : SmoothRep.{0,0,0} ℂ (GeneralLinear r F))
      (hs : IsSquareIntegrable τ.representation),
      IsOpen (χ.ker : Set Fˣ) ∧ (∀ a : Fˣ, a ^ n = 1 → χ a = 1) ∧
      Nonempty ((twist (χ.comp determinant) π).Equiv τ.representation) ∧
      HasKPStarTraceProducts hn K H c D ε τ.representation hs.isAdmissible

set_option maxHeartbeats 3000000 in
theorem kpScalarPowerLiftAtPairing_of_starProducts {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
    [Fintype (rootsOfUnity n F)] (hr : 0 < r) (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (h : KPStarProductsAtPairing r n hn H) : KPScalarPowerLiftAtPairing r n hn H := by
  intro c hc₀ ψ₀ hψ₀ K₀ D₀ ε ω hω hu W _ _ π hi hs hact
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨hc, ψ, hψ, D, he, hD⟩ := exists_kpSteinbergFamily_extending hζ hn hA hH c hc₀ ψ₀ hψ₀ D₀
  subst ψ₀
  have heD := eq_of_heq hD
  subst D₀
  obtain ⟨χ, τ, ht, ho, hχ, ⟨e⟩, hprod⟩ := h c (hc r) (ψ r) (hψ r) (D r) ε ω hω hu W π hi hs hact
  let ω' := χ.comp (powMonoidHom r) * ω
  have hω' (z : rootsOfUnity n F) : ω' z.val = 1 := by
    change χ (z.val ^ r) * ω z.val = 1
    rw [map_pow, hχ z.val z.property, hω z.val z.property, one_pow, one_mul]
  have hact' : HasScalarCharacter τ.representation scalar ω' := by
    intro a v
    obtain ⟨w, rfl⟩ := e.toLinearEquiv.surjective v
    have heq := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' (scalar a)) w
    have hh : (twist (χ.comp determinant) π) (scalar a) w = (ω' a : ℂ) • w := by
      change (χ (determinant (scalar a : GeneralLinear r F)) : ℂ) • π (scalar a) w =
        ((χ (a ^ r) * ω a : ℂˣ) : ℂ) • w
      rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, hact, smul_smul, Units.val_mul]
    change e.toLinearEquiv ((twist (χ.comp determinant) π) (scalar a) w) =
      τ.representation (scalar a) (e.toLinearEquiv w) at heq
    rw [← heq, hh, map_smul]
  have hit := (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mp
    ((isIrreducible_twist_iff _ _).mpr hi)
  let := (D r).topology
  have := (D r).isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := (D r).t2Space
  have := (D r).locallyCompactSpace
  have := (D r).totallyDisconnectedSpace
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace (K₀.pointwiseMul (determinantTwist H c)).Extension := borel _
  have : BorelSpace (K₀.pointwiseMul (determinantTwist H c)).Extension := ⟨rfl⟩
  obtain ⟨μ, ν, hμ, hν, hvol, ι, fi, L, ha, ξ, hir, hξ, V, S, fv, fs, X, R, A, hnrm, hb, hf⟩ := hprod
  obtain ⟨M, hM, hpow, hl⟩ := kpStarProductLift F n hζ hn hA H hH c hc ψ hψ D ε r hr μ ν hvol
    τ.representation ht hit ω' hact' hω' L ha hir ξ hξ R A hnrm hb hf
  exact kpUntwistLift F r n hn K₀ H c (D r) ε ω χ ho hχ W τ π τ.representation e M hl hM hpow

open GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The normalized product comparison input at finite completions with the Weil convention. -/
def KPCompletionStarProductsStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)),
    1 < n → ∀ r : ℕ, 1 < r →
    letI := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
    KPStarProductsAtPairing r n (kpFinitePlace_natCast_ne_zero v)
      (KTheory.hilbertNormResiduePairing (KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ v))⁻¹

/-- Reduction to normalized finite product comparisons over completions. -/
def KPCompletionStarReductionStatement : Prop :=
  KPCompletionStarProductsStatement → KPSquareIntegrableLiftExistenceStatement

set_option maxHeartbeats 2200000 in
theorem kpCompletionStarReduction : KPCompletionStarReductionStatement := by
  intro h
  apply kpCompletionLiftReduction
  intro K _ _ _ n _ hζ v hn r hr
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  let := Fintype.ofFinite (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)
  exact kpScalarPowerLiftAtPairing_of_starProducts (r := r) (n := n)
    (Nat.zero_lt_of_lt hr) (kpFinitePlace_natCast_ne_zero v)
    (KTheory.primitiveRoots_finitePlaceCompletion_nonempty hζ v) _ (Or.inr rfl) (h K n hζ v hn r hr)

end Langlands.KazhdanPatterson
