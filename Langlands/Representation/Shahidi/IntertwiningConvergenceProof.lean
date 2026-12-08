import Langlands.Representation.Shahidi.IntertwiningStatements
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank
import Langlands.Global.Factors.GLPoleRegionTransport
import Langlands.Representation.Smooth.Schur.Proof

/-!
# Convergence of Shahidi's p-adic intertwining integral

Shahidi (1984), page 72: for irreducible admissible `π₁`, `π₂`, the integral (0.1)
`∫_{U'} f(w_{m,n} u' g) du'` converges on all of `I(s, π₁ ⊗ π₂)` when `Re s` is large.
The proof specializes the convergence of the standard intertwining integrals of block
inductions of `GL_N` (Waldspurger 2003, Théorème IV.1.1) to the two-block shape and the
transposition of the blocks. See the paired Markdown.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.SmoothWeakIntegral

open MeasureTheory

universe uG uH uV uW uX

variable {G : Type uG} {H : Type uH} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {X : Type uX} [MeasurableSpace X] {μ : Measure X}

/-- Weak integration is preserved by a linear map that intertwines `ρ` with `σ ∘ φ` on an
open subgroup, for a continuous homomorphism `φ`: every smooth functional of `σ` pulls back
to a smooth functional of `ρ`. -/
theorem HasIntegral.map_of_openSubgroup {ρ : Representation ℂ H V}
    {σ : Representation ℂ G W} {f : X → V} {v : V} (hf : HasIntegral ρ μ f v)
    (φ : H →* G) (hφ : Continuous φ) (A : V →ₗ[ℂ] W) (H₀ : OpenSubgroup H)
    (hA : ∀ h ∈ H₀, ∀ x, A (ρ h x) = σ (φ h) (A x)) :
    HasIntegral σ μ (fun x => A (f x)) (A v) := by
  intro ℓ
  obtain ⟨K, hK⟩ := ℓ.property
  let ℓ' : SmoothDual ρ := ⟨ℓ.val ∘ₗ A, H₀ ⊓ K.comap φ hφ, by
    change ∀ h : (H₀ ⊓ K.comap φ hφ : OpenSubgroup H),
      ρ.dual (h : H) (ℓ.val ∘ₗ A) = ℓ.val ∘ₗ A
    intro h
    have hK' : σ.dual (φ (h : H)) ℓ.val = ℓ.val := hK ⟨φ (h : H), h.property.2⟩
    ext x
    change ℓ.val (A (ρ (h : H)⁻¹ x)) = ℓ.val (A x)
    rw [hA _ (H₀.inv_mem h.property.1) x, map_inv]
    exact LinearMap.congr_fun hK' (A x)⟩
  exact hf ℓ'

end Langlands.HarmonicAnalysis.SmoothWeakIntegral

namespace Langlands.PadicField.TopologicalData

open Langlands.Shahidi GeneralLinear MeasureTheory HarmonicAnalysis SmoothWeakIntegral
  RankinSelberg NormalizedIntertwining

universe uF uV

set_option maxHeartbeats 1000000 in
/-- Shahidi (1984), page 72: the intertwining integral (0.1) converges on all of
`I(s, π₁ ⊗ π₂)` for `Re s` large, for every additive Haar measure. -/
theorem shahidiIntertwiningConvergence {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ShahidiIntertwiningConvergenceStatement.{uF, uV} T hm hn := by
  obtain rfl := T.eq_canonicalTopologicalData
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro ν V₁ V₂ _ _ _ _ π₁ π₂ ha₁ hs₁ ha₂ hs₂
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let : IsTopologicalRing F.Carrier := NormalizedIntertwining.isTopologicalRing T
  let := T.secondCountableTopology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  let A₀ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier) := SmoothRep.of π₁ ha₁.1
  let A₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier) := SmoothRep.of π₂ ha₂.1
  let B := Shahidi.twoBlocks m (n + 1) hm hn
  let π : Blocks.{uF, uV} T B := Classification.twoBlockFactors hm hn A₀ A₁
  have hirr₁ : π₁.IsIrreducible := (Representation.irreducible_iff_isSimpleModule_asModule π₁).2 hs₁
  have hirr₂ : π₂.IsIrreducible := (Representation.irreducible_iff_isSimpleModule_asModule π₂).2 hs₂
  have hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible := by
    intro i
    fin_cases i
    · exact ⟨hirr₁, ha₁⟩
    · exact ⟨hirr₂, ha₂⟩
  obtain ⟨P, c, hc⟩ := Unnormalized.exists_unnormalizedPresentation_positive (F := F)
    (m := m + n) (B := B) (σ := Equiv.swap 0 1) (π := π) (μF := ν.measure) hπ
  obtain ⟨ω₀, hω₀⟩ : ∃ ω : F.Carrierˣ →* ℂˣ,
      Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω := by
    obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter π₁ ha₁ hirr₁
    exact ⟨χ.comp GeneralLinear.scalarToCenter, fun z w => hχ (GeneralLinear.scalarToCenter z) w⟩
  obtain ⟨ω₁, hω₁⟩ : ∃ ω : F.Carrierˣ →* ℂˣ,
      Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω := by
    obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter π₂ ha₂ hirr₂
    exact ⟨χ.comp GeneralLinear.scalarToCenter, fun z w => hχ (GeneralLinear.scalarToCenter z) w⟩
  let ω : Fin 2 → (F.Carrierˣ →* ℂˣ) := ![ω₀, ω₁]
  have hω : ∀ k, Classification.HasScalarCharacter (π k).representation GeneralLinear.scalar
      (ω k) := by
    intro k
    fin_cases k
    · exact hω₀
    · exact hω₁
  refine ⟨c, fun z hz => eq_top_iff.mpr fun f _ => ?_⟩
  let s := balancedTwoBlockParameter z
  have hs : ∀ ij ∈ permutationInversions B.length (Equiv.swap 0 1), c < (s ij.1 - s ij.2).re := by
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ij
    have hab : a < b := hlt
    have ha2 : a < 2 := ha
    have hb2 : b < 2 := hb
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 1 := by omega
    change c < (z / 2 - -(z / 2)).re
    rwa [sub_neg_eq_add, add_halves]
  obtain ⟨-, hint⟩ := hc s hs
  let e := balancedShahidiSourceEquiv T hm hn A₀ A₁ z
  let E := balancedShahidiSourceTensorEquiv T hm hn A₀ A₁ z
  obtain ⟨f', rfl⟩ := EquivLike.surjective e f
  -- The embedded Levi and the open subgroup on which both twists are trivial.
  let φ : B.leviSubgroup F.Carrier →* B.Levi F.Carrier :=
    (B.leviEquivContinuous F.Carrier).symm.toMulEquiv.toMonoidHom
  have hφ : Continuous φ := (B.leviEquivContinuous F.Carrier).symm.continuous
  let K : ∀ i, OpenSubgroup (GeneralLinear (B.size i) F.Carrier) := fun i =>
    { toSubgroup := (T.determinantComplexPower (B.size i) (s i)).ker
      isOpen' := T.isOpen_ker_determinantComplexPower (B.size i) (s i) }
  let ψ : ∀ i, B.leviSubgroup F.Carrier →* GeneralLinear (B.size i) F.Carrier := fun i =>
    (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) F.Carrier) i).comp φ
  have hψ : ∀ i, Continuous (ψ i) := fun i => (continuous_apply i).comp hφ
  let H₀ : OpenSubgroup (B.leviSubgroup F.Carrier) :=
    (K 0).comap (ψ 0) (hψ 0) ⊓ (K 1).comap (ψ 1) (hψ 1)
  have hχ : ∀ h ∈ H₀, ∀ i, T.determinantComplexPower (B.size i) (s i) (φ h i) = 1 := by
    intro h hh i
    obtain ⟨h0, h1⟩ := OpenSubgroup.mem_inf.mp hh
    fin_cases i
    · exact MonoidHom.mem_ker.mp (OpenSubgroup.mem_comap.mp h0)
    · exact MonoidHom.mem_ker.mp (OpenSubgroup.mem_comap.mp h1)
  apply (mem_convergenceDomain hm hn π₁ π₂ _ _).mpr
  refine mem_intertwiningDomain.mpr ⟨fun g => E (((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ •
    (tensorReindex (T := T) (B := B) π (Equiv.swap 0 1)).symm
      (inducedEval (T := T) (B := permutedShape B (Equiv.swap 0 1))
        (π := permutedBlocks (Equiv.swap 0 1) π) (s := permutedParameter (Equiv.swap 0 1) s)
        (P.value s f') g)), fun g => ?_⟩
  have hi := intertwiningIntegral_twoBlocks hm hn ν inferInstance π hω s hint f' g
  refine HasIntegral.map_of_openSubgroup hi φ hφ E.toLinearMap H₀ ?_
  intro h hh x
  have hlin : E.toLinearMap ∘ₗ (embeddedInducing T B π s).representation h =
      pairRepresentation hm hn π₁ π₂ (φ h) ∘ₗ E.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change E (FiniteTensor.external
        (fun i => (NormalizedIntertwining.twistedBlocks T B π s i).representation) (φ h)
        (PiTensorProduct.tprod ℂ v)) =
      pairRepresentation hm hn π₁ π₂ (φ h) (E (PiTensorProduct.tprod ℂ v))
    rw [FiniteTensor.external_tprod]
    have htw : (fun i =>
        (NormalizedIntertwining.twistedBlocks T B π s i).representation (φ h i) (v i)) =
        fun i => (π i).representation (φ h i) (v i) := by
      funext i
      change ((T.determinantComplexPower (B.size i) (s i) (φ h i) : ℂˣ) : ℂ) •
        (π i).representation (φ h i) (v i) = _
      rw [hχ h hh i, Units.val_one, one_smul]
    rw [htw]
    refine (balancedShahidiSourceTensorEquiv_tprod T hm hn A₀ A₁ z
      (fun i => (π i).representation (φ h i) (v i))).trans ?_
    refine Eq.trans ?_ (congrArg (pairRepresentation hm hn π₁ π₂ (φ h))
      (balancedShahidiSourceTensorEquiv_tprod T hm hn A₀ A₁ z v)).symm
    exact (Shahidi.blockTensor_pairTensor hm hn π₁ π₂ (φ h) (v 0) (v 1)).symm
  exact LinearMap.congr_fun hlin x

end Langlands.PadicField.TopologicalData
