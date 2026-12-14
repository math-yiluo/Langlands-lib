import Langlands.Covering.KazhdanPatterson.KPEllipticWitness
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearSequence
import Langlands.Representation.Character.WeightedTest

/-! # Opposite elliptic character values and the exceptional quotient -/

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands BaseChange HarmonicAnalysis MeasureTheory KTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- On the regular power locus the two elliptic characters sum to zero. -/
def HasOppositeEllipticValues (n : ℕ) (π : Representation ℂ (GeneralLinear r F) W)
    (π' : Representation ℂ (GeneralLinear r F) W') (h : IsAdmissible π) (h' : IsAdmissible π') : Prop :=
  ∀ x : GeneralLinear r F, IsRegularElliptic x → IsRegularSemisimple (x ^ n) →
    kpRootSumDiscriminant x.val ≠ 0 → ∃ b, HasCharacterValue π h x b ∧ HasCharacterValue π' h' x (-b)

/-- Elliptic separation applied first to a singleton with coefficient minus one and
then to the empty family rules out cancellation between two discrete series. -/
theorem not_opposite_of_discrete [CharZero F] (hn : n ≠ 0) (hr : 0 < r)
    {π : Representation ℂ (GeneralLinear r F) W} {π' : Representation ℂ (GeneralLinear r F) W'}
    (hi : π.IsIrreducible) (hs : IsEssentiallySquareIntegrable π)
    (hi' : π'.IsIrreducible) (hs' : IsEssentiallySquareIntegrable π') :
    ¬ HasOppositeEllipticValues n π π' hs.isAdmissible hs'.isAdmissible := by
  intro hv
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  have heq (f : SchwartzBruhat (GeneralLinear r F)) (hf : IsEllipticSupported f) :
      Character.distribution μ π hs.isAdmissible f = -Character.distribution μ π' hs'.isAdmissible f := by
    change _ = (-Character.distribution μ π' hs'.isAdmissible) f
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro g hg
    have he := hf g hg
    obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hs.isAdmissible hi g he.1
    obtain ⟨b, hb⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π' hs'.isAdmissible hi' g he.1
    obtain ⟨U, hU, hgU, hu⟩ := ha μ
    obtain ⟨V, hV, hgV, hv'⟩ := hb μ
    obtain ⟨x, ⟨⟨hxU, hxV⟩, hx⟩, hp, hR⟩ := EllipticStar.exists_regular_power hn g
      (((hU.inter hV).inter (isOpen_regularElliptic F r)).mem_nhds ⟨⟨hgU, hgV⟩, he⟩)
    obtain ⟨z, h, h'⟩ := hv x hx hp hR
    have hza : z = a := (h μ).unique ⟨U, hU, hxU, hu⟩
    have hzb : -z = b := (h' μ).unique ⟨V, hV, hxV, hv'⟩
    refine ⟨a, ha μ, V, hV, hgV, fun φ hφ => ?_⟩
    rw [LinearMap.neg_apply, hv' φ hφ, ← hzb, hza, neg_mul, neg_neg]
  obtain ⟨_, ⟨e⟩⟩ := ellipticDiscreteTraceSeparation F r hr μ Unit (fun _ => W') W
    (fun _ => π') π (fun _ => hs'.isAdmissible) hs.isAdmissible (fun _ => hi') hi
    (fun _ => hs') hs (fun _ => -1)
    (fun f hf => by simpa only [Fintype.sum_unique, neg_one_mul] using heq f hf)
  obtain ⟨i, _⟩ := ellipticDiscreteTraceSeparation F r hr μ Empty (fun _ => W) W
    (fun _ => π) π (fun _ => hs.isAdmissible) hs.isAdmissible (fun _ => hi) hi
    (fun _ => hs) hs (fun _ => 1) (fun f hf => by
      have h := heq f hf
      rw [← Character.distribution_eq_of_equiv μ hs.isAdmissible hs'.isAdmissible e] at h
      simp only [Fintype.sum_empty]
      linear_combination h / 2)
  exact i.elim

theorem IsKPCharacterLift.not_discrete_of_special_quotient [CharZero F] [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hG : ∀ t u : Fin 2 → Fˣ, (K.pointwiseMul (determinantTwist H 0))
      (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ω : Fˣ →* ℂˣ) (hω : ∀ a : rootsOfUnity n F, ω a.val = 1)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0))))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (K.pointwiseMul (determinantTwist H 0)).Extension V}
    {π : Representation ℂ (GeneralLinear 2 F) W}
    (χ : Fin 2 → Fˣ →* ℂˣ) (hχo : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
    {X Z : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)} (hXZ : IsRankTwoSpecialPair χ X Z)
    (hscalar : HasScalarCharacter π scalar ω)
    (hscalar2 : HasScalarCharacter Z.representation scalar ω)
    (hl : IsKPCharacterLift hn K H 0 D ε ρ π)
    (hl2 : IsKPCharacterLift hn K H 0 D ε ρ Z.representation) :
    ¬ IsEssentiallySquareIntegrable π := by
  intro hs
  obtain ⟨⟨hX, hZ, i, p, hi, hp, hf⟩, hxs⟩ := hXZ
  let Y := SmoothRep.of (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ hχo).1
  have he : IsShortExactInEitherOrder X Y Z :=
    Or.inl ⟨i, p, hi, hp, Submodule.ext fun v => (hf v).symm⟩
  have haZ := hl2.2.2.2.2.1
  apply not_opposite_of_discrete (NeZero.ne n) (by decide : 0 < 2) hX.1 hxs hl.2.2.1 hs
  intro x hx hr hR
  obtain ⟨b, hb, hb'⟩ := EllipticStar.common_value hζ hn hA (by decide : 0 < 2)
    K H 0 hH hG ε ω hω D hscalar hscalar2 hl hl2 hs.isAdmissible haZ x hx hr hR
  obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F 2 X.representation
    hxs.isAdmissible hX.1 x hx.1
  have hv := hasCharacterValue_sub_of_exact (A := X) (B := Y) (C := Z) haZ he
    (rankTwoLinearPrincipal_elliptic_zero χ hχo hx) ha
  rw [zero_sub] at hv
  exact ⟨a, ha, (hb'.unique hv) ▸ hb⟩

end Langlands.KazhdanPatterson
