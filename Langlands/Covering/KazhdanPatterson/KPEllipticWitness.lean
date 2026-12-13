import Langlands.Covering.KazhdanPatterson.KPCharacterLiftLinearUniquenessProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearPrincipal

/-! # Elliptic character values distinguishing discrete and induced lifts -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands BaseChange HarmonicAnalysis MeasureTheory KTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- A nonzero elliptic character value at an element suitable for elliptic lift comparison. -/
def HasKPEllipticWitness {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ} (n : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsAdmissible π) : Prop :=
  ∃ x : GeneralLinear r F, IsRegularElliptic x ∧ IsRegularSemisimple (x ^ n) ∧
    kpRootSumDiscriminant x.val ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ HasCharacterValue π hπ x a

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Elliptic trace separation against the empty family and density of the power locus. -/
theorem hasKPEllipticWitness_of_discrete [CharZero F] (hn : n ≠ 0) (hr : 0 < r)
    {π : Representation ℂ (GeneralLinear r F) W} (hi : π.IsIrreducible)
    (hs : IsEssentiallySquareIntegrable π) : HasKPEllipticWitness n π hs.isAdmissible := by
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear r F) := Measure.haar
  by_contra h
  have hz (f : SchwartzBruhat (GeneralLinear r F)) (hf : IsEllipticSupported f) :
      Character.distribution μ π hs.isAdmissible f = (0 : Distribution (GeneralLinear r F)) f := by
    apply eq_of_hasLocalValue_of_support μ _ _ f
    intro g hg
    have he := hf g hg
    obtain ⟨a, ha⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hs.isAdmissible hi g he.1
    obtain ⟨U, hU, hgU, hu⟩ := ha μ
    obtain ⟨x, ⟨hxU, hx⟩, hp, hR⟩ := EllipticStar.exists_regular_power hn g
      ((hU.inter (isOpen_regularElliptic F r)).mem_nhds ⟨hgU, he⟩)
    obtain ⟨b, hb⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r π hs.isAdmissible hi x hx.1
    have hba : b = a := (hb μ).unique ⟨U, hU, hxU, hu⟩
    have hb0 : b = 0 := Classical.byContradiction fun hne => h ⟨x, hx, hp, hR, b, hne, hb⟩
    refine ⟨a, ha μ, Set.univ, isOpen_univ, Set.mem_univ _, fun φ _ => ?_⟩
    rw [← hba, hb0, zero_mul]
    rfl
  obtain ⟨i, _⟩ := ellipticDiscreteTraceSeparation F r hr μ Empty (fun _ => W) W
    (fun _ => π) π (fun _ => hs.isAdmissible) hs.isAdmissible (fun _ => hi) hi
    (fun _ => hs) hs (fun _ => 1) (fun f hf => by simpa using hz f hf)
  exact i.elim

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The irreducible characteristic polynomial condition excludes a split conjugacy class. -/
theorem rankTwo_elliptic_nonsplit {x : GeneralLinear 2 F} (hx : IsRegularElliptic x) :
    ¬ ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g := by
  rintro ⟨g, d, rfl⟩
  have hi := hx.2
  rw [BaseChange.charpoly_conj, diagonalUnits_val, Matrix.charpoly_diagonal, Fin.prod_univ_two] at hi
  exact (hi.isUnit_or_isUnit rfl).elim (Polynomial.not_isUnit_X_sub_C _) (Polynomial.not_isUnit_X_sub_C _)

/-- Every elliptic character value of a smooth ordinary rank-two principal series is zero. -/
theorem rankTwoLinearPrincipal_elliptic_zero (χ : Fin 2 → Fˣ →* ℂˣ)
    (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ)) {x : GeneralLinear 2 F} (hx : IsRegularElliptic x) :
    HasCharacterValue (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ ho) x 0 := by
  obtain ⟨b, hb, _, hs⟩ := rankTwoLinearPrincipal_character χ ho
  have hz : b x = 0 := Classical.byContradiction fun hne => rankTwo_elliptic_nonsplit hx (hs x hne)
  exact hz ▸ hb x hx.1

/-- A genuine representation lifting to a principal series cannot also lift to a discrete
series of the same scalar character trivial on the roots of unity. -/
theorem IsKPCharacterLift.not_discrete_of_rankTwoLinearPrincipal [CharZero F] [NeZero n]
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
    (hscalar : HasScalarCharacter π scalar ω)
    (hscalar2 : HasScalarCharacter (rankTwoLinearPrincipal χ) scalar ω)
    (hl : IsKPCharacterLift hn K H 0 D ε ρ π)
    (hl2 : IsKPCharacterLift hn K H 0 D ε ρ (rankTwoLinearPrincipal χ)) :
    ¬ IsEssentiallySquareIntegrable π := by
  intro hs
  obtain ⟨x, hx, hp, hR, a, ha, hv⟩ := hasKPEllipticWitness_of_discrete
    (NeZero.ne n) (by decide : 0 < 2) hl.2.2.1 hs
  obtain ⟨b, hb, hb2⟩ := EllipticStar.common_value hζ hn hA (by decide : 0 < 2)
    K H 0 hH hG ε ω hω D hscalar hscalar2 hl hl2 hs.isAdmissible
    (rankTwoLinearPrincipal_admissible χ hχo) x hx hp hR
  exact ha ((hv.unique hb).trans (hb2.unique (rankTwoLinearPrincipal_elliptic_zero χ hχo hx)))

end Langlands.KazhdanPatterson
