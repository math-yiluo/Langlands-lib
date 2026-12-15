import Langlands.Covering.KazhdanPatterson.KPLatticeTrace
import Langlands.Covering.KazhdanPatterson.KPRegularCellTrace
import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization

/-! # The normalized lattice action on regular cell Jacquet modules -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField Hecke.TestFunction HarmonicAnalysis MeasureTheory
open Multiplicative
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NNReal
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ
set_option quotPrecheck false in
local notation "N" => (B).unipotentSubgroup F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpCell_strict {ϖ : Fˣ} (hϖ : v (ϖ : F) < 1) (w : StrictWeight (r+1)) :
    StrictMono (fun i => v (uniformizerDiagonal ϖ w.val i : F)) := by
  intro i j hij
  simp only [uniformizerDiagonal, Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact zpow_right_strictAnti₀ (valuation_pos v ϖ) hϖ (w.property hij)

/-- The diagonal homomorphism valued in the center of the linear Levi. -/
def kpCellTorus : (Fin (r + 1) → Fˣ) →* Subgroup.center ((B).leviSubgroup F) where
  toFun := kpCellDiagonal
  map_one' := Subtype.ext (Subtype.ext (map_one diagonalUnits))
  map_mul' x y := Subtype.ext (Subtype.ext (map_mul diagonalUnits x y))

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- The power lift restricted to diagonal tuples in odd degree. -/
def kpCoveredCellTorus (ho : Odd n) : (Fin (r+1) → Fˣ) →* Subgroup.center (leviPreimage B σ) := by
  have hm (x y : T) : kpCoveredCellDiagonal σ (x * y) =
      kpCoveredCellDiagonal σ x * kpCoveredCellDiagonal σ y := by
    apply Subtype.ext
    apply Subtype.ext
    change kpNthPowerLift σ n (diagonalUnits (x * y)) = _
    rw [map_mul]
    exact kpNthPowerLift_mul_of_odd σ ho (fun u => Subtype.ext u.property)
      ((Commute.all x y).map diagonalUnits)
  exact ⟨⟨kpCoveredCellDiagonal σ, mul_left_cancel (by rw [mul_one, ← hm, one_mul])⟩, hm⟩

section Lattice

variable {H : Type} [Group H] (π : Representation ℂ H V) {U M : Subgroup H}
  (hM : M ≤ Subgroup.normalizer U) (K : Subgroup H)
  (t : (Fin (r + 1) → Fˣ) →* Subgroup.center M) (d : ℕ) (ϖ : Fˣ)

private def scale : Multiplicative (Fin (r+1) → ℤ) →* ℂ where
  toFun w := (((kpDiagonalHalfModulus F (uniformizerDiagonal ϖ w.toAdd ^ d))⁻¹ : ℝ) : ℂ)
  map_one' := by
    have he : uniformizerDiagonal ϖ (1 : Multiplicative (Fin (r+1) → ℤ)).toAdd = 1 :=
      funext fun i => zpow_zero _
    rw [he, one_pow, kpDiagonalHalfModulus_eq_sqrt_leviModulus, map_one, map_one]
    simp
  map_mul' x y := by
    have he : uniformizerDiagonal ϖ (x * y).toAdd =
        uniformizerDiagonal ϖ x.toAdd * uniformizerDiagonal ϖ y.toAdd := funext fun i => zpow_add _ _ _
    simp only [he, mul_pow, kpDiagonalHalfModulus_eq_sqrt_leviModulus, map_mul, Units.val_mul,
      NNReal.sqrt_mul, NNReal.coe_mul, mul_inv, Complex.ofReal_mul]

private def torusAction : Multiplicative (Fin (r+1) → ℤ) →*
    Module.End ℂ (fixedVectors (action π U M hM) (K.comap M.subtype)) where
  toFun w := elementaryJacquetAction π U M hM K (t (uniformizerDiagonal ϖ w.toAdd))
  map_one' := by
    have he : uniformizerDiagonal ϖ (1 : Multiplicative (Fin (r+1) → ℤ)).toAdd = 1 :=
      funext fun i => zpow_zero _
    rw [he, map_one]
    ext x
    change action π U M hM 1 x.val = x.val
    rw [map_one, Module.End.one_apply]
  map_mul' x y := by
    have he : uniformizerDiagonal ϖ (x * y).toAdd =
        uniformizerDiagonal ϖ x.toAdd * uniformizerDiagonal ϖ y.toAdd := funext fun i => zpow_add _ _ _
    rw [he, map_mul]
    ext a
    exact DFunLike.congr_fun (map_mul (action π U M hM) (t (uniformizerDiagonal ϖ x.toAdd)).val
      (t (uniformizerDiagonal ϖ y.toAdd)).val) a.val

/-- The lattice acts through a central torus and the inverse half modulus
of its projected diagonal. The projection of the tuple is its `d`-th power. -/
def kpCellLattice : Multiplicative (Fin (r+1) → ℤ) →*
    Module.End ℂ (fixedVectors (action π U M hM) (K.comap M.subtype)) where
  toFun w := scale d ϖ w • torusAction π hM K t ϖ w
  map_one' := by rw [map_one, one_smul, map_one]
  map_mul' x y := by rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem kpCellLattice_trace (w : Fin (r+1) → ℤ) :
    LinearMap.trace ℂ _ (kpCellLattice π hM K t d ϖ (ofAdd w)) =
      kpNormalizedCellTrace (uniformizerDiagonal ϖ w ^ d)
        (elementaryJacquetAction π U M hM K (t (uniformizerDiagonal ϖ w))) := by
  change LinearMap.trace ℂ _ (scale d ϖ (ofAdd w) • torusAction π hM K t ϖ (ofAdd w)) = _
  rw [map_smul, smul_eq_mul]
  rfl

end Lattice

variable {ϖ : Fˣ}

private def slope (r : ℕ) : StrictWeight (r+1) :=
  ⟨fun i => -(i.val : ℤ), fun _ _ h => neg_lt_neg (Int.ofNat_lt.mpr (Fin.lt_def.mp h))⟩

/-- The diagonal-reduction exponents of the linear Jacquet module. -/
def kpCellExponents (hϖ : v (ϖ : F) < 1) (π : Representation ℂ G V) (hπ : IsAdmissible π) :
    Multiset (Fin (r + 1) → ℂˣ) := by
  have := finiteDimensional_fixedVectors_action_of_iwahoriContraction π hπ.1
    ((B).isCompact_leviCongruenceOpenSubgroup F)
    (kpRegularCell_contraction (kpCell_strict hϖ (slope r)))
    ((B).leviSubgroup_le_normalizer_unipotentSubgroup F) (hπ.2 I)
  exact kpLatticeExponents (kpCellLattice π
    ((B).leviSubgroup_le_normalizer_unipotentSubgroup F) (I).toSubgroup kpCellTorus 1 ϖ)

theorem kpRegularCell_expansion [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hϖ : v (ϖ : F) < 1) (π : Representation ℂ G V) (hπ : IsAdmissible π) (w : StrictWeight (r+1)) :
    Character.distribution μ π hπ (kpRegularCellTest (uniformizerDiagonal ϖ w.val)) =
      (μ.real (I : Set G) : ℂ) *
        ((kpCellExponents hϖ π hπ).map (fun z => tupleWeightCharacter z (ofAdd w.val))).sum := by
  have hs := kpCell_strict hϖ w
  have := finiteDimensional_fixedVectors_action_of_iwahoriContraction π hπ.1
    ((B).isCompact_leviCongruenceOpenSubgroup F) (kpRegularCell_contraction hs)
    ((B).leviSubgroup_le_normalizer_unipotentSubgroup F) (hπ.2 I)
  rw [kpRegularCell_trace μ π hπ hs, mul_assoc, ← kpNormalizedCellTrace_eq hs]
  unfold kpCellExponents
  rw [← trace_eq_kpLatticeExponents, kpCellLattice_trace, pow_one]
  rfl

/-- Exponents for the genuine side use the central power lift of the uniformizer
in each coordinate, with the half modulus evaluated after projection. -/
def kpCoveredCellExponents (hn : (n : F) ≠ 0) (ho : Odd n)
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    (hϖ : v (ϖ : F) < 1) (π : Representation ℂ σ.Extension V) :
    letI := D.topology
    ∀ (_ : IsAdmissible π), Multiset (Fin (r + 1) → ℂˣ) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro hπ
  have hf := finiteDimensional_fixedVectors_action_of_iwahoriContraction π hπ.1
    (D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F))
    (kpCoveredRegularCell_contraction σ D hn hD hnp (kpCell_strict hϖ (slope r)))
    (kpParabolicTriple σ D hn B).normalizes (hπ.2 (D.liftOpenSubgroup I))
  refine @kpLatticeExponents _ _ _ _ (kpCellLattice π (kpParabolicTriple σ D hn B).normalizes
    (D.liftSubgroup I) (kpCoveredCellTorus σ ho) n ϖ) ?_
  exact hf

set_option maxHeartbeats 1500000 in
theorem kpProjectedRegularCell_expansion [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (ho : Odd n) (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    (hϖ : v (ϖ : F) < 1) (ε : rootsOfUnity n F →* ℂˣ) (π : Representation ℂ σ.Extension V)
    (hε : ∀ z x, π (inl σ z) x = (ε z : ℂ) • x) (w : StrictWeight (r+1)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hπ : IsAdmissible π),
    Character.distribution μ π hπ (kpProjectedRegularCellTest σ D ε (uniformizerDiagonal ϖ w.val)) =
      (Fintype.card (rootsOfUnity n F) : ℂ) * (μ.real (D.liftSubgroup I : Set σ.Extension) : ℂ) *
        ((kpCoveredCellExponents σ D hn ho hD hnp hϖ π hπ).map
          (fun z => tupleWeightCharacter z (ofAdd w.val))).sum := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hπ
  have hs := kpCell_strict hϖ w
  have hp : StrictMono (fun i => v (((uniformizerDiagonal ϖ w.val) ^ n) i : F)) := by
    intro i j hij
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_left₀ (hs hij) zero_le ho.pos.ne'
  rw [kpProjectedRegularCell_trace σ D hn hD hnp ε π hε hs μ hπ, mul_assoc (μ.real _ : ℂ),
    ← kpNormalizedCellTrace_eq hp, mul_assoc]
  dsimp only [kpCoveredCellExponents]
  erw [← trace_eq_kpLatticeExponents, kpCellLattice_trace]
  rfl

end Langlands.KazhdanPatterson
