import Langlands.Covering.KazhdanPatterson.KPFixedCentreSplitNonvanishing
import Langlands.Covering.KazhdanPatterson.KPContractingJacquetCharacterProof
import Langlands.Covering.KazhdanPatterson.KPJacquetLinearValues
import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.Group.GL.DiagonalLevi
import Langlands.LocalField.PadicResidueNormalization

/-! # The covered Borel Jacquet quotient of a lift to a spherical representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Unramified BaseChange
open Correspondence JacquetLanglands Conductor KTheory Filter
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
  heckeGeneralLinearT2 LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharZero E] {n : ℕ} [NeZero n] {r : ℕ}
  {hn : (n : E) ≠ 0} {K : CentralTwoCocycle (GeneralLinear (r + 1) E) (rootsOfUnity n E)}
  {H : Eˣ →* Eˣ →* rootsOfUnity n E} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n E)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear (r + 1) E) W}

local notation "B" => singletons (r + 1)
local notation "σ" => K.pointwiseMul (determinantTwist H c)

/-- The covered representation has nonzero coinvariants for the split
unipotent radical of the standard Borel. -/
abbrev HasKPNonzeroBorelJacquet (hn : (n : E) ≠ 0)
    (τ : CentralTwoCocycle (GeneralLinear (r + 1) E) (rootsOfUnity n E))
    (D : LocalSplitData (projection τ)) (ρ : Representation ℂ τ.Extension V) : Prop :=
    letI := D.topology
    Nontrivial (Jacquet.Coinvariants ρ (kpParabolicTriple τ D hn B).U)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 3200000 in
/-- Nonvanishing far along the split star ray forces a nonzero covered
Borel Jacquet quotient by contracting character comparison. -/
theorem IsKPCharacterLift.borel_nontrivial_of_frequently_star
    (h : IsKPCharacterLift hn K H c D ε πt π) (d : Fin (r + 1) → Eˣ)
    (hd : StrictMono (fun i => LocalField.residueNormalizedAbsoluteValue E ((d ^ n) i : E)))
    (hf : HasKPFrequentStarValues hn K H c D πt d) :
    HasKPNonzeroBorelJacquet hn σ D πt := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let C := kpParabolicTriple σ D hn B
  have : LocallyCompactSpace (leviPreimage B σ) := C.closed_M.locallyCompactSpace
  have hπ := h.2.2.2.choose
  let L : KPGenuineSmoothRep.{0, 0} σ D.topology ε := ⟨SmoothRep.of πt hπ.1, h.2.1⟩
  have hx (i : Fin (B).length) : IsRegularSemisimple ((1 : (B).Levi E) i) := by
    change IsRegularSemisimple (1 : GeneralLinear 1 E)
    rw [← map_one (diagonalUnits (m := 1) (F := E)), kp_isRegularSemisimple_diagonalUnits_iff]
    exact fun _ _ _ => Subsingleton.elim _ _
  have hc := (kpContractingJacquetCharacter E (r+1) B (Nat.succ_pos r) (d ^ n) hd 1 hx).1
    n hn σ D ε L hπ
  obtain ⟨j, ⟨ht, a, ha, hne⟩, hj⟩ := (hf.and_eventually hc).exists
  let z : (B).Levi E := fun i => scalar ((d ^ n) i)
  let y := kpTwistedStarMap hn K H c (diagonalUnits (d ^ j))
  have hp : projection σ y = (B).leviEmbedding E (z ^ j * 1) := by
    rw [mul_one, map_pow, show (B).leviEmbedding E z = diagonalUnits (d ^ n) from ?_]
    · unfold y
      rw [projection_kpTwistedStarMap, map_pow, map_pow, pow_right_comm]
    · change (B).blockScalar E (d ^ n) = diagonalUnits (d ^ n)
      apply Units.ext
      ext i k
      rw [singletons_blockScalar_apply, diagonalUnits_val, Matrix.diagonal_apply]
  let m : leviPreimage B σ := ⟨y, z ^ j * 1, hp.symm⟩
  obtain ⟨hJ, hval⟩ := hj m hp a ha
  let J := (kpNormalizedJacquet σ D hn ε B).obj L
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  have : Subsingleton (Jacquet.Coinvariants πt C.U) := hsub
  have : Subsingleton J.obj := by
    let φ := Jacquet.Localization.trivialEquiv πt C.U C.M C.normalizes
    exact φ.toLinearEquiv.injective.subsingleton
  obtain ⟨_, hz⟩ := kpLinearValues_zero J.obj
  have hzero := hval.unique (hz m)
  exact hne ((mul_eq_zero.mp hzero).resolve_left (Units.ne_zero _))

variable {p : ℕ} [Fact p.Prime] (F : PadicField p)
local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 2000000 in
/-- A lift to an ordinary spherical model has nontrivial coinvariants
by the split upper radical, without assuming sphericity on the cover. -/
theorem IsKPCharacterLift.borel_nontrivial_of_spherical
    (e : F.Carrier ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
    (h : IsKPCharacterLift hn K H c D ε πt π) (hζ : (primitiveRoots n E).Nonempty)
    (hA : ∀ a : rootsOfUnity n E, a ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin (r+1) → Eˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    {A : AutomorphicObject F r.succPNat}
    (hs : fixedVectors A.obj.representation (sphericalSubgroup F r) ≠ ⊥)
    (φ : Representation.Equiv (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) A.obj.representation) :
    HasKPNonzeroBorelJacquet hn σ D πt := by
  let := D.topology
  let b := Units.map e.toMonoidHom (T).uniformizerUnit
  let d : Fin (r+1) → Eˣ := fun i => b ^ (-(i.val : ℤ))
  have ho : StrictAnti (fun i => (T).ord (e.symm (d i : E))) := by
    have heq (i) : (T).ord (e.symm (d i : E)) = -(i.val : ℤ) := by
      change (T).ord (e.symm ((b ^ (-(i.val : ℤ)) : Eˣ) : E)) = _
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
      change (T).ord (e.symm (e (T).uniformizerUnit.val) ^ _) = _
      rw [e.symm_apply_apply, (T).ord_zpow, (T).uniformizerUnit_val, (T).ord_uniformizer, mul_one]
    intro i j hij
    simp only [heq]
    exact neg_lt_neg (Int.ofNat_lt.mpr hij)
  have hb : LocalField.residueNormalizedAbsoluteValue E (b : E) < 1 := by
    change LocalField.residueNormalizedAbsoluteValue E (e (T).uniformizerUnit.val) < 1
    rw [residueNormalizedAbsoluteValue_ringEquiv e he he', (T).residueNormalizedAbsoluteValue_eq_normalizedAbs,
      (T).uniformizerUnit_val, (T).normalizedAbs_uniformizer, zpow_neg, zpow_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (T).residueCardinality_gt_one)
  have hpos : 1 < LocalField.residueNormalizedAbsoluteValue E ((b⁻¹ : Eˣ) : E) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (one_lt_inv₀ ((LocalField.residueNormalizedAbsoluteValue E).pos b.ne_zero)).mpr hb
  refine h.borel_nontrivial_of_frequently_star d ?_
    (h.frequently_star_ne_zero F e he he' hζ hA hH hK hs φ d ho)
  intro i j hij
  simp only [Pi.pow_apply, d, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    map_pow, ← pow_mul]
  exact pow_lt_pow_right₀ hpos (Nat.mul_lt_mul_of_pos_right hij (NeZero.pos n))

end Langlands.KazhdanPatterson
