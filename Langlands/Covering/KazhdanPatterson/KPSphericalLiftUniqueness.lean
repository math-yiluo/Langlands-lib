import Langlands.Covering.KazhdanPatterson.KPSphericalChamberSpectrum
import Langlands.Covering.KazhdanPatterson.KPSplitPowerFiber
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre
import Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.JacquetLanglands.LocalGroupChange

/-! # Uniqueness of the spherical spectrum of a KP character lift -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa JacquetLanglands Correspondence Unramified KTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} [NeZero n] {r : ℕ}

/-- Total Weyl discriminant weight of the split power fibre, counting all
coordinatewise root-of-unity twists. -/
def kpSplitDiscriminantSum (n : ℕ) (d : Fin r → Eˣ) : ℝ :=
  ∑ᶠ z : Fin r → rootsOfUnity n E,
    kpWeylDiscriminantFactor (diagonalUnits (fun i => (z i).val * d i))

theorem kpSplitDiscriminantSum_pos (d : Fin r → Eˣ) (hd : Function.Injective (d ^ n)) :
    0 < kpSplitDiscriminantSum n d := by
  classical
  let := Fintype.ofFinite (rootsOfUnity n E)
  rw [kpSplitDiscriminantSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun z _ => kpWeylDiscriminantFactor_pos ?_) Finset.univ_nonempty
  apply (kp_isRegularSemisimple_diagonalUnits_iff _).mpr
  have hz : Function.Injective ((fun i => (z i).val * d i) ^ n) := by
    rw [kpSplitRoot_pow]
    exact hd
  intro i j hij
  exact hz (congrArg (· ^ n) hij)

section Split

variable {hn : (n : E) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r E) (rootsOfUnity n E)}
  {H : Eˣ →* Eˣ →* rootsOfUnity n E} {c : ℤ}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n E)}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
  {π : Representation ℂ (GeneralLinear r E) W}

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private theorem IsKPCharacterLift.split_constant
    (h : IsKPCharacterLift hn K H c D ε πt π) (hζ : (primitiveRoots n E).Nonempty)
    (hA : ∀ a : rootsOfUnity n E, a ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin r → Eˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (d : Fin r → Eˣ) (hd : Function.Injective (d ^ n)) (b₀ : ℂ)
    (hb₀ : ∀ (hπ : IsAdmissible π) (t : Fin r → Eˣ), t ^ n = d ^ n →
      ∀ b, HasCharacterValue π hπ (diagonalUnits t) b → b = b₀) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∃ (ht : IsAdmissible πt) (a : ℂ),
      HasCharacterValue πt ht (kpTwistedStarMap hn K H c (diagonalUnits d)) a ∧
      (kpWeylDiscriminantFactor (diagonalUnits d ^ n) : ℂ) * a =
        ((kpCharacterLiftConstant E r n c)⁻¹ : ℂ) * ((kpSplitDiscriminantSum n d : ℂ) * b₀) := by
  classical
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨_, _, _, ht, hπ, hv⟩ := h
  have hreg : IsRegularSemisimple (diagonalUnits d ^ n) := by
    rw [← map_pow, kp_isRegularSemisimple_diagonalUnits_iff]
    exact hd
  obtain ⟨a, b, ha, hb, he⟩ := hv _ hreg
  refine ⟨ht, a, ha, he.trans ?_⟩
  congr 1
  rw [kpSplit_finsum_star hn hζ hA K H c hH hK ε d hd
    (fun t => (kpWeylDiscriminantFactor t : ℂ) * b t)]
  let := Fintype.ofFinite (rootsOfUnity n E)
  rw [kpSplitDiscriminantSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  have heq := kpSplitRoot_pow d z
  rw [hb₀ hπ _ heq _ (hb _ (by rw [← map_pow, heq, map_pow]))]

end Split

section Spectrum

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField p) (e : F.Carrier ≃+* E)
  (he : Continuous e) (he' : Continuous e.symm)

local notation "T" => F.canonicalTopologicalData

private theorem ord_eq_of_pow {a b : F.Carrierˣ} (hab : a ^ n = b ^ n) :
    (T).ord (a : F.Carrier) = (T).ord (b : F.Carrier) := by
  have hh := congrArg (fun x => ((T).ordUnits x).toAdd) hab
  simp only [map_pow, Int.toAdd_pow] at hh
  exact mul_right_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n) hh

include he he' in
set_option maxHeartbeats 1200000 in
private theorem spherical_value_of_power
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear (r + 1) E) W}
    {A : AutomorphicObject F r.succPNat}
    (hA : fixedVectors A.obj.representation (sphericalSubgroup F r) ≠ ⊥)
    (φ : Representation.Equiv (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) A.obj.representation)
    {ν : Fin (r + 1) → ℤ} (hν : StrictAnti ν) (d : Fin (r + 1) → Eˣ)
    (hd : ∀ i, (T).ord (e.symm (d i : E)) = ν i)
    (hπ : IsAdmissible π) (t : Fin (r + 1) → Eˣ) (ht : t ^ n = d ^ n)
    (b : ℂ) (hb : HasCharacterValue π hπ (diagonalUnits t) b) :
    b = kpSphericalChamberTrace F A.obj.representation ν := by
  let u := Units.mapEquiv e.toMulEquiv
  let a := fun i => u.symm (t i)
  have ha (i) : (T).ord (a i : F.Carrier) = ν i := by
    refine (ord_eq_of_pow F (n := n) (a := a i) (b := u.symm (d i)) ?_).trans (hd i)
    unfold a
    rw [← map_pow u.symm, ← map_pow u.symm]
    exact congrArg u.symm (congrFun ht i)
  let g : GeneralLinear (r + 1) F.Carrier ≃ₜ* GeneralLinear (r + 1) E :=
    BaseChange.generalLinearRingEquiv e he he'
  have hg : g (diagonalUnits a) = diagonalUnits t := by
    refine (generalLinearRingEquiv_diagonalUnits e a).trans ?_
    exact congrArg diagonalUnits (funext fun i => u.apply_symm_apply (t i))
  rw [← hg] at hb
  have hc := HasCharacterValue.comp_equiv g hb
  apply kp_spherical_character F A.property.2 A.property.1 hA a ν hν ha
  exact (hasCharacterValue_iff_of_equivariant (π.comp g.toMonoidHom)
    (isAdmissible_comp_continuousMulEquiv π g hπ) A.obj.representation A.property.2
    φ.toLinearEquiv (fun x v => Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap x v) _ _).mp hc

include he he' in
set_option maxHeartbeats 1800000 in
/-- Spherical linear targets of a common KP lift have equal Satake parameters.
The linear targets may be presented in a different, continuously isomorphic
local field model from the one defining the cover. -/
theorem IsKPCharacterLift.spherical_spectrum_eq [CharZero E]
    {hn : (n : E) ≠ 0} {K : CentralTwoCocycle (GeneralLinear (r + 1) E) (rootsOfUnity n E)}
    {H : Eˣ →* Eˣ →* rootsOfUnity n E} {c : ℤ}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n E)}
    {V W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W']
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear (r + 1) E) W}
    {π' : Representation ℂ (GeneralLinear (r + 1) E) W'}
    (h : IsKPCharacterLift hn K H c D ε πt π) (h' : IsKPCharacterLift hn K H c D ε πt π')
    (hζ : (primitiveRoots n E).Nonempty) (hA : ∀ a : rootsOfUnity n E, a ^ n = 1)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin (r + 1) → Eˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    {A : AutomorphicObject F r.succPNat} {A' : AutomorphicObject F r.succPNat}
    {s s' : Eigenvalues (r + 1)} (hs : HasSphericalSpectrum F A s)
    (hs' : HasSphericalSpectrum F A' s')
    (φ : Representation.Equiv (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) A.obj.representation)
    (φ' : Representation.Equiv (π'.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) A'.obj.representation) :
    s = s' := by
  refine kp_spherical_spectrum_eq_of_chamberTrace F hs hs' ?_
  intro ν hν
  let d := fun i => Units.map e.toMonoidHom ((T).uniformizerUnit ^ ν i)
  have hd (i) : (T).ord (e.symm (d i : E)) = ν i := by
    change (T).ord (e.symm (e (((T).uniformizerUnit ^ ν i : F.Carrierˣ) : F.Carrier))) = _
    rw [e.symm_apply_apply, Units.val_zpow_eq_zpow_val, (T).ord_zpow, (T).uniformizerUnit_val,
      (T).ord_uniformizer, mul_one]
  have hinj : Function.Injective (d ^ n) := by
    intro i j hij
    apply hν.injective
    rw [← hd, ← hd]
    let u := (Units.mapEquiv e.toMulEquiv).symm
    apply ord_eq_of_pow F (a := u (d i)) (b := u (d j)) (n := n)
    rw [← map_pow u, ← map_pow u]
    exact congrArg u hij
  obtain ⟨_, _, hfix, _⟩ := hs
  obtain ⟨_, _, hfix', _⟩ := hs'
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨_, a, ha, heq⟩ := h.split_constant hζ hA hH hK d hinj _
    (spherical_value_of_power F e he he' hfix φ hν d hd (n := n))
  obtain ⟨_, a', ha', heq'⟩ := h'.split_constant hζ hA hH hK d hinj _
    (spherical_value_of_power F e he he' hfix' φ' hν d hd (n := n))
  rw [ha.unique ha'] at heq
  have hc : (kpCharacterLiftConstant E (r+1) n c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos E (r+1) n c).ne'
  have hw : (kpSplitDiscriminantSum n d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kpSplitDiscriminantSum_pos d hinj).ne'
  exact mul_left_cancel₀ hw (mul_left_cancel₀ (inv_ne_zero hc) (heq.symm.trans heq'))

end Spectrum

end Langlands.KazhdanPatterson
