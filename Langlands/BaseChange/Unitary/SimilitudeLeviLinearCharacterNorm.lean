import Langlands.BaseChange.Unitary.SimilitudeLeviLinearSatake
import Langlands.BaseChange.Unitary.SimilitudeSplitTorusNorm

/-! # Norm pullback of characters in the leading linear Borel charts -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary

open Correspondence Unramified TwistedVanDijk

open private cyclicNorm_eq_orderedNorm from Langlands.BaseChange.Unitary.SimilitudeSplitNorm
open private cyclicNorm_val_of_diagonal from Langlands.BaseChange.Unitary.SimilitudeSplitTorusNorm
open private ambientOfBlocks_injective matrixUnit_baseChange_leviBlocks matrixUnit_norm_leviBlocks from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductNorm
open private scalarUnramified_eq_one from Langlands.BaseChange.Unitary.SimilitudeSplitSatakeEvaluation

namespace UnramifiedEtaleCoordinates.Cycle

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] {D : UnramifiedEtaleCoordinates K} {σ : D.L ≃ₐ[K] D.L}
  {l : ℕ} (A : D.Cycle σ l)

local notation "KP" => CharZeroLocalField.padicField K
local notation "LP" => A.fieldPadic

/-- Pulling an unramified character back by the norm of the étale algebra gives
the product of the degree-powered parameters on the field components. -/
theorem character_etaleNorm (z : ℂˣ) (x : D.Lˣ) :
    character KP z (Units.map (Algebra.norm K) x) =
      ∏ j, character LP (z ^ A.fieldDegree) (A.unitCoordinate j x) := by
  have hnorm : Units.map (Algebra.norm K) x =
      ∏ j, Units.map (Algebra.norm K) (A.unitCoordinate j x) := by
    apply Units.ext
    have h := Algebra.norm_eq_of_algEquiv A.coordinates x.val
    rw [Global.AdelicFunctoriality.norm_pi K] at h
    rw [Units.coe_prod]
    exact h.symm
  let : TopologicalSpace (KP).Carrier := (KP).canonicalTopologicalData.topology
  let ψ : Kˣ →* ℂˣ := (character KP z).toMonoidHom
  change ψ (Units.map (Algebra.norm K) x) = _
  rw [hnorm, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  let y : (LP).Carrierˣ := A.unitCoordinate j x
  let : Algebra (KP).Carrier (LP).Carrier := A.fieldAlgebra
  let : IsScalarTower (Padic (CharZeroLocalField.residueChar K)) (KP).Carrier (LP).Carrier :=
    A.isScalarTower_fieldPadic
  let : FiniteDimensional (KP).Carrier (LP).Carrier :=
    inferInstanceAs (FiniteDimensional K (D.B A.index))
  change character KP z (LocalClassField.normUnits (KP).Carrier (LP).Carrier y) =
    character LP (z ^ A.fieldDegree) y
  have ho := LocalClassField.ord_normUnits_of_unramified KP LP
    (KP).canonicalTopologicalData (LP).canonicalTopologicalData A.fieldPadic_unramified.symm y
  have hdegree : Module.finrank (KP).Carrier (LP).Carrier = A.fieldDegree := A.cyclic.2.1
  simp only [character_apply, ho, hdegree, zpow_mul, zpow_natCast]

end UnramifiedEtaleCoordinates.Cycle

private theorem determinant_singletonLevi_eq_entry {S : Type*} [CommRing S] {k : ℕ}
    (m : (BlockShape.singletons k).Levi S) (a : Fin k) :
    (determinant (m a)).val = (BlockShape.singletons k).leviEmbedding S m a a := by
  change Matrix.det (m a).val = (BlockShape.singletons k).leviEmbedding S m a a
  rw [Matrix.det_fin_one]
  have ha : (BlockShape.singletons k).index a (0 : Fin 1) = a :=
    BlockShape.singletons_index a 0
  exact ((BlockShape.singletons k).leviEmbedding_apply_same S m a (0 : Fin 1) (0 : Fin 1)).symm.trans
    (congrArg (fun b => (BlockShape.singletons k).leviEmbedding S m b b) ha)

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum F n)
  (hE : IsField E.base.M) (i : E.base.unitary.W)

local notation "K" => E.base.unitary.B i
local notation "KP" => CharZeroLocalField.padicField K
local notation "D" => E.coefficientCoordinates hE i
local notation "σ" => E.coefficientGenerator hE i
local notation "A" => E.coefficientCycle hE i
local notation "LP" => (A).fieldPadic
local notation "J" => Fin ((A).lengthPred + 1)
local notation "R" => (D).B (A).index
local notation "ρ" => E.coefficientFieldEquiv hE i
local notation "hρ" => E.continuous_coefficientFieldEquiv hE i
local notation "hρ'" => E.continuous_coefficientFieldEquiv_symm hE i
local notation "c" => (A).coordinates.toRingEquiv
local notation "hc" => (A).continuous_coordinates
local notation "hc'" => E.continuous_coefficientCycleRingEquiv_symm hE i

variable (r : ℕ)

local notation "k" => r + 1
local notation "B" => BlockShape.singletons k

set_option maxHeartbeats 1500000 in
/-- The torus norm on a leading block raises each field parameter to the cycle field degree. -/
theorem linearBlockCharacter_eq_of_orderedNorm (z : Fin k → ℂˣ)
    (t : E.base.diagonalBlock k) (s : E.upper.diagonalBlock k)
    (h : E.linearBlockExtend k t.val = orderedNorm (E.linearBlockAction k) E.degree s.val) :
    E.linearBlockBaseCharacter hE i r z t =
      E.linearBlockCycleCharacter hE i r (fun a => z a ^ (A).fieldDegree) s := by
  let t₀ := linearDiagonalRingEquiv k ρ hρ hρ' t
  let s' : (B).leviSubgroup (D).L := s
  let t₁ := ((B).leviEquivContinuous (D).L).symm s'
  let tj := linearDiagonalEquivPi k c hc hc' s'
  have h₀ (a : Fin k) : (determinant (t₀ a)).val = ρ (t.val a a) := by
    have he : (B).leviEmbedding K t₀ = E.linearBlockBaseEquiv hE i k t.val :=
      linearDiagonalRingEquiv_embedding k ρ hρ hρ' t
    exact (determinant_singletonLevi_eq_entry t₀ a).trans (congrArg (fun g : GeneralLinear k K => g a a) he)
  have ht₁ : (B).leviEmbedding (D).L t₁ = s'.val :=
    congrArg Subtype.val (((B).leviEquivContinuous (D).L).apply_symm_apply s')
  have h₁ (a : Fin k) : (determinant (t₁ a)).val = s'.val a a :=
    (determinant_singletonLevi_eq_entry t₁ a).trans
      (congrArg (fun g : GeneralLinear k (D).L => g a a) ht₁)
  have hcyc : E.linearBlockExtend k t.val = cyclicNorm σ E.degree s'.val :=
    h.trans (cyclicNorm_eq_orderedNorm σ k E.degree s'.val).symm
  have hs : s'.val.val.IsDiag := (E.upper.mem_diagonalBlock_iff s.val).mp s.property
  have hdet (a : Fin k) : determinant (t₀ a) =
      Units.map (Algebra.norm K) (determinant (t₁ a)) := by
    let : Nontrivial (D).L := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h (A).index)⟩⟩
    apply Units.ext
    apply (algebraMap K (D).L).injective
    change algebraMap K (D).L (determinant (t₀ a)).val =
      algebraMap K (D).L (Algebra.norm K (determinant (t₁ a)).val)
    rw [h₀, h₁, ← (E.coefficientGenerator_cyclic hE i).prod_powers_eq_algebraMap_norm]
    have hmap : algebraMap K (D).L (ρ (t.val a a)) = E.coefficientExtend (t.val a a) :=
      (E.algebraMap_coefficientCoordinates hE i _).trans
        (congrArg E.coefficientExtend ((ρ).symm_apply_apply _))
    have hentry := congrArg (fun g : GeneralLinear k (D).L => g a a) hcyc
    have hdiag : (cyclicNorm σ E.degree s'.val) a a =
        ∏ j ∈ Finset.range E.degree, ((σ) ^ j) (s'.val a a) := by
      rw [cyclicNorm_val_of_diagonal σ s'.val hs, Matrix.diagonal_apply_eq]
    exact hmap.trans (hentry.trans hdiag)
  have hj (j : J) (a : Fin k) : (A).unitCoordinate j (determinant (t₁ a)) = determinant (tj j a) := by
    apply Units.ext
    have he : (B).leviEmbedding R (tj j) = generalLinearEquivPi k c hc hc' s'.val j :=
      linearDiagonalEquivPi_embedding k c hc hc' s' j
    change c (determinant (t₁ a)).val j = (determinant (tj j a)).val
    rw [h₁, determinant_singletonLevi_eq_entry, he]
    rfl
  let m₀ : (borelShape r).Levi (KP).Carrier := t₀
  let mj : J → (borelShape r).Levi (LP).Carrier := tj
  change linearBorelCharacter KP z m₀ = _
  rw [E.linearBlockCycleCharacter_apply]
  change linearBorelCharacter KP z m₀ = ∏ j, linearBorelCharacter LP (fun a => z a ^ (A).fieldDegree) (mj j)
  simp only [linearBorelCharacter_apply]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  calc
    _ = character KP (z a) (Units.map (Algebra.norm K) (determinant (t₁ a))) :=
      congrArg (character KP (z a)) (hdet a)
    _ = ∏ j, character LP (z a ^ (A).fieldDegree) ((A).unitCoordinate j (determinant (t₁ a))) :=
      (A).character_etaleNorm (z a) (determinant (t₁ a))
    _ = _ := Finset.prod_congr rfl fun j _ => congrArg (character LP (z a ^ (A).fieldDegree)) (hj j a)

set_option maxHeartbeats 900000 in
/-- The base leading-block character is trivial at the integral diagonal level. -/
theorem linearBlockBaseCharacter_eq_one (z : Fin k → ℂˣ) (t : E.base.diagonalBlock k)
    (ht : t.val ∈ (E.base.linearBlockLevel k).subgroup) :
    E.linearBlockBaseCharacter hE i r z t = 1 := by
  let t₀ := linearDiagonalRingEquiv k ρ hρ hρ' t
  have he : (B).leviEmbedding K t₀ = E.linearBlockBaseEquiv hE i k t.val :=
    linearDiagonalRingEquiv_embedding k ρ hρ hρ' t
  have hK : (B).leviEmbedding K t₀ ∈ TwistedVanDijk.integralGL K k := by
    rw [he]
    exact (E.linearBlockBaseEquiv_mem_level hE i k t.val).mpr ht
  let m : (borelShape r).Levi (KP).Carrier := t₀
  change linearBorelCharacter KP z m = 1
  rw [linearBorelCharacter_apply]
  refine Finset.prod_eq_one fun a _ => ?_
  let g : GeneralLinear 1 K := t₀ a
  have hg : g ∈ TwistedVanDijk.integralGL K 1 :=
    (leviEmbedding_mem_integralGL_iff B t₀).mp hK a
  have hentries := (GeneralLinearGroup.mem_integralSubgroup
    (Fin 1) (ValuativeRel.valuation K).integer g).mp hg
  have hunit := (Submonoid.mem_units_iff
    (ValuativeRel.valuation K).integer.toSubmonoid (determinant g)).mpr (by
      rw [← map_inv]
      constructor
      · change g.val.det ∈ (ValuativeRel.valuation K).integer
        rw [Matrix.det_fin_one]
        exact hentries.1 0 0
      · change (g⁻¹).val.det ∈ (ValuativeRel.valuation K).integer
        rw [Matrix.det_fin_one]
        exact hentries.2 0 0)
  exact scalarUnramified_eq_one (z a) (determinant g) hunit

variable [NeZero n]

/-- In the linear block coordinates the torus norm is the ordered norm on each block. -/
theorem leviBlocks_torusNorm (C : BlockShape n) (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = C) (hPL : ∀ w, (E.upperLeviShape P).blocks w = C)
    (s : E.upper.T) (a : Fin C.length) :
    let t₀ : E.base.standardLevi P := ⟨(E.torusNorm s).val, E.base.torus_le_standardLevi P (E.torusNorm s).property⟩
    let t₁ : E.upper.standardLevi (E.upperLeviShape P) :=
      ⟨s.val, E.upper.torus_le_standardLevi (E.upperLeviShape P) s.property⟩
    E.linearBlockExtend (C.size a) (E.base.leviBlocks C P hP t₀ a) =
      orderedNorm (E.linearBlockAction (C.size a)) E.degree
        (E.upper.leviBlocks C (E.upperLeviShape P) hPL t₁ a) := by
  intro t₀ t₁
  have h := congrArg E.upper.matrixUnit (E.baseChange_torusNorm s)
  change E.upper.matrixUnit (E.baseChange t₀.val) = E.upper.matrixUnit (E.norm t₁.val) at h
  rw [matrixUnit_baseChange_leviBlocks E C P hP t₀, matrixUnit_norm_leviBlocks E C P hPL t₁] at h
  exact congrFun (ambientOfBlocks_injective E.upper C h) a

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
