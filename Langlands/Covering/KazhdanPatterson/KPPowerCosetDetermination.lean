import Langlands.Covering.KazhdanPatterson.SphericalCornerDetermination
import Langlands.Covering.KazhdanPatterson.CenterExponent
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest

/-! # Determination of genuine spherical representations by power diagonals -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection sectionMap)
open MeasureTheory Hecke.HeckeAlgebra.Corner

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)

local notation "Z" => Subgroup.center σ.Extension
local notation "ι" => Subgroup.subtype (Subgroup.center σ.Extension)

include hζ hH hσ hgcd hA hn in
/-- The coprimality condition on the rank and twist makes the coefficient
subgroup and the scalar powers generate the entire centre. -/
theorem kpCenter_eq_inl_mul_scalarPower (z : Z) :
    ∃ a : Fˣ, z.val = inl σ z.val.left * scalarPowerLift σ n a := by
  obtain ⟨ξ, hξ⟩ := id hζ
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hξ
  have hu : IsPrimitiveRoot (Units.mk0 ξ (hp.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hp
  have he : scalarCenterExponent n (r + 1) c = n := by
    unfold scalarCenterExponent
    rw [show ((r + 1 : ℕ) : ℤ) - 1 + 2 * ((r + 1 : ℕ) : ℤ) * c =
      ((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1 by ring, hgcd, Nat.div_one]
  obtain ⟨a, ha⟩ := (cover_mem_center_iff_scalarCenterExponent σ H c hσ (Nat.succ_pos _)
    (hilbertNormResiduePairing_skew hζ hH) n (NeZero.pos n) hn hA
    (hilbertNormResiduePairing_radical hζ hH) hu z.val).mp z.property
  rw [he] at ha
  exact ⟨a, by rw [scalarPowerLift, ← ha, inl_mul_sectionMap]⟩

section Values

variable [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension] (μ : Measure σ.Extension) [μ.IsHaarMeasure]
  (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension))

/-- The ordinary compact corner character on the section of a power diagonal. -/
def kpPowerCosetValue (α : Hecke.HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ)
    (a : Fin (r + 1) → Fˣ) : ℂ :=
  α (doubleCoset K hK μ (sectionMap σ (diagonalUnits (a ^ n))))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem kpPowerCosetValue_const (α : Hecke.HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ)
    {χ : Z →* ℂˣ} (hχ : HasSphericalCentralCharacter μ K hK ι χ α) (a : Fˣ) :
    kpPowerCosetValue μ K hK α (fun _ => a) =
      (χ ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩ : ℂ) := by
  unfold kpPowerCosetValue
  rw [show (fun _ : Fin (r + 1) => a) ^ n = fun _ => a ^ n from rfl, diagonalUnits_const_eq_scalar]
  exact hχ ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩

include hζ hH hσ hgcd hA hn in
theorem centralCharacter_eq_of_kpPowerCosetValue
    {α β : Hecke.HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ} {χ ψ : Z →* ℂˣ}
    (hχ : HasSphericalCentralCharacter μ K hK ι χ α)
    (hψ : HasSphericalCentralCharacter μ K hK ι ψ β)
    (hε : ∀ a, χ ⟨inl σ a, σ.inl_mem_center a⟩ = ψ ⟨inl σ a, σ.inl_mem_center a⟩)
    (he : ∀ a, kpPowerCosetValue μ K hK α (fun _ => a) = kpPowerCosetValue μ K hK β (fun _ => a)) :
    χ = ψ := by
  ext1 z
  obtain ⟨a, ha⟩ := kpCenter_eq_inl_mul_scalarPower (hn := hn) hζ hA H c hH hσ hgcd z
  let x : Z := ⟨inl σ z.val.left, σ.inl_mem_center _⟩
  let y : Z := ⟨scalarPowerLift σ n a, scalarPowerLift_mem_center σ n hA a⟩
  have hy : χ y = ψ y := Units.ext ((kpPowerCosetValue_const hA μ K hK α hχ a).symm.trans
    ((he a).trans (kpPowerCosetValue_const hA μ K hK β hψ a)))
  have hx : χ x = ψ x := hε _
  rw [show z = x * y from Subtype.ext ha, map_mul, map_mul, hx, hy]

end Values

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ σ.Extension V) (τ : Representation ℂ σ.Extension W)

include hζ hH hσ hgcd hA hn1 in
/-- Equality of the power-diagonal scalars of two genuine spherical
representations for the same faithful coefficient character implies equivalence. -/
theorem equiv_of_kpPowerCosetValue :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ) (hb : IsAdmissible τ),
    ρ.IsIrreducible → τ.IsIrreducible →
    (∀ a v, ρ (inl σ a) v = (ε.val a : ℂ) • v) →
    (∀ a v, τ (inl σ a) v = (ε.val a : ℂ) • v) →
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ (da : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1)
      (db : Module.finrank ℂ (fixedVectors τ D.lift.range) = 1),
    (∀ a, kpPowerCosetValue μ K hK (kpSphericalCornerCharacter μ ρ ha K hK da) a =
      kpPowerCosetValue μ K hK (kpSphericalCornerCharacter μ τ hb K hK db) a) →
    Nonempty (ρ.Equiv τ) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ ha hb hi hj hρ hτ K hK da db he
  obtain ⟨χ, _, hχ⟩ := (admissibleSchur_centralCharacter ρ ha hi).exists
  obtain ⟨ψ, _, hψ⟩ := (admissibleSchur_centralCharacter τ hb hj).exists
  have : Nontrivial (fixedVectors ρ D.lift.range) := Module.nontrivial_of_finrank_eq_succ da
  have : Nontrivial (fixedVectors τ D.lift.range) := Module.nontrivial_of_finrank_eq_succ db
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ D.lift.range)
  obtain ⟨y, hy⟩ := exists_ne (0 : fixedVectors τ D.lift.range)
  have hx' : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y : W) ≠ 0 := fun h => hy (Subtype.ext h)
  have hε (a) : χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hx' ((hχ _ x).symm.trans (hρ a x)))
  have hε' (a) : ψ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hy' ((hψ _ y).symm.trans (hτ a y)))
  have hu (z : Z) (hz : z.val ∈ D.lift.range) : χ z = 1 := by
    apply Units.ext
    apply smul_left_injective ℂ hx'
    exact (hχ z x).symm.trans ((show ρ z.val x = x from x.property ⟨_, hz⟩).trans
      (one_smul ℂ (x : V)).symm)
  have ht := kpSphericalPositiveTransfer hD hζ hn1 hA H c hH hσ ε χ
    (kpScalarPowerCharacter σ hA hσ χ) hε hu (fun _ => rfl)
  have hz : ∀ z g, Commute (ι z) g := fun z g => (Subgroup.mem_center_iff.mp z.property g).symm
  have heq : χ = ψ := centralCharacter_eq_of_kpPowerCosetValue (hn := hn) hζ hA H c hH hσ hgcd μ K hK
    (kpSphericalCornerCharacter_central μ K hK hz ρ ha da hχ)
    (kpSphericalCornerCharacter_central μ K hK hz τ hb db hψ)
    (fun a => (hε a).trans (hε' a).symm) (fun a => he (fun _ => a))
  subst ψ
  exact equiv_of_sphericalCorner_eq μ K hK hz ρ ha da τ hb db
    (fun a : Fin (r + 1) → Fˣ => sectionMap σ (diagonalUnits (a ^ n)))
    (fun a => kpDiagonalHalfModulus F (a ^ n)) ht.2.2.1 hi hj hχ hψ he

end Langlands.KazhdanPatterson
