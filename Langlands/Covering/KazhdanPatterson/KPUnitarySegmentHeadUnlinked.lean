import Langlands.Covering.KazhdanPatterson.KPSegmentCentralNorm
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordUniqueness
import Langlands.Covering.KazhdanPatterson.KPSegmentExtremalTruncation
import Langlands.Covering.KazhdanPatterson.CoverParabolicCentralCharacter

/-! # Segment heads with unitary central characters have weakly unlinked segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => fun s : ℕ =>
  CentralTwoCocycle.pointwiseMul (K s) (_root_.Langlands.KazhdanPatterson.determinantTwist H c)
local notation "𝒢" s:max =>
  CentralTwoCocycle.pointwiseMul (K s) (_root_.Langlands.KazhdanPatterson.determinantTwist H c)
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

namespace KPCuspidalSegment

/-- The scalar norm of the weak class at the integer coordinate `x` on the cuspidal line of `Δ`. -/
theorem scalarNorm_weakClassAt (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (a : Fˣ) (x : ℤ) :
    (Δ.weakClassAt x).scalarNorm a =
      ‖scalarPowerClassValue (G) D n a (baseClass Δ)‖ *
        ((absF) (a : F) ^ (n * Δ.val.rank)) ^ (Δ.val.exponent * (x : ℝ)) := by
  rw [KPCuspidalSegment.weakClassAt, scalarNorm_memberWeakClass, norm_memberScalarValue]
  simp only [Nat.cast_zero, add_zero]
  rfl

end KPCuspidalSegment

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem projection_scalarPowerLift_eq_pow {r : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (a : Fˣ) :
    projection σ (scalarPowerLift σ n a) = scalar a ^ n := by
  rw [projection_scalarPowerLift, map_pow]

private theorem rpow_combine {q : ℝ} (hq : 0 < q) (r m : ℕ) (e x t : ℝ) :
    q ^ (-(r : ℝ) * (m : ℝ) * t) * (q ^ (m * r)) ^ (e * x) =
      q ^ ((m : ℝ) * (r : ℝ) * (e * x - t)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1
  push_cast
  ring

/-- A unitary central character is also one for the twist by `|det ∘ p| ^ 0`. -/
def unitaryCentralCharacterTwistZero {M : Type*} [Group M] [TopologicalSpace M] {r : ℕ}
    (p : M →* GeneralLinear r F) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ M V} (cu : UnitaryCentralCharacter ρ) :
    UnitaryCentralCharacter (Langlands.twist (kpRealPowerCharacter p 0) ρ) where
  character := cu.character
  isOpen_ker := cu.isOpen_ker
  norm_eq_one := cu.norm_eq_one
  acts z v := by
    change ((kpRealPowerCharacter p 0 z.val : ℂˣ) : ℂ) • ρ z.val v = _
    rw [coe_kpRealPowerCharacter, Real.rpow_zero, Complex.ofReal_one, one_smul]
    exact cu.acts z v

set_option maxHeartbeats 50000 in
/-- An irreducible genuine representation of a cover of `GL_r(F)`, `r > 0`, becomes unitary on
the centre after a real determinant twist. -/
theorem exists_unitaryCentralCharacter_realPowerTwist {r : ℕ}
    (ξ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (T : LocalSplitData (projection ξ)) (hr : 0 < r) (hn' : (n : F) ≠ 0)
    (ρ : KPGenuineSmoothRep.{u, u} ξ T.topology ε)
    (hirr : letI := T.topology; ρ.obj.IsIrreducible) :
    letI := T.topology
    ∃ t : ℝ, Nonempty (UnitaryCentralCharacter (Langlands.twist
      (kpRealPowerCharacter (projection ξ) t) ρ.obj.representation)) := by
  let : TopologicalSpace ξ.Extension := T.topology
  let : IsTopologicalGroup ξ.Extension := T.isTopologicalGroup
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover ξ T ρ.obj hirr
  let : ρ.obj.representation.IsIrreducible := hirr
  let : Nontrivial ρ.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ ξ.Extension) ρ.obj.representation.asModule
  have hχopen := SmoothRep.HasCentralCharacter.isOpen_ker (π := ρ.obj) hχ
  exact exists_kpRealPowerCharacter_unitaryCentralCharacter ξ T hr
    hn' ρ.obj.representation χ hχopen hχ

omit [NeZero n] in
set_option maxHeartbeats 50000 in
/-- If an irreducible genuine representation `V` of the cover of `GL_r(F)` becomes unitary on
the centre after the real determinant twist with exponent `t`, its scalar at the lift of
`a ^ n I` has norm `|a| ^ (-r · n · t)`. -/
theorem norm_scalarPowerClassValue_of_unitaryTwist (hA' : ∀ a : rootsOfUnity n F, a ^ n = 1)
    {r : ℕ} (V : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (hirr : letI := (D r).topology; V.obj.IsIrreducible) (t : ℝ)
    (cbase : letI := (D r).topology
      UnitaryCentralCharacter (Langlands.twist
        (kpRealPowerCharacter (projection (𝒢 r)) t) V.obj.representation))
    (a : Fˣ) :
    letI := (D r).topology
    ‖scalarPowerClassValue (G) D n a ⟨r, V.obj.isoClass⟩‖ =
      (absF) (a : F) ^ (-(r : ℝ) * (n : ℝ) * t) := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : Representation.IsIrreducible V.obj.representation := hirr
  let : Nontrivial V.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (𝒢 r).Extension) V.obj.representation.asModule
  obtain ⟨lam, hlam, hact⟩ := exists_scalar_norm_of_unitary_realPowerTwist (𝒢 r)
    (D r) V.obj.representation t cbase n
    ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center _ n hA' a⟩
    (projection_scalarPowerLift_eq_pow _ a)
  rw [scalarPowerClassValue_eq (G) D n r a V.obj lam hact, hlam]

omit [NeZero n] in
set_option maxHeartbeats 50000 in
/-- A segment head with a unitary central character is centred: the real determinant exponent
that makes the central character of the base unitary is the mean exponent of the segment. -/
theorem IsKPSegmentHead.averageExponent_eq_of_unitary
    {Δ : KPSegment.{u, u, u} (fun s => 𝒢 s) D ε}
    {ω : Subgroup.center (𝒢 Δ.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (𝒢 Δ.degree) (D Δ.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L)
    (hu : letI := (D Δ.degree).topology
      Nonempty (UnitaryCentralCharacter L.obj.representation))
    (t : ℝ)
    (cbase : letI := (D Δ.rank).topology
      UnitaryCentralCharacter (Langlands.twist
        (kpRealPowerCharacter (projection (𝒢 Δ.rank)) t) Δ.base.obj.representation)) :
    Δ.averageExponent = t := by
  let : TopologicalSpace (𝒢 Δ.degree).Extension := (D Δ.degree).topology
  obtain ⟨cu⟩ := hu
  have h := IsKPSegmentHead.unitary_twist_exponent_eq hn hA K H c D ε hL t 0 cbase
    (unitaryCentralCharacterTwistZero (projection (𝒢 Δ.degree)) cu)
  linarith

namespace KPCuspidalSegment

set_option maxHeartbeats 500000 in
/-- If a head of `Δ` has a unitary central character, the scalar norm of the weak class at the
coordinate `x` is `|a| ^ (n · rank · (exponent · x - mean exponent))`. -/
theorem scalarNorm_weakClassAt_of_unitaryHead (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L)
    (hu : letI := (D Δ.val.degree).topology
      Nonempty (UnitaryCentralCharacter L.obj.representation))
    (a : Fˣ) (x : ℤ) :
    (Δ.weakClassAt x).scalarNorm a =
      (absF) (a : F) ^ ((n : ℝ) * (Δ.val.rank : ℝ) *
        (Δ.val.exponent * (x : ℝ) - Δ.val.averageExponent)) := by
  obtain ⟨t, ⟨cbase⟩⟩ := exists_unitaryCentralCharacter_realPowerTwist (ε := ε)
    (𝒢 Δ.val.rank) (D Δ.val.rank) Δ.val.rank_pos hn Δ.val.base Δ.property.1.1
  have hmean := IsKPSegmentHead.averageExponent_eq_of_unitary (Δ := Δ.val) hL hu t cbase
  have hbase : ‖scalarPowerClassValue (G) D n a (baseClass Δ)‖ =
      (absF) (a : F) ^ (-(Δ.val.rank : ℝ) * (n : ℝ) * t) :=
    norm_scalarPowerClassValue_of_unitaryTwist (D := D) (ε := ε) (r := Δ.val.rank) hA Δ.val.base Δ.property.1.1 t cbase a
  have hpos : 0 < (absF) (a : F) := (absF).pos_iff.mpr a.ne_zero
  rw [scalarNorm_weakClassAt, hbase, hmean]
  exact rpow_combine hpos Δ.val.rank n Δ.val.exponent (x : ℝ) t

set_option maxHeartbeats 100000 in
/-- Two cuspidal segments whose heads have unitary central characters are not weakly linked.
On the aligned cuspidal line, unitarity forces the two intervals to have the same midpoint. -/
theorem not_isWeaklyLinked_of_unitaryHeads
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ωΔ : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {LΔ : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    (hΔ : IsKPSegmentHead hn hA K H c D ε Δ.val ωΔ LΔ)
    (huΔ : letI := (D Δ.val.degree).topology
      Nonempty (UnitaryCentralCharacter LΔ.obj.representation))
    {ωΓ : Subgroup.center (𝒢 Γ.val.degree).Extension →* ℂˣ}
    {LΓ : KPGenuineSmoothRep.{u, u} (𝒢 Γ.val.degree) (D Γ.val.degree).topology ε}
    (hΓ : IsKPSegmentHead hn hA K H c D ε Γ.val ωΓ LΓ)
    (huΓ : letI := (D Γ.val.degree).topology
      Nonempty (UnitaryCentralCharacter LΓ.obj.representation)) :
    ¬ Δ.IsWeaklyLinked Γ := by
  intro hlink
  obtain ⟨k, hcls, -, -, hn₁, hn₂⟩ := (Δ.isWeaklyLinked_iff_exists_offset hUnique Γ).mp hlink
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hpos : 0 < (absF) (a : F) := (absF).pos_iff.mpr a.ne_zero
  have key : ∀ y : ℤ, (n : ℝ) * (Γ.val.rank : ℝ) *
      (Γ.val.exponent * (y : ℝ) - Γ.val.averageExponent) =
      (n : ℝ) * (Δ.val.rank : ℝ) *
        (Δ.val.exponent * ((y + k : ℤ) : ℝ) - Δ.val.averageExponent) := by
    intro y
    have h := congrArg (KPWeakClass.scalarNorm a) (hcls y)
    rw [scalarNorm_weakClassAt_of_unitaryHead Γ hΓ huΓ,
      scalarNorm_weakClassAt_of_unitaryHead Δ hΔ huΔ] at h
    exact (Real.rpow_right_inj hpos ha.ne).mp h
  have k0 := key 0
  have k1 := key 1
  simp only [KPSegment.averageExponent, Int.cast_zero, Int.cast_one, zero_add, Int.cast_add]
    at k0 k1
  have hP : (n : ℝ) * (Γ.val.rank : ℝ) * Γ.val.exponent =
      (n : ℝ) * (Δ.val.rank : ℝ) * Δ.val.exponent := by
    linear_combination k1 - k0
  have hPpos : 0 < (n : ℝ) * (Δ.val.rank : ℝ) * Δ.val.exponent := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hr0 : (0 : ℝ) < Δ.val.rank := by exact_mod_cast Δ.val.rank_pos
    exact mul_pos (mul_pos hn0 hr0) Δ.property.2.1
  have hmid : (n : ℝ) * (Δ.val.rank : ℝ) * Δ.val.exponent *
      (2 * ((Γ.val.start : ℝ) + k) + (Γ.val.length : ℝ) -
        (2 * (Δ.val.start : ℝ) + (Δ.val.length : ℝ))) = 0 := by
    linear_combination (-2) * k0 - (2 * (Γ.val.start : ℝ) + (Γ.val.length : ℝ) - 1) * hP
  have hmidZ : 2 * (Γ.val.start + k) + (Γ.val.length : ℤ) =
      2 * Δ.val.start + (Δ.val.length : ℤ) := by
    have h := (mul_eq_zero.mp hmid).resolve_left hPpos.ne'
    have h' : 2 * ((Γ.val.start : ℝ) + k) + (Γ.val.length : ℝ) =
        2 * (Δ.val.start : ℝ) + (Δ.val.length : ℝ) := by linarith
    exact_mod_cast h'
  omega

end KPCuspidalSegment

end Langlands.KazhdanPatterson
