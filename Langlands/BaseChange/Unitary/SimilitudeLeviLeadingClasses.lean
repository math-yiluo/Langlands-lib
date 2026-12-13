import Langlands.BaseChange.Unitary.SimilitudeLeviLinearCharacterNorm
import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalFibre
import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

/-! # Leading classes of a regular similitude Levi fibre -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open Langlands.GeneralLinear Langlands.Shimura Langlands.TraceFormula
open private cyclicNorm_eq_orderedNorm from Langlands.BaseChange.Unitary.SimilitudeSplitNorm
open private leviOrdinaryFibre leviTwistedFibre from
  Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W) {k : ℕ}

local notation "K" => E.base.unitary.B w
local notation "D" => E.coefficientCoordinates hE w
local notation "σ" => E.coefficientGenerator hE w

/-- Coefficient extension on a block in the field chart. -/
theorem baseChange_linearBlockBaseEquiv (x : GeneralLinear k E.base.M) :
    Langlands.BaseChange.baseChange K (D).L k (E.linearBlockBaseEquiv hE w k x) =
      E.linearBlockExtend k x := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  exact (E.algebraMap_coefficientCoordinates hE w _).trans
    (congrArg E.coefficientExtend ((E.coefficientFieldEquiv hE w).symm_apply_apply (x a b)))

/-- The block norm condition is association for the cyclic coefficient algebra. -/
theorem linearBlock_norm_iff (x : GeneralLinear k E.base.M) (y : GeneralLinear k E.upper.M) :
    IsConj (E.linearBlockExtend k x) (orderedNorm (E.linearBlockAction k) E.degree y) ↔
      IsNormAssociated σ E.degree y (E.linearBlockBaseEquiv hE w k x) := by
  unfold IsNormAssociated
  rw [E.baseChange_linearBlockBaseEquiv, cyclicNorm_eq_orderedNorm, isConj_iff]
  change (∃ g : GeneralLinear k E.upper.M, g * E.linearBlockExtend k x * g⁻¹ =
    orderedNorm (E.linearBlockAction k) E.degree y) ↔ _
  apply exists_congr
  intro g
  change _ ↔ g⁻¹ * orderedNorm (E.linearBlockAction k) E.degree y * g = E.linearBlockExtend k x
  rw [mul_inv_eq_iff_eq_mul, mul_assoc (g⁻¹), inv_mul_eq_iff_eq_mul, eq_comm]

variable (B : BlockShape n)
local notation "H₀" => ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.base.M
local notation "H₁" => ∀ j : LeadingBlock B, GeneralLinear (B.size j.val) E.upper.M

/-- The twist restricted to the leading linear blocks. -/
abbrev leadingTwist : (H₁) →* (H₁) :=
  piTwist (fun j : LeadingBlock B => (E.linearBlockAction (B.size j.val)).toMonoidHom)

/-- The leading part of the twisted fibre, independent of the last block. -/
def leadingNormFibre (x : H₀) : Set (H₁) :=
  {y | ∀ j : LeadingBlock B, IsConj (E.linearBlockExtend (B.size j.val) (x j))
    (orderedNorm (E.linearBlockAction (B.size j.val)) E.degree (y j))}

include hE w in
/-- Any two points in the leading norm fibre are twisted conjugate. -/
theorem leadingNormFibre_single (x : H₀) (y : H₁) (hy : y ∈ E.leadingNormFibre B x)
    (z : H₁) (hz : z ∈ E.leadingNormFibre B x) : IsTwistedConjugate ⊤ (E.leadingTwist B) y z := by
  have h (j : LeadingBlock B) : ∃ a : GeneralLinear (B.size j.val) E.upper.M,
      a⁻¹ * y j * E.linearBlockAction (B.size j.val) a = z j := by
    obtain ⟨u, hu⟩ := (E.linearBlock_norm_iff hE w _ _).mp (hy j)
    obtain ⟨v, hv⟩ := (E.linearBlock_norm_iff hE w _ _).mp (hz j)
    let N := cyclicNorm (n := B.size j.val) σ E.degree
    change u⁻¹ * N (y j) * u = _ at hu
    change v⁻¹ * N (z j) * v = _ at hv
    apply (cyclicNormLemma K (D).L σ E.degree (B.size j.val) (E.coefficientGenerator_cyclic hE w)).2.2
    refine ⟨u * v⁻¹, ?_⟩
    change (u * v⁻¹)⁻¹ * N (y j) * (u * v⁻¹) = N (z j)
    calc
      _ = v * (u⁻¹ * N (y j) * u) * v⁻¹ := by group
      _ = v * (v⁻¹ * N (z j) * v) * v⁻¹ := by rw [hu, hv]
      _ = _ := by group
  choose a ha using h
  exact ⟨a, trivial, funext ha⟩

private theorem leading_single (x y : H₀) (hy : ∀ j, IsConj (x j) (y j))
    (z : H₀) (hz : ∀ j, IsConj (x j) (z j)) : IsTwistedConjugate ⊤ (MonoidHom.id (H₀)) y z := by
  choose a ha using fun j => isConj_iff.mp ((hz j).symm.trans (hy j))
  refine ⟨a, trivial, funext fun j => ?_⟩
  change (a j)⁻¹ * y j * a j = z j
  rw [← ha j]
  simp [mul_assoc]

/-- Nonemptiness of the leading fibre is exactly the norm condition in every
coefficient field chart. -/
theorem leadingNormFibre_nonempty_iff (x : H₀) :
    (E.leadingNormFibre B x).Nonempty ↔
    ∀ j : LeadingBlock B, IsNorm σ E.degree (E.linearBlockBaseEquiv hE w (B.size j.val) (x j)) := by
  constructor
  · rintro ⟨y, hy⟩ j
    exact ⟨y j, (E.linearBlock_norm_iff hE w _ _).mp (hy j)⟩
  · intro h
    choose y hy using h
    exact ⟨y, fun j => (E.linearBlock_norm_iff hE w _ _).mpr (hy j)⟩

variable [NeZero n] (P : StandardLeviShape E.base.unitary)
  (hP : ∀ v, P.blocks v = B) (hPL : ∀ v, (E.upperLeviShape P).blocks v = B)
  (hB : B.reverse = B) (m : E.base.standardLevi P)

local notation "PL" => E.upperLeviShape P

section Middle
variable (i : MiddleBlock B) [NeZero (B.size i.val)]
local notation "e" => E.base.leviProductEquivMiddle B P hP hB i
local notation "d" => E.upper.leviProductEquivMiddle B PL hPL hB i
local notation "A" => E.antidiagonalRank (B.size i.val)

/-- The ordinary Levi representatives project onto the middle stable fibre. -/
def ordinaryMiddleFibre : OrbitalProductFibre (e).symm (MonoidHom.id _) (MonoidHom.id _)
    (MonoidHom.id _) (leviOrdinaryFibre E P m) {y | (A).base.IsStablyConjugate ((e) m).2 y} where
  equivariant _ := rfl
  leading := {y | ∀ j, IsConj (((e) m).1 j) (y j)}
  inhabited := ⟨((e) m).1, fun _ => IsConj.refl _⟩
  single := E.leading_single B _
  mem x := E.base.isLeviStablyConjugate_iff_productMiddle B P hP hB m x i

/-- With all leading blocks norms, twisted representatives project onto the
middle norm fibre. -/
def twistedMiddleFibre (h : (E.leadingNormFibre B ((e) m).1).Nonempty) :
    OrbitalProductFibre (d).symm (E.leadingTwist B) (A).action.toMonoidHom
      (E.leviAction P) (leviTwistedFibre E P m) {y | (A).IsNormOf ((e) m).2 y} where
  equivariant z := by
    apply (d).injective
    rw [E.leviProductEquivMiddle_leviAction B P hPL hB i]
    simp only [ContinuousMulEquiv.apply_symm_apply]
    rfl
  leading := E.leadingNormFibre B ((e) m).1
  inhabited := h
  single := E.leadingNormFibre_single hE w B _
  mem x := E.isLeviNormOf_iff_productMiddle B P hP hPL hB m x i

end Middle

section Multiplier
variable (hi : IsEmpty (MiddleBlock B))
local notation "e" => E.base.leviProductEquivMultiplier B P hP hB hi
local notation "d" => E.upper.leviProductEquivMultiplier B PL hPL hB hi

/-- Without a middle block the last ordinary fibre fixes the multiplier. -/
def ordinaryMultiplierFibre : OrbitalProductFibre (e).symm (MonoidHom.id _) (MonoidHom.id _)
    (MonoidHom.id _) (leviOrdinaryFibre E P m) {y | ((e) m).2 = y} where
  equivariant _ := rfl
  leading := {y | ∀ j, IsConj (((e) m).1 j) (y j)}
  inhabited := ⟨((e) m).1, fun _ => IsConj.refl _⟩
  single := E.leading_single B _
  mem x := E.base.isLeviStablyConjugate_iff_productMultiplier B P hP hB m x hi

/-- With all leading blocks norms and no middle block the last twisted fibre
is the scalar norm fibre. -/
def twistedMultiplierFibre (h : (E.leadingNormFibre B ((e) m).1).Nonempty) :
    OrbitalProductFibre (d).symm (E.leadingTwist B) (Units.map E.generator.toRingHom.toMonoidHom)
      (E.leviAction P) (leviTwistedFibre E P m) {y | ((e) m).2 = E.scalarNorm y} where
  equivariant z := by
    apply (d).injective
    rw [E.leviProductEquivMultiplier_leviAction B P hPL hB hi]
    simp only [ContinuousMulEquiv.apply_symm_apply]
    rfl
  leading := E.leadingNormFibre B ((e) m).1
  inhabited := h
  single := E.leadingNormFibre_single hE w B _
  mem x := E.isLeviNormOf_iff_productMultiplier B P hP hPL hB m x hi

end Multiplier

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
