import Langlands.Representation.RealReductive.TwistedConjugacyInKProof
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Group.StarPolarIwasawa

/-! # The compact centralizers in twisted Weyl coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open Langlands.BaseChange _root_.Topology
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular

theorem matrixOf_injective : Function.Injective (matrixOf (n := n)) := by
  intro a b h
  exact Units.ext (funext fun i => by cases i; exact h)

@[simp] theorem compactInverseUnits_apply (g : G) : (κ).inverseUnits g = star g⁻¹ := by
  apply Units.ext
  change κ (↑g⁻¹ : A) = star (↑g⁻¹ : A)
  exact compactInvolution_apply_eq_star _

theorem compactTwistedNorm_eq_sq {u : G} (hu : u ∈ K) : (κ).twistedNorm u = u * u := by
  change u * (κ).inverseUnits u = u * u
  rw [compactInverseUnits_apply, star_inv, (mem_compactUnitary_iff_star u).mp hu, inv_inv]

theorem commute_of_regular_commutant {a : G} (ha : Reg a) {X Y : A}
    (hX : Commute X (a : A)) (hY : Commute Y (a : A)) : Commute X Y := by
  have hrange := (regularMatrixCentralizerAlgebra ℂ n (matrixOf a) ha).2.2.2
  obtain ⟨p, hp⟩ := (hrange (X ())).mpr (congrFun hX.eq ())
  obtain ⟨q, hq⟩ := (hrange (Y ())).mpr (congrFun hY.eq ())
  show X * Y = Y * X
  funext i
  cases i
  change X () * Y () = Y () * X ()
  rw [← hp, ← hq]
  exact ((Commute.all p q).map (charpolyRootEvaluation (matrixOf a))).eq

theorem commute_units_of_regular_commutant {a x y : G} (ha : Reg a)
    (hx : Commute x a) (hy : Commute y a) : Commute x y :=
  Commute.units_of_val (commute_of_regular_commutant ha hx.units_val hy.units_val)

theorem centralizer_eq_of_commute_regular {a b : G} (ha : Reg a) (hb : Reg b)
    (hab : Commute a b) : Subgroup.centralizer {a} = Subgroup.centralizer {b} := by
  ext x
  simp only [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun hx => commute_units_of_regular_commutant ha hx hab.symm,
    fun hx => commute_units_of_regular_commutant hb hx hab⟩

theorem compactTwistedCentralizer_eq {u : G} (hu : u ∈ K) (hr : Reg (u * u)) :
    twistedCentralizer (κ).inverseUnits u = K ⊓ Subgroup.centralizer {u * u} := by
  have hn := compactTwistedNorm_eq_sq hu
  have hc : ∀ x y : G, Commute x ((κ).twistedNorm u) → Commute y ((κ).twistedNorm u) → Commute x y := by
    rw [hn]
    exact fun _ _ hx hy => commute_units_of_regular_commutant hr hx hy
  rw [(κ).twistedCentralizer_eq_unitaryCentralizer_of_norm_mem_unitary u hc (hn ▸ (K).mul_mem hu hu), hn]

theorem twistedCentralizer_eq_compact
    (σ : AlgebraInvolution ℝ A) {J : M} (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hjj : j * j = 1) (δ : G) :
    twistedCentralizer σ.inverseUnits δ = twistedCentralizer (κ).inverseUnits (δ * j) := by
  ext x
  change (x⁻¹ * δ * σ.inverseUnits x = δ) ↔
    (x⁻¹ * (δ * j) * (κ).inverseUnits x = δ * j)
  rw [compactInverseUnits_apply, ← twistedConj_mul_hermitian_twist_unit σ hσ hj hjj]
  exact ⟨congrArg (· * j), mul_right_cancel⟩

theorem twistedNorm_eq_compact (σ : AlgebraInvolution ℝ A)
    {J : M} (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hjs : star j = j) (hjj : j * j = 1) (δ : G) :
    σ.twistedNorm δ = (κ).twistedNorm (δ * j) := by
  change δ * σ.inverseUnits δ = δ * j * (κ).inverseUnits (δ * j)
  rw [inverseUnits_eq_twist_star σ hσ hj, compactInverseUnits_apply, mul_inv_rev, star_mul,
    star_inv j, hjs, show j⁻¹ = j from (eq_inv_of_mul_eq_one_left hjj).symm]
  group

theorem twistLinear_eq_compact (σ : AlgebraInvolution ℝ A)
    {J : M} (hσ : ∀ X : A, σ X () = J * star (X ()) * J)
    {j : G} (hj : matrixOf j = J) (hjj : j * j = 1) (δ : G) :
    σ.twistLinear δ = (κ).twistLinear (δ * j) := by
  apply LinearMap.ext
  intro X
  funext i
  cases i
  have hji : j⁻¹ = j := (eq_inv_of_mul_eq_one_left hjj).symm
  have hji' : matrixOf j⁻¹ = J := hji ▸ hj
  change δ.val () * σ X () * matrixOf δ⁻¹ =
    δ.val () * matrixOf j * (κ X) () * matrixOf (δ * j)⁻¹
  rw [hσ, compactInvolution_apply_eq_star, mul_inv_rev]
  change δ.val () * (J * star (X ()) * J) * matrixOf δ⁻¹ =
    δ.val () * matrixOf j * star (X ()) * (matrixOf j⁻¹ * matrixOf δ⁻¹)
  rw [hj, hji']
  noncomm_ring

theorem compactTwistedCentralizer_eq_of_regular_commute {u v : G}
    (hu : u ∈ K) (hv : v ∈ K) (hru : Reg (u * u)) (hrv : Reg (v * v)) (h : Commute u v) :
    twistedCentralizer (κ).inverseUnits u = twistedCentralizer (κ).inverseUnits v := by
  rw [compactTwistedCentralizer_eq hu hru, compactTwistedCentralizer_eq hv hrv,
    centralizer_eq_of_commute_regular hru hrv (h.mul_left h |>.mul_right (h.mul_left h))]

theorem isRegular_twistedNorm_of_isTwistedConjugate {θ : AlgebraInvolution ℝ A}
    {a b : G} {H : Subgroup G} (h : IsTwistedConjugate H θ.inverseUnits a b) :
    Reg (θ.twistedNorm b) ↔ Reg (θ.twistedNorm a) := by
  obtain ⟨x, _, rfl⟩ := h
  change Reg (θ.twistedNorm (twistedConj θ.inverseUnits x a)) ↔ _
  rw [θ.twistedNorm_twistedConj]
  unfold ClozelRealPlace.IsRegular
  rw [ClozelRealPlace.charpoly_matrixOf_conj]

theorem compactUnitary_isCompact : IsCompact (K : Set G) := by
  -- Identify the unitary group with the compact group of unitary matrices.
  let e := Homeomorph.piUnique (fun _ : Unit => M)
  have he := e.isEmbedding.comp (Units.isOpenEmbedding_val (R := A)).isEmbedding
  rw [he.isInducing.isCompact_iff]
  convert Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup (ι := Fin n) using 1
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Unitary.mem_iff.mpr ⟨by change matrixOf (star x * x) = 1; rw [(mem_compactUnitary_iff_star x).mp hx, inv_mul_cancel]; rfl,
      by change matrixOf (x * star x) = 1; rw [(mem_compactUnitary_iff_star x).mp hx, mul_inv_cancel]; rfl⟩
  · intro hm
    let x : G := ⟨fun _ => m, fun _ => star m, funext fun _ => (Unitary.mem_iff.mp hm).2,
      funext fun _ => (Unitary.mem_iff.mp hm).1⟩
    exact ⟨x, (mem_compactUnitary_iff_star x).mpr (Units.ext rfl), rfl⟩

theorem compactTwistedCentralizer_isCompact {u : G} (hu : u ∈ K) (hr : Reg (u * u)) :
    IsCompact (twistedCentralizer (κ).inverseUnits u : Set G) := by
  rw [compactTwistedCentralizer_eq hu hr]
  change IsCompact ((K : Set G) ∩ (Subgroup.centralizer {u * u} : Set G))
  refine compactUnitary_isCompact.inter_right ?_
  have he : (Subgroup.centralizer {u * u} : Set G) = {x | x * (u * u) = (u * u) * x} := by
    ext x
    exact Subgroup.mem_centralizer_singleton_iff
  rw [he]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)

@[simp] theorem compactTwistLinear_apply (u : G) (X : A) :
    (κ).twistLinear u X = u.val * star X * (u⁻¹ : G).val := by
  rw [AlgebraInvolution.twistLinear_apply, compactInvolution_apply_eq_star]

theorem compactTwistLinear_twice {u : G} (hu : u ∈ K) (X : A) :
    (κ).twistLinear u ((κ).twistLinear u X) = (u * u).val * X * ((u * u)⁻¹ : G).val := by
  have h : star u = u⁻¹ := (mem_compactUnitary_iff_star u).mp hu
  have hi : star u⁻¹ = u := by rw [star_inv, h, inv_inv]
  simp only [compactTwistLinear_apply, star_mul, star_star, ← Units.coe_star, h, hi,
    mul_inv_rev, Units.val_mul]
  noncomm_ring

theorem mem_compactTwistedCentralizerLie_iff {u : G} (hu : u ∈ K) (hr : Reg (u * u))
    (X : A) : X ∈ twistedCentralizerLie κ u ↔
      star X = -X ∧ Commute X ((u * u : G) : A) := by
  change X + (κ).twistLinear u X = 0 ↔ _
  have heq : X + (κ).twistLinear u X = 0 ↔ (κ).twistLinear u X = -X :=
    (eq_neg_iff_add_eq_zero.trans (by rw [add_comm])).symm
  rw [heq]
  constructor
  · intro hx
    have h := compactTwistLinear_twice hu X
    rw [hx, map_neg, hx, neg_neg] at h
    have hcomm : Commute X ((u * u : G) : A) := by
      calc
        X * (u * u).val = ((u * u).val * X * ((u * u)⁻¹ : G).val) * (u * u).val := by rw [← h]
        _ = (u * u).val * X := by rw [mul_assoc, Units.inv_mul, mul_one]
    have hXu := commute_of_regular_commutant hr hcomm
      (Commute.refl u |>.mul_right (Commute.refl u)).units_val
    have huX : Commute (↑u⁻¹ : A) X := (Commute.units_inv_right_iff.mpr hXu).symm
    refine ⟨?_, hcomm⟩
    calc
      star X = (↑u⁻¹ : A) * (κ).twistLinear u X * u.val := by
        simp only [compactTwistLinear_apply, ← mul_assoc, Units.inv_mul, one_mul]
        rw [mul_assoc, Units.inv_mul, mul_one]
      _ = -X := by rw [hx, mul_neg, neg_mul, huX.eq, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨hstar, hcomm⟩
    have hXu := commute_of_regular_commutant hr hcomm
      (Commute.refl u |>.mul_right (Commute.refl u)).units_val
    rw [compactTwistLinear_apply, hstar, mul_neg, neg_mul, hXu.symm.eq,
      mul_assoc, Units.mul_inv, mul_one]

theorem compactTwistedCentralizerLie_eq_of_regular_commute {u v : G}
    (hu : u ∈ K) (hv : v ∈ K) (hru : Reg (u * u)) (hrv : Reg (v * v)) (h : Commute u v) :
    twistedCentralizerLie κ u = twistedCentralizerLie κ v := by
  have hs : Commute (u * u) (v * v) := h.mul_left h |>.mul_right (h.mul_left h)
  ext X
  rw [mem_compactTwistedCentralizerLie_iff hu hru, mem_compactTwistedCentralizerLie_iff hv hrv]
  exact and_congr_right (fun _ => ⟨
    fun hx => commute_of_regular_commutant hru hx hs.symm.units_val,
    fun hx => commute_of_regular_commutant hrv hx hs.units_val⟩)

end Langlands.RealReductive.TwistedWeyl
