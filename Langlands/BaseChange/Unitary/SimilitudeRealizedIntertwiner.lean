import Langlands.BaseChange.Unitary.SimilitudeAffineIntertwiner
import Langlands.BaseChange.Unitary.SimilitudeRealizedLocalComparison
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers

/-! # Geometric intertwining at the prescribed place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

open Langlands.GroupScheme Langlands.Shimura Langlands.Shimura.FiniteUnitary
open Langlands.Global NumberField _root_.Algebra
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open private base_algebra_entry base_algebra_multiplier upper_algebra_entry upper_algebra_multiplier
  upper_algebra_apply from Langlands.BaseChange.Unitary.SimilitudeRealizedComparisonNaturality

section Ambient

variable {S Z A T : Type} [CommRing S] [TopologicalSpace S] [CommRing Z] [Ring A] [CommRing T]
  {n : ℕ} (C : SimilitudeModel.{0, 0, 0} S n) (β : C.M ≃+* Z)
  (q : A ≃+* Matrix (Fin n) (Fin n) Z)

/-- The ambient equivalence in the same coefficient chart as the similitude group. -/
def SimilitudeModel.ambientChart : C.H ≃* Aˣ :=
  Units.mapEquiv ((C.unitary.matrixCoordinates.symm.trans β.mapMatrix).trans q.symm).toMulEquiv

theorem SimilitudeModel.ambientChart_apply (x : C.G) (a : Aˣ)
    (ha : ∀ i j, q a.val i j = β (C.linearMatrix x i j)) :
    C.ambientChart β q (C.matrixUnit x) = a := by
  apply Units.ext
  apply q.injective
  change q (q.symm (β.mapMatrix (C.linearMatrix x).val)) = q a.val
  rw [RingEquiv.apply_symm_apply]
  exact Matrix.ext fun i j => (ha i j).symm

theorem SimilitudeModel.intertwiner_iff_of_chart (α : S ≃+* T) (m : C.G → Tˣ) (a : C.G → Aˣ)
    (hm : ∀ x, m x = Units.map α.toMonoidHom (C.multiplier x))
    (ha : ∀ x i j, q (a x).val i j = β (C.linearMatrix x i j))
    {idx : Type*} (x y : idx → C.G) :
    (∃ u : Aˣ, ∀ i, m (x i) = m (y i) ∧ u * a (x i) = a (y i) * u) ↔
    ∃ h : C.H, ∀ i, C.multiplier (x i) = C.multiplier (y i) ∧
      h * C.matrixUnit (x i) = C.matrixUnit (y i) * h := by
  let w := C.ambientChart β q
  have hw (z : C.G) : a z = w (C.matrixUnit z) := (C.ambientChart_apply β q z _ (ha z)).symm
  have hm' (z : C.G) : m z = (Units.mapEquiv α.toMulEquiv) (C.multiplier z) := hm z
  rw [← w.toEquiv.exists_congr_right]
  have hw' (a : C.H) : w.toEquiv a = w a := rfl
  simp only [hw', hw, hm', EmbeddingLike.apply_eq_iff_eq, ← map_mul]

end Ambient
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "K₀" => FiniteCompletion k D.v₀
local notation "Z₀" => LocalCenter k M D.v₀
local notation "B₀" => LocalAlgebra k B D.v₀
local notation "T₀" => (K₀ ⊗[k] L)
local notation "Z₁" => (T₀ ⊗[K₀] Z₀)
local notation "B₁" => (T₀ ⊗[k] B)
local notation "σ" => D.involution.involution
local notation "σ₀" => localInvolution D.involution D.v₀
local notation "σ₁" => D.involution.involution.baseChange T₀
local notation "c₀" => localConjugation k M D.v₀
local notation "G₀" => globalSimilitudeGroup D.basis D.involution.involution
local notation "G₁" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "A₀" => CommAlgCat.of k K₀
attribute [local instance] upperScalarTopology upperCoefficientTopology upperPointTopology
variable (q : LocalAlgebra k B D.v₀ ≃ₐ[FiniteCompletion k D.v₀]
  Matrix (Fin n) (Fin n) (LocalCenter k M D.v₀))
variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (α : F ≃+* FiniteCompletion k D.v₀) (β : E.base.M ≃+* LocalCenter k M D.v₀)
  (e : E.extension.L ≃+* (FiniteCompletion k D.v₀ ⊗[k] L))
  (hα : Continuous α) (hα' : Continuous α.symm)
  (hβ : ∀ x : F, β (E.base.scalar x) =
    algebraMap (FiniteCompletion k D.v₀) (LocalCenter k M D.v₀) (α x))
  (hconj : ∀ z, β (E.base.unitary.coefficientConjugation z) =
    localConjugation k M D.v₀ (β z))
  (he : ∀ x : F, e (algebraMap F E.extension.L x) =
    algebraMap (FiniteCompletion k D.v₀) (FiniteCompletion k D.v₀ ⊗[k] L) (α x))

variable (hq : ∀ x, q (localInvolution D.involution D.v₀ x) =
  maxWittAdjoint (localConjugation k M D.v₀) n (q x))

local notation "toBase" => realizedBaseGroupComparison D E α β hα hα' hβ hconj q hq
local notation "toUpper" => realizedUpperGroupComparison D E α β e hα hα' hβ hconj he q hq
local notation "toAlgebra" => realizedUpperMatrixComparison D E α β e hα hα' hβ hconj he q hq
local notation "z" => realizedUpperCoefficient D E α β e hβ he
local notation "χ₀" => AlgebraInvolution.SchemeModel.affinePointsEquiv D.basis σ A₀
local notation "χ₁" => AlgebraInvolution.SchemeModel.affinePointsEquiv D.basis σ (CommAlgCat.of k T₀)
local notation "Q" => realizedUpperAdjointChart D q

variable {idx : Type*}

theorem realizedBaseIntertwiner_iff (x y : idx → E.base.G) :
    (∃ c, ∀ i, c * geometricPointMap G₀ (toBase (x i)) = geometricPointMap G₀ (toBase (y i)) * c) ↔
    ∃ h : E.base.H, ∀ i, E.base.multiplier (x i) = E.base.multiplier (y i) ∧
      h * E.base.matrixUnit (x i) = E.base.matrixUnit (y i) * h := by
  let : FiniteDimensional k B := Module.Finite.of_basis D.basis
  rw [exists_baseAffineIntertwiner_iff D.involution D.basis
    (fun i => toBase (x i)) (fun i => toBase (y i))]
  exact E.base.intertwiner_iff_of_chart β q.toRingEquiv α
    (fun a => (σ₀).multiplier (χ₀ (toBase a)))
    (fun a => (σ₀).underlyingUnit (χ₀ (toBase a)))
    (base_algebra_multiplier D q E α β hα hα' hβ hconj hq)
    (base_algebra_entry D q E α β hα hα' hβ hconj hq) x y

theorem realizedUpperIntertwiner_iff (x y : idx → E.upper.G) :
    (∃ c, ∀ i, c * geometricPointMap G₁ (toUpper (x i)) = geometricPointMap G₁ (toUpper (y i)) * c) ↔
    ∃ h : E.upper.H, ∀ i, E.upper.multiplier (x i) = E.upper.multiplier (y i) ∧
      h * E.upper.matrixUnit (x i) = E.upper.matrixUnit (y i) * h := by
  let : FiniteDimensional k B := Module.Finite.of_basis D.basis
  rw [exists_upperAffineIntertwiner_iff L D.involution D.basis
    (fun i => toUpper (x i)) (fun i => toUpper (y i))]
  have heq (a : E.upper.G) : ((similitudeWeilCoordinates L G₀ K₀).trans (χ₁)) (toUpper a) =
      toAlgebra a := upper_algebra_apply D q E α β e hα hα' hβ hconj he hq a
  simp only [heq]
  exact E.upper.intertwiner_iff_of_chart z (Q).toRingEquiv e
    (fun a => (σ₁).multiplier (toAlgebra a)) (fun a => (σ₁).underlyingUnit (toAlgebra a))
    (upper_algebra_multiplier D q E α β e hα hα' hβ hconj he hq)
    (upper_algebra_entry D q E α β e hα hα' hβ hconj he hq) x y

private theorem stable_of_intertwiners {X : Type} [Group X] {S : Type} [CommRing S]
    [TopologicalSpace S] (C : SimilitudeModel.{0, 0, 0} S n) (p r : X) (x y : C.G)
    (h : (∃ c, ∀ _ : Unit, c * p = r * c) ↔
      ∃ a : C.H, ∀ _ : Unit, C.multiplier x = C.multiplier y ∧ a * C.matrixUnit x = C.matrixUnit y * a) :
    Langlands.TraceFormula.IsTwistedConjugate ⊤ (MonoidHom.id _) p r ↔ C.IsStablyConjugate x y := by
  constructor
  · rintro ⟨c, _, hc⟩
    change c⁻¹ * p * c = r at hc
    obtain ⟨a, ha⟩ := h.mp ⟨c⁻¹, fun _ => by rw [← hc, mul_inv_cancel_right]⟩
    exact ⟨(ha ()).1, a, by rw [MulAut.conj_apply, (ha ()).2, mul_inv_cancel_right]⟩
  · rintro ⟨hm, a, ha⟩
    rw [MulAut.conj_apply] at ha
    obtain ⟨c, hc⟩ := h.mpr ⟨a, fun _ => ⟨hm, by rw [← ha, inv_mul_cancel_right]⟩⟩
    refine ⟨c⁻¹, Subgroup.mem_top _, ?_⟩
    change (c⁻¹)⁻¹ * p * c⁻¹ = r
    rw [inv_inv, hc (), mul_inv_cancel_right]

variable [NeZero n] (hact : ∀ s : E.extension.L, e (E.generator s) =
  (AlgHom.restrictScalars k (AlgEquiv.toAlgHom (realizedUpperScalarAction D))) (e s))

local notation "R" => similitudeRealizedLocalComparison D E α β e hα hα' hβ hconj he hact
local notation "q₀" => Classical.choose D.quasiSplitAtPrescribed
local notation "hq₀" => And.right (Classical.choose_spec D.quasiSplitAtPrescribed)

/-- The prescribed ordinary fibre is exactly the matrix stable fibre. -/
theorem realized_stablyConjugate_iff (x y : E.base.G) :
    SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₀) ((R).base x) ((R).base y) ↔
      E.base.IsStablyConjugate x y :=
  stable_of_intertwiners E.base _ _ x y (realizedBaseIntertwiner_iff D q₀ E α β hα hα' hβ hconj
    hq₀ (fun _ : Unit => x) (fun _ => y))

/-- The prescribed upper fibre of a geometric conjugacy class is the upper matrix stable fibre. -/
theorem realized_upper_stablyConjugate_iff (x y : E.upper.G) :
    SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₁) ((R).upper x) ((R).upper y) ↔
      E.upper.IsStablyConjugate x y :=
  stable_of_intertwiners E.upper _ _ x y (realizedUpperIntertwiner_iff D q₀ E α β e hα hα' hβ hconj
    he hq₀ (fun _ : Unit => x) (fun _ => y))

private theorem orderedNorm_eq_iterate {X : Type} [Group X] (τ : MulAut X) (r : ℕ) (u : X) :
    orderedNorm τ r u = similitudeOrderedNorm τ.toMonoidHom r u := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', MulAut.mul_apply, Function.iterate_succ_apply', ih]; rfl

private theorem matrixNorm_iff (x : E.base.G) (u : E.upper.G) :
    E.upper.IsStablyConjugate (E.norm u) (E.baseChange x) ↔ E.IsNormOf x u := by
  let : Nontrivial E.extension.L := Module.finrank_pos_iff.mp (E.cyclic.2.1.symm ▸ E.cyclic.pos)
  unfold SimilitudeModel.IsStablyConjugate UnramifiedSimilitudeDatum.IsNormOf
  rw [E.norm_multiplier]
  apply and_congr
  · change Units.map (algebraMap F E.extension.L).toMonoidHom _ =
      Units.map (algebraMap F E.extension.L).toMonoidHom (E.base.multiplier x) ↔ _
    exact ⟨fun h => Units.ext ((algebraMap F E.extension.L).injective (congrArg Units.val h.symm)),
      fun h => congrArg _ h.symm⟩
  · exact ⟨fun ⟨a, h⟩ => ⟨a⁻¹, by rw [← h, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩,
      fun ⟨a, h⟩ => ⟨a⁻¹, by rw [← h, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl⟩⟩

open Langlands.TraceFormula.AdelicGroupAutomorphism in
/-- Geometric stable norm and the matrix norm predicate agree under the realization. -/
theorem realized_stableNorm_iff (x : E.base.G) (u : E.upper.G) :
    IsSimilitudeStableNorm (k := k) (F := K₀) (AffineWeil.unit k L G₀)
      (unitGaloisAut k L G₀ D.generator) l ((R).base x) ((R).upper u) ↔ E.IsNormOf x u := by
  have hn := (R).norm u
  rw [orderedNorm_eq_iterate] at hn
  change SimilitudeStablyConjugate (k := k) (F := K₀) (G := G₁)
    (similitudeOrderedNorm (realizedWeilGenerator D).toMonoidHom l ((R).upper u))
    ((G₀).affinePointsTarget (AffineWeil.unit k L G₀) A₀ ((R).base x)) ↔ _
  rw [← hn, ← (R).baseChange, realized_upper_stablyConjugate_iff, matrixNorm_iff]

end Langlands.BaseChange.Unitary
