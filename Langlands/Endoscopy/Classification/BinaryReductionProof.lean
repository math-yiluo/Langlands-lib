import Langlands.Endoscopy.Classification.BinaryIntegral
import Langlands.Endoscopy.Classification.BinaryParameterProof
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.Generic.PrincipalRealizationProof
import Langlands.AllField.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Clifford.Twist
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.RingEquivTransport

/-! # The Whittaker extension and the split binary ray -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Aubert.Twisted
open MeasureTheory HarmonicAnalysis GeneralLinear EvenOrthogonal Whittaker
open Filter _root_.Topology
open scoped Langlands.PadicField.CanonicalLocalField
universe u v w i h o a

namespace BinaryGL

/-- The rank-two signed antidiagonal pinning acts by a central correction. -/
theorem theta_apply {E : Type u} [Field E] (g : GeneralLinear 2 E) :
    theta g = scalar (determinant g)⁻¹ * g := by
  apply Units.ext
  ext i j
  have hd : IsUnit g.val.det := (determinant g).isUnit
  have hi : (g⁻¹).val = ((determinant g)⁻¹ : Eˣ).val • g.val.adjugate := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.nonsing_inv_apply g.val hd]
    rw [show hd.unit = determinant g from Units.ext hd.unit_spec]
  change (glTwist (1 : E ≃ₐ[E] E) 2 (one_mul _) g).val i j = _
  rw [glTwist_entry, hi, Matrix.adjugate_fin_two, Units.val_mul,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

/-- The reflection in the full orthogonal chart gives a split index-two presentation. -/
theorem Chart.reflection {H : LocalGroup.{u}} (D : Chart F H) :
    ∃ R : IndexTwo H.identity.toSubgroup, ∀ t, R.conjugation t = t⁻¹ := by
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let ε := epsilon 0 D.d
  have hε : ε * ε = 1 := by rw [← sq]; exact epsilon_sq _ _
  have hmem (g : full 0 D.d) : D.extend g ∈ H.identity.toSubgroup ↔ g ∈ special 0 D.d := by
    constructor
    · intro hg
      obtain ⟨t, ht⟩ := D.identify.surjective ⟨D.extend g, hg⟩
      have : t.val = g := D.extend.injective ((D.agrees t).trans (congrArg Subtype.val ht))
      exact this ▸ t.property
    · intro hg
      rw [D.agrees ⟨g,hg⟩]
      exact (D.identify ⟨g,hg⟩).property
  have hout : D.extend ε ∉ H.identity.toSubgroup := by
    rw [hmem, notMem_special_iff, matrix_det, det_epsilon]
    rfl
  have hall (x : H.X) : x ∈ H.identity.toSubgroup ∨ x * D.extend ε ∈ H.identity.toSubgroup := by
    obtain ⟨g,rfl⟩ := D.extend.surjective x
    rw [← map_mul, hmem, hmem]
    by_cases hg : g ∈ special 0 D.d
    · exact .inl hg
    obtain ⟨t,rfl⟩ := (det_neg_one_iff g).mp ((notMem_special_iff g).mp hg)
    right
    rw [mul_assoc, hε, mul_one]
    exact t.property
  refine ⟨⟨D.extend ε, hout, by rw [← map_mul, hε, map_one], hall⟩, ?_⟩
  intro t
  obtain ⟨x,rfl⟩ := D.identify.surjective t
  obtain ⟨s,rfl⟩ := D.chart.surjective x
  apply Subtype.ext
  change D.extend ε * (D.identify (D.chart s)).val * D.extend ε = _
  rw [← map_inv, ← map_inv, ← D.inversion, ← D.agrees, ← D.agrees, action_neg_one,
    inv_eq_of_mul_eq_one_right hε, map_mul, map_mul]

/-- The two scalar characters cancel even for repeated weights. -/
theorem series_scalar (χ : QuasiCharacter F) (z : F.Carrierˣ) :
    series F χ (scalar z) = 1 := by
  let c : Fin 2 → F.Carrierˣ →* ℂˣ := fun j => (if j = 0 then χ else χ⁻¹).toMonoidHom
  have hl : ∀ j, Langlands.Classification.HasScalarCharacter (lines F χ j) scalar (c j) := by
    intro j a v
    change (c j (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) a)) : ℂ) • v = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  have hc : (∏ j, c j) = 1 := by
    rw [Fin.prod_univ_two]
    exact mul_inv_cancel χ.toMonoidHom
  have hs := (LocalFieldData.ofInstances F.Carrier).hasScalarCharacter_normalizedProductInduced
    (BlockShape.singletons 2) (V := fun _ => ℂ) (σ := lines F χ) (c := c) hl
  apply LinearMap.ext
  intro v
  have hv := hs z v
  rw [hc, MonoidHom.one_apply, Units.val_one, one_smul] at hv
  exact hv

theorem series_theta (χ : QuasiCharacter F) (g : GeneralLinear 2 F.Carrier) :
    series F χ (theta g) = series F χ g := by
  rw [theta_apply, map_mul, series_scalar, one_mul]

/-- One direction contracts after every fixed translate. -/
theorem contracting (e : ReciprocityCandidate F) :
    ∃ z : localWeilGroup F, ∀ w, Tendsto (fun n : ℕ => reciprocityHom F e (w * z ^ n))
      atTop (comap Units.val (𝓝 (0 : F.Carrier))) := by
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let a := CharZeroLocalField.residueChar F.Carrier
  have ha : (a : F.Carrier) ≠ 0 := Nat.cast_ne_zero.mpr
    (CharZeroLocalField.residueChar_prime F.Carrier).ne_zero
  obtain ⟨z,hz⟩ := reciprocityHom_surjective F e (Units.mk0 _ ha)
  refine ⟨z, fun w => tendsto_comap_iff.mpr ?_⟩
  have ht := (LocalField.valuation_lt_one_iff_tendsto_pow _).mp
    (CharZeroLocalField.valuation_residueChar_lt_one F.Carrier)
  simpa only [Function.comp_def, map_mul, map_pow, hz, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_mk0, mul_zero, a] using ht.const_mul (reciprocityHom F e w).val

/-- An intertwiner leaving a nonzero Whittaker functional unchanged is the identity
when the action already agrees with the twisted action. -/
theorem extension_identity {G : Type*} [Group G] (θ : MulAut G)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hi : π.IsIrreducible) (hπ : ∀ g, π (θ g) = π g)
    {N : Subgroup G} {χ : N →* ℂˣ} (ℓ : functionals N χ π) (hℓ : ℓ.val ≠ 0)
    (A : ECR.TwistedExtension θ π) (hn : ∀ v, ℓ.val (A.op v) = ℓ.val v) :
    A.op.toLinearMap = 1 := by
  apply LinearMap.ext
  intro v
  apply (modelEquiv π ℓ hℓ).toLinearEquiv.injective
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change ℓ.val (π g (A.op v)) = ℓ.val (π g v)
  rw [← hπ g, ← A.intertwine, hn, hπ]

end BinaryGL

open BinaryGL

set_option maxHeartbeats 1000000 in
theorem binaryReduction : BinaryReductionStatement.{u,v,w,i,h,o,a} := by
  intro hcomp p _ F L e ψ
  let B := L.table none
  let T := L.transfer none
  let x := (binaryIndex F).key ψ
  let H := B.group x
  let P := T.gl x
  let : MeasurableSpace (GeneralLinear 2 F.Carrier) := borel _
  have : BorelSpace (GeneralLinear 2 F.Carrier) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F.Carrier 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F.Carrier 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F.Carrier 2
  rintro _ ⟨_,D,α,μ,Q,hμ,hm,ht,hmatch,χ,hχ,r,ξ,ℓ,hℓ,hn⟩
  refine ⟨D.reflection F, ?_⟩
  have hi : (series F χ).IsIrreducible := Clifford.isIrreducible_of_equiv r.symm
    ((isIrreducible_comp_continuousMulEquiv_iff _ α).mpr P.rep.val.exists_eq.choose_spec.choose)
  have ha : IsAdmissible (series F χ) := isAdmissible_of_equiv r.symm
    (isAdmissible_comp_continuousMulEquiv _ α P.rep.property)
  let σ := (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
  let θ := glTwist σ 2 (one_mul _)
  obtain ⟨A, _, hA, htrace⟩ := Generic.principalRealization B T x μ θ α
    (glTwist_involutive σ 2 (one_mul _)) hm ht (series F χ) ha hi r
    (upperUnipotent 2 F.Carrier) (standardCharacter ξ 1) ℓ hℓ hn
  have h1 := extension_identity θ (series F χ) hi (series_theta F χ) ℓ hℓ A hA
  have hθ (f : SchwartzBruhat (GeneralLinear 2 F.Carrier)) :
      (T.L x).extendedTheta (Hecke.TestFunction.pullback α.symm.toHomeomorph f) =
        Character.distribution μ (series F χ) ha f := by
    have ht' := htrace (D.units F) f
    rw [h1, BaseChange.twistedDistribution_one] at ht'
    exact ht'
  have hkind : B.C.kind (B.P x).group = .evenO :=
    (B.kind _).trans (congrArg Index.kind (B.group_eq x))
  have hindex : ((B.C.kind (B.P x).group).index : ℂ) = 2 := by
    rw [hkind]; norm_num [ECR.Kind.index]
  obtain ⟨z,hz⟩ := contracting F e
  have hweight := ((binaryParameter F e ψ).2.2.2 χ hχ).2.2
  obtain ⟨M,hM,_⟩ := hχ
  have hw := hweight M hM
  refine ⟨D.toBinaryCoordinate,M,z,hM,?_⟩
  intro J
  obtain ⟨K,hk,hle,hJ,hf⟩ := hcomp F H D χ ha μ Q J
  refine ⟨K,hk,hle,hJ,?_⟩
  intro w
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hz w).eventually hf)
  refine ⟨N, fun n hn' => ?_⟩
  obtain ⟨f,hreg,heval⟩ := hN n hn'
  refine ⟨Hecke.TestFunction.pullback α.symm.toHomeomorph f, .inl (hmatch f _ hreg), ?_⟩
  exact (congrArg₂ (· * ·) hindex (hθ f)).trans (heval.trans (hw _).symm)

end Langlands.Endoscopy.Classification
