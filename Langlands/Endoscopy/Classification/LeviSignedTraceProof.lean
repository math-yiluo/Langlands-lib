import Langlands.Endoscopy.Classification.LeviSignedTrace
import Langlands.Endoscopy.Classification.LeviSignedActionProof
import Langlands.Endoscopy.CoTempered.PairedComponents
import Langlands.Endoscopy.CoTempered.PairedScalars
import Langlands.Endoscopy.ECR.ParabolicDescentProof

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis MeasureTheory BaseChange CoTempered.PairedExtension
open scoped TensorProduct Classical
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x}

theorem GeneralLinear.product_simple (L : B.GeneralLinear) (p : B.Presentation x) :
    (L.product p).IsIrreducible := by
  let : ∀ j, (L.factor (p.gl j)).representation.IsIrreducible :=
    fun j => (L.rep (p.gl j)).val.exists_eq.choose_spec.1
  exact FiniteTensor.isIrreducible_external (fun j => (L.factor (p.gl j)).representation)
    (fun j φ => (admissibleSchur_scalarEndomorphism _ (L.rep (p.gl j)).property
      (L.rep (p.gl j)).val.exists_eq.choose_spec.1 φ).exists)

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators} {U : R.linear.Twists p}
    (F : R.LeviFactors p)

theorem inducing_simple (R : D.Operators) (p : B.Presentation x) (c : p.Class) :
    (R.linear.inducing p c).IsIrreducible := by
  let := R.linear.product_simple p
  let := c.val.val.exists_eq.choose_spec.1
  exact TwoFactorExternalTensor.irreducible (R.linear.product p)
    ((B.group p.residual).model c.val).representation fun f =>
      (admissibleSchur_scalarEndomorphism _ (R.linear.product_admissible p)
        (R.linear.product_simple p) f).exists

/-- The signed permutation gives a periodic automorphism of the entire GL group.
This lets us prescribe one nonzero value of its twisted character. -/
theorem LeviFactors.gl_test_one (hl : R.SignedLifts p U)
    (hs : ∀ j, Function.Involutive (U.θ (p.gl j))) (w : p.Weyl) :
    ∃ f, F.glTrace U w f = 1 := by
  let := F.countGL
  let α (w : p.Weyl) (m : R.linear.tuples p) := ((R.lift p w).act (m, 1)).1
  have one (m) : α 1 m = m := by
    dsimp only [α]
    rw [hl]
    rfl
  have mul (w w' : p.Weyl) (m) : α (w * w') m = α w (α w' m) := by
    dsimp only [α]
    rw [hl, hl w', hl w]
    funext j
    exact SignedTensor.entry_add (fun b => ⇑(U.θ b))
      (SignedTensor.source w'.preserves (w.perm.symm j)) (SignedTensor.source w.preserves j)
      (hs j) (w.flip j) (w'.flip (w.perm.symm j)) (m (w'.perm.symm (w.perm.symm j)))
  let θ : MulAut (R.linear.tuples p) :=
    { toFun := α w
      invFun := α w⁻¹
      left_inv := fun m => by rw [← mul, inv_mul_cancel, one]
      right_inv := fun m => by rw [← mul, mul_inv_cancel, one]
      map_mul' := fun m n => by
        dsimp only [α]
        rw [show (m * n, (1 : (B.group p.residual).X)) = (m, 1) * (n, 1) by simp, map_mul]
        rfl }
  have hc : Continuous θ :=
    ((R.lift p w).act.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have hp (n : ℕ) (m) : (⇑θ)^[n] m = α (w ^ n) m := by
    induction n with
    | zero => rw [pow_zero, one, Function.iterate_zero_apply]
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul]; rfl
  have ho (m) : (⇑θ)^[orderOf w] m = m := by rw [hp, pow_orderOf_eq_one, one]
  have ht (m v) : U.signed w (R.linear.product p m v) =
      R.linear.product p (θ m) (U.signed w v) := by
    change _ = R.linear.product p ((R.lift p w).act (m, 1)).1 _
    rw [hl]
    exact U.signed_intertwine w (m, 1) v
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values (R.linear.glGroup p).haar θ
    (exists_compact_openSubgroup_symm_mem θ hc _ (orderOf_pos w) ho)
    (V := fun _ : Unit => R.linear.tensor p) (fun _ => R.linear.product p)
    (fun _ => R.linear.product_admissible p) (fun _ => R.linear.product_simple p)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun _ => (U.signed w).toLinearMap) (fun _ m => LinearMap.ext (ht m))
    (fun _ => (U.signed w).injective) (fun _ => 1)
  exact ⟨f, hf ()⟩

/-- Repetition of one character in a nonempty fibre cannot cancel its Arthur weight. -/
theorem weight_ne {c : p.Class} {k : (B.packet p.residual).Occ}
    (hk : (B.packet p.residual).toSupport k = c)
    (hc : ∀ j, (B.packet p.residual).toSupport j = c →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) :
    weight B p.residual c ≠ 0 := by
  let s := (B.P p.residual).sArthur
  have hn : B.sign p.residual k s ≠ 0 := by
    intro h
    have e := AddChar.map_add_eq_mul ((B.packet p.residual).pairing k)
      ((B.P p.residual).family.centralRelations.mkQ s)
      (-((B.P p.residual).family.centralRelations.mkQ s))
    unfold sign at h
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at e
    exact one_ne_zero e
  unfold weight
  rw [← Finset.sum_filter]
  let J := Finset.univ.filter fun j => (B.packet p.residual).toSupport j = c
  have hJ : J.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have hsum : ∑ j ∈ J, B.sign p.residual j s = ∑ _j ∈ J, B.sign p.residual k s := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold sign
    rw [hc j (Finset.mem_filter.mp hj).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hJ).ne') hn

variable {w : p.Weyl} {s : A (B.P p.residual).I} {ε : (B.group p.residual).X}
    {z : p.Class → ℂ}

private theorem shifted_scalar (c : p.Class)
    (hz : R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (ε : (B.group p.residual).X) :
    R.shifted p w s ε c = z c • TensorProduct.map (U.signed w).toLinearMap
      (((B.group p.residual).model c.val).representation ε) := by
  unfold shifted
  rw [show (R.extension p w _ c).toLinearMap = _ from hz]
  apply TensorProduct.ext'
  intro v y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, GeneralLinear.inducing,
    GeneralLinear.Twists.levi, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
    Induction.BinaryTensor.external_tmul, map_one, Module.End.one_apply, LinearEquiv.refl_apply,
    TensorProduct.map_tmul]

private theorem det_covariance
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (hcompat : R.DetCompatible p w s ε) (he : B.C.kind (B.P p.residual).group = .evenO) :
    B.S.ComponentTests (B.P p.residual).group ∧
    ∃ (t : B.S.DetTwist (B.P p.residual).group) (a : t.PacketAction (B.packet p.residual)),
      ∀ j, z ((B.packet p.residual).toSupport (a.perm j)) =
        parityCharacter ((B.P p.residual).family.det s) * z ((B.packet p.residual).toSupport j) := by
  obtain ⟨tests, det, t, a, h⟩ := hcompat he
  refine ⟨tests, t, a, fun j => ?_⟩
  let c := (B.packet p.residual).toSupport j
  let d := (B.packet p.residual).toSupport (a.perm j)
  obtain ⟨e, heq, hcomm⟩ := h j
  let ρ := ((B.group p.residual).model d.val).representation
  let E : (B.group p.residual).model d.val ≃ₗ[ℂ] (B.group p.residual).model d.val :=
    { toLinearMap := ρ ε
      invFun := ρ ε⁻¹
      left_inv := ρ.inv_self_apply ε
      right_inv := ρ.self_inv_apply ε }
  let T := TensorProduct.congr (U.signed w) (e.trans E)
  let χ := parityCharacter ((B.P p.residual).family.det s)
  have eq (v) : z d • T v = (χ * z c) • T v := by
    induction v using TensorProduct.inductionOn with
    | add v u hv hu => rw [map_add, smul_add, hv, hu, smul_add]
    | tmul v u =>
      have e1 := hcomm (v ⊗ₜ[ℂ] u)
      rw [shifted_scalar c (hz c), shifted_scalar d (hz d)] at e1
      simp only [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_coe, heq, det, TensorProduct.tmul_smul, smul_smul] at e1
      rw [mul_comm χ]
      exact e1.symm
  have := CharacterSeparation.nontrivial_of_isIrreducible (R.inducing_simple p c)
  obtain ⟨v, hv⟩ := exists_ne (0 : R.linear.tensor p ⊗[ℂ] (B.group p.residual).model c.val)
  exact smul_left_injective ℂ (show T v ≠ 0 from fun h0 => hv (T.injective
    (h0.trans (map_zero T).symm))) (eq v)

private theorem trace_eval
    (hz : ∀ c, R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (z c))
    (ε : (B.group p.residual).X) (f : SchwartzBruhat (R.linear.tuples p))
    (hf : F.glTrace U w f = 1) (h : SchwartzBruhat (B.group p.residual).X) :
    F.trace w s ε f h = (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
      ∑ j, B.sign p.residual j (B.P p.residual).sArthur *
        (z ((B.packet p.residual).toSupport j) *
          (B.group p.residual).theta ((B.packet p.residual).label j) h) := by
  let := F.countGL
  let := F.countRes
  unfold LeviFactors.trace
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (_ * ·) ?_
  let c := (B.packet p.residual).toSupport j
  dsimp only
  rw [shifted_scalar c (hz c), twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul]
  unfold LeviFactors.glTrace at hf
  rw [twisted_tensor (R.linear.glGroup p) (B.group p.residual) (R.linear.product p)
    ((B.group p.residual).model c.val).representation (R.linear.product_admissible p)
    c.val.property (R.inducing_admissible p c), hf, one_mul, twisted_translate]
  rfl

/-- Recover the scalar at one residual representative and one signed permutation. -/
theorem LeviFactors.scalarAt_sign (hl : R.SignedLifts p U)
    (hs : ∀ j, Function.Involutive (U.θ (p.gl j))) (he : D.ECR2 p.residual)
    (hp : F.ProductIdentity U w s) {c : p.Class} {k : (B.packet p.residual).Occ}
    (hk : (B.packet p.residual).toSupport k = c)
    (hc : ∀ j, (B.packet p.residual).toSupport j = c →
      (B.packet p.residual).pairing j = (B.packet p.residual).pairing k) :
    R.ScalarAt p U w ((B.P p.residual).family.centralRelations.mkQ s) c (B.sign p.residual k s) := by
  obtain ⟨ε, _, hcompat, htest⟩ := hp
  obtain ⟨f, hf⟩ := F.gl_test_one hl hs w
  choose z hz using fun d => (leviSigned R p U hl d (R.inducing_admissible p d) (R.inducing_simple p d)).2.1 w
    ((B.P p.residual).family.centralRelations.mkQ s)
  have hg := full_character (B := B) (x := p.residual) s z (det_covariance hz hcompat)
  have hall : ∀ h, (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
      ∑ j, B.sign p.residual j (B.P p.residual).sArthur *
        (z ((B.packet p.residual).toSupport j) *
          (B.group p.residual).theta ((B.packet p.residual).label j) h) =
      B.S.distribution (B.P p.residual) (B.packet p.residual) s h := by
    apply hg
    intro h hh
    obtain ⟨n, k, hm, hsum, hprod⟩ := htest h hh
    have rel : ECR.Parabolic.TensorRelation (B.packet p.residual) (D.E p.residual s) n := by
      by_cases h1 : n = 1
      · rw [ECR.Parabolic.TensorRelation, ite_eq_left h1]
        exact he s
      · exact hsum h1
    rw [← trace_eval F hz ε f hf, hprod, hf, one_mul]
    exact rel.apply hh hm
  have eq := recover (B := B) (x := p.residual) s z hall c (weight_ne hk hc)
    (B.sign p.residual k s) (fun j hj => by unfold sign; rw [hc j hj])
  rw [← eq]
  exact hz c

/-- Supported tests and residual ECR2 determine the extension on each unambiguous fibre. -/
theorem leviSignedTrace : LeviSignedTraceStatement := by
  intro W _ _ K B D R x p U F hl hs he hp c k hk hc
  have hall (w a) : R.ScalarAt p U w a c ((B.packet p.residual).pairing k a) := by
    obtain ⟨s, rfl⟩ := (B.P p.residual).family.centralRelations.mkQ_surjective a
    exact F.scalarAt_sign hl hs he (hp w s) hk hc
  have h := leviSigned R p U hl c (R.inducing_admissible p c) (R.inducing_simple p c)
  exact ⟨hall, h.2.2.1, h.2.2.2 k hk hall⟩

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
