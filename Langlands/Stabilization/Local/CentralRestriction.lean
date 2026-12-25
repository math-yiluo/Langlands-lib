import Langlands.Stabilization.Local.MatrixParameter
import Langlands.Stabilization.Local.DualTwistProof
import Langlands.Topology.ComplexCharacterExtension

/-! # Central representatives modulo the connected fixed torus -/

namespace Langlands.Stabilization.Local.MatrixParameter

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted DualTwist TwistedTerms Multiplicative

variable (D : BasedDatum) (θ : basedAutomorphisms D.datum D.base)

private theorem prescribe (v : D.simple → ℂˣ) :
    ∃ t : DualTorus D, ∀ i : D.simple, t (ofAdd (D.datum.coroot i)) = v i := by
  let B := D.base.flip.toWeightBasisInt
  let f := B.constr ℤ (fun i => Additive.ofMul (v i))
  let j := (D.datum.corootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative
  have hj : Function.Injective j := fun _ _ h => congrArg ofAdd (Subtype.ext (congrArg toAdd h))
  obtain ⟨t, ht⟩ := Topology.exists_complex_character_extension j hj
    f.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨t, fun i => ?_⟩
  have hi : B i = D.datum.corootSpanMem ℤ i :=
    Subtype.ext (D.base.flip.coe_toWeightBasisInt_apply i)
  change (t.comp j) (ofAdd (D.datum.corootSpanMem ℤ i)) = _
  rw [ht, ← hi]
  change (f (B i)).toMul = _
  rw [show f _ = _ from B.constr_basis ℤ _ i]
  rfl

private theorem on_coroot (t : DualTorus D) (i : D.simple) :
    dualAction D θ.val t (ofAdd (D.datum.coroot i)) =
      t (ofAdd (D.datum.coroot ((perm D θ).symm i))) := by
  rw [dualAction_apply, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply]
  rfl

private theorem cycle (t : DualTorus D) {m : ℕ} (hm : θ.val ^ m = 1) :
    (∏ j ∈ Finset.range m, dualAction D (θ.val ^ j) t) ∈ (difference D θ).ker := by
  let f (j : ℕ) := dualAction D (θ.val ^ j) t
  have he (j : ℕ) : dualAction D θ.val (f j) = f (j + 1) := by
    unfold f
    rw [pow_succ', map_mul]
    rfl
  have h0 : f 0 = f m := by unfold f; rw [pow_zero, hm]
  rw [mem_fixed]
  change dualAction D θ.val (∏ j ∈ Finset.range m, f j) = _
  rw [map_prod]
  simp_rw [he]
  apply mul_right_cancel (b := f 0)
  rw [← Finset.prod_range_succ', Finset.prod_range_succ, h0]

private theorem root (n : ℕ) (hn : 0 < n) (a : ℂˣ) : ∃ y : ℂˣ, y ^ n = a := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) hn
  have h : y ≠ 0 := fun hz => a.ne_zero (by rw [← hy, hz, zero_pow hn.ne'])
  exact ⟨Units.mk0 y h, Units.ext hy⟩

/-- For a pinned twist of finite order, if `t / θ(t)` lies in the dual centre,
then `t` is congruent to a central element modulo the connected fixed torus:
its class in the first quotient lies in `U`. -/
theorem central_representative (hθ : IsOfFinOrder θ.val) (t : DualTorus D)
    (ht : difference D θ t ∈ dualCentre D) : project D θ t ∈ U D θ := by
  obtain ⟨m, hm, he⟩ := hθ.exists_pow_eq_one
  let K := (difference D θ).ker
  let A := K.map (project D θ)
  have : Finite A := finite_image D θ K le_rfl
  let n := Nat.card A
  choose r hr using root (m * n) (Nat.mul_pos hm Nat.card_pos)
  let v (i : D.simple) := t (ofAdd (D.datum.coroot i))
  obtain ⟨y, hy⟩ := prescribe D (fun i => r (v i))
  have hinv (i : D.simple) : v ((perm D θ).symm i) = v i := by
    have h : t (ofAdd (D.datum.coroot i)) / dualAction D θ.val t (ofAdd (D.datum.coroot i)) = 1 :=
      ht i
    rw [on_coroot] at h
    exact (div_eq_one.mp h).symm
  have eval (j : ℕ) (i : D.simple) :
      dualAction D (θ.val ^ j) y (ofAdd (D.datum.coroot i)) = r (v i) := by
    induction j generalizing i with
    | zero => rw [pow_zero, map_one, MulAut.one_apply]; exact hy i
    | succ j ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply, on_coroot, ih, hinv]
  let s := ∏ j ∈ Finset.range m, dualAction D (θ.val ^ j) y
  let a : A := ⟨project D θ s, ⟨s, cycle D θ y he, rfl⟩⟩
  have ha : project D θ s ^ n = 1 := congrArg Subtype.val (show a ^ n = 1 from pow_card_eq_one')
  refine ⟨t / s ^ n, ?_, ?_⟩
  · rw [dualCentre_eq_latticeAnnihilator]
    change _ ∈ latticeAnnihilator (Submodule.span ℤ (Set.range D.datum.coroot)).toAddSubgroup
    rw [← D.base.span_int_coroot_support, mem_latticeAnnihilator_span]
    rintro _ ⟨i, hi, rfl⟩
    let j : D.simple := ⟨i, hi⟩
    change v j / (s ^ n) (ofAdd (D.datum.coroot j)) = 1
    apply div_eq_one.mpr
    rw [MonoidHom.pow_apply, show s _ = (r (v j)) ^ m by
      unfold s
      rw [MonoidHom.finsetProd_apply]
      simp only [eval, Finset.prod_const, Finset.card_range]]
    rw [← pow_mul, hr]
  · have hs : project D θ (s ^ n) = 1 := (map_pow (project D θ) s n).trans ha
    exact (map_div (project D θ) t (s ^ n)).trans (by rw [hs, div_one])

end Langlands.Stabilization.Local.MatrixParameter
