import Langlands.Endoscopy.Weighted.EllipticLiftFiniteness
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof
import Mathlib.Algebra.Polynomial.Roots

/-! # Finiteness of elliptic lifts in the full parameter coset -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {X : EndoscopicLifts (DualTorus D)} {P : PlacedInduction D Γ X}

/-- Remove a factor in the fixed ambient centre so the translation belongs to
both fixed Levi centres. This works before imposing ellipticity on the lift. -/
private theorem lift_representative (hS : X.StandardLevis) (hP : P.Twisted ∨ P.Ordinary)
    (q : X.toLiftCoset.Lift) : ∃ z : X.fixedM, z.val ∈ X.M' ∧
      QuotientGroup.mk (X.s * z.val) = q.val := by
  obtain ⟨z, hz⟩ := q.property
  have hC := (ellipticLiftCenters D Γ).2 X P hS
  rcases hP with ht | ho
  · have hprod := (leviCenterProduct D _ _ hS.original).2.2.2
    have hm : z.val ∈ X.fixedG ⊔ dualNeutral D X.fixedM := hprod.le z.property
    obtain ⟨g, hg, u, hu, he⟩ := Subgroup.mem_sup.mp hm
    refine ⟨⟨u, dualNeutral_le D _ hu⟩, ?_, ?_⟩
    · rw [(hC.1 ht).2.1] at hu
      exact dualNeutral_le D _ hu
    · change QuotientGroup.mk (X.s * u) = q.val
      rw [← hz, ← he, QuotientGroup.eq, mul_comm g u, ← mul_assoc, inv_mul_cancel_left]
      exact hg
  · exact ⟨z, (hC.2 ho).1 (X.fixedM_le z.property), hz⟩

/-- Evaluation at a twist-fixed point turns the orbit sum into a power. -/
private theorem eval_diagramNorm {θ : D.datum.Aut} {z : DualTorus D}
    (hz : dualAction D θ z = z) (n : ℕ) (y : D.Y) :
    z (ofAdd (diagramNorm (D := D) θ n y)) = z (ofAdd y) ^ n := by
  have hstep (x : D.Y) : z (ofAdd (diagramTwist (D := D) θ x)) = z (ofAdd x) := by
    have h := DFunLike.congr_fun hz (ofAdd (θ.coweightEquiv.symm x))
    rw [dualAction_apply, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hpow (i : ℕ) : z (ofAdd ((diagramTwist (D := D) θ ^ i) y)) = z (ofAdd y) := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih => rw [pow_succ', LinearEquiv.mul_apply, hstep, ih]
  induction n with
  | zero => simp [diagramNorm]
  | succ n ih =>
    unfold diagramNorm at *
    rw [Finset.sum_range_succ, ofAdd_add, map_mul, ih, hpow, pow_succ]

/-- The power equation has only finitely many complex unit solutions. -/
private theorem finite_power_values {n : ℕ} (hn : 0 < n) (c : ℂˣ) :
    Finite {x : ℂˣ // x ^ n = c} := by
  classical
  let f : {x : ℂˣ // x ^ n = c} → ↥(Polynomial.nthRootsFinset n (c : ℂ)) :=
    fun x => ⟨x.val, (Polynomial.mem_nthRootsFinset hn _).mpr (by
      rw [← Units.val_pow_eq_pow_val, x.property])⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))

/-- Keep the value exactly when it satisfies the power equation. -/
private def rootEntry (n : ℕ) (c x : ℂˣ) : Option {u : ℂˣ // u ^ n = c} := by
  classical
  exact if h : x ^ n = c then some ⟨x, h⟩ else none

private theorem rootEntry_eq {n : ℕ} {c x y : ℂˣ} (hx : x ^ n = c)
    (he : rootEntry n c x = rootEntry n c y) : x = y := by
  classical
  unfold rootEntry at he
  rw [dite_eq_left hx] at he
  split at he
  · exact congrArg Subtype.val (Option.some.inj he)
  · contradiction

namespace LiftRootEquations

variable (E : LiftRootEquations P)

/-- The right hand side of the power equation for a translation. -/
private def constantTerm (α : D.I) : ℂˣ :=
  (X.s (ofAdd (diagramNorm (D := D) P.θ.val (E.period α) (D.datum.coroot α))) ^ 2)⁻¹

/-- Record the translation's values on ambient coroots satisfying the sign equation. -/
private def record (z : X.fixedM) (α : D.I) :
    Option {u : ℂˣ // u ^ (E.period α * 2) = E.constantTerm α} :=
  rootEntry _ _ (z.val (ofAdd (D.datum.coroot α)))

/-- Every coroot of the induced group has an ambient lift whose value is recorded. -/
private theorem recorded_coroot (q : X.toLiftCoset.Lift) (z : X.fixedM)
    (hz : QuotientGroup.mk (X.s * z.val) = q.val) (i : (P.Gs q).datum.I) :
    ∃ α : D.I, (P.Gs q).placement.characters (D.datum.coroot α) =
      (P.Gs q).datum.datum.coroot i ∧
      z.val (ofAdd (D.datum.coroot α)) ^ (E.period α * 2) = E.constantTerm α := by
  obtain ⟨α, hi, hsign⟩ := E.restriction q i
  refine ⟨α, hi, ?_⟩
  have hθ : dualAction D P.θ.val z.val = z.val := by
    exact (P.fixM.le z.property).2
  have h := hsign z hz
  rw [MonoidHom.mul_apply, eval_diagramNorm hθ, mul_pow, ← pow_mul] at h
  exact (mul_eq_one_iff_inv_eq.mp h).symm

/-- A quotient of two translations with the same record kills the induced
coroots. The centre intersection then supplies Galois fixedness. -/
private theorem div_mem_induced (hP : P.Twisted ∨ P.Ordinary) (q : X.toLiftCoset.Lift)
    {z w : X.fixedM} (hz : QuotientGroup.mk (X.s * z.val) = q.val)
    (hz' : z.val ∈ X.M') (hw' : w.val ∈ X.M') (he : E.record z = E.record w) :
    w.val / z.val ∈ X.induced q := by
  have hm : w.val / z.val ∈ P.M'.fixed := P.fixM'.le (X.M'.div_mem hw' hz')
  have ht : P.M'.torus = (P.Gs q).torus := by
    rcases hP with h | h <;> rw [h.torusM, h.torusG q]
  have ht' : w.val / z.val ∈ (P.Gs q).torus := by
    rw [← ht]
    exact (show P.M'.fixed ≤ P.M'.torus from Subgroup.map_le_range _ _) hm
  obtain ⟨x, hx⟩ := ht'
  have hc : x ∈ dualCentre (P.Gs q).datum := by
    intro i
    obtain ⟨α, hi, hval⟩ := E.recorded_coroot q z hz i
    have heval := rootEntry_eq hval (congrFun he α)
    rw [← hi]
    change (P.Gs q).placement.onTorus x (ofAdd (D.datum.coroot α)) = 1
    rw [hx, MonoidHom.div_apply, heval, div_self']
  have hmem : w.val / z.val ∈ (P.Gs q).center ⊓ P.M'.fixed := ⟨⟨x, hc, hx⟩, hm⟩
  rw [PlacedDual.center_inf_fixed (P.inducedLevi q) (E.agreement q)] at hmem
  exact (P.fixGs q).ge hmem.1

end LiftRootEquations

/-- Ellipticity also gives finite relative index for the subgroup by which
we take the parameter quotient. -/
private theorem fixed_relIndex (hP : P.Twisted ∨ P.Ordinary) (q : X.inducedElliptic) :
    X.fixedG.relIndex (X.induced q.val) ≠ 0 := by
  have he : X.G.relIndex (X.induced q.val) ≠ 0 := q.property
  rcases hP with h | h
  · obtain ⟨-, hM', hind⟩ := (inducedCenterIntersections D Γ).2 X P h
    rw [← Subgroup.inf_relIndex_right, hind q.val, hM'] at he
    exact mt (Subgroup.relIndex_eq_zero_of_le_left inf_le_left) he
  · rwa [← h.G]

/-- A family of distinct classes modulo `K` lying in a single translate of `H`
is finite if `K` has finite relative index in `H`. -/
private theorem finite_of_translate {T ι : Type} [CommGroup T] {K H : Subgroup T}
    (h : K.relIndex H ≠ 0) (a : ι → T) (b : T) (ha : ∀ i, a i / b ∈ H)
    (hi : Function.Injective fun i => (QuotientGroup.mk (a i) : T ⧸ K)) : Finite ι := by
  have : Finite (H ⧸ K.subgroupOf H) := Subgroup.index_ne_zero_iff_finite.mp h
  let f : ι → H ⧸ K.subgroupOf H := fun i => QuotientGroup.mk (⟨a i / b, ha i⟩ : H)
  refine Finite.of_injective f fun i j hij => hi ?_
  have hh := QuotientGroup.eq_iff_div_mem.mp hij
  change a i / b / (a j / b) ∈ K at hh
  rw [div_div_div_cancel_right] at hh
  exact QuotientGroup.eq_iff_div_mem.mpr hh

private theorem finite_by_fibres {A B : Type} [Finite B] (f : A → B)
    (h : ∀ q, Finite {p // f p = f q}) : Finite A := by
  have hf (y : B) : Finite {p // f p = y} := by
    rcases isEmpty_or_nonempty {p // f p = y} with hempty | ⟨⟨q, rfl⟩⟩
    · infer_instance
    · exact h q
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv f)

/-- Representatives in the initial fixed endoscopic centre for all lifts,
and finiteness of the elliptic classes in the full parameter coset. -/
theorem ellipticLiftFiniteness (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] :
    EllipticLiftFinitenessStatement D Γ := by
  intro X P hS hP E
  have hrep := lift_representative hS hP
  refine ⟨hrep, ?_⟩
  choose z hz' hz using hrep
  have hv (α : D.I) : Finite {u : ℂˣ // u ^ (E.period α * 2) = E.constantTerm α} :=
    finite_power_values (Nat.mul_pos (E.positive α) (by decide)) _
  let f := fun q : X.inducedElliptic => E.record (z q.val)
  apply finite_by_fibres f
  intro q
  refine finite_of_translate (fixed_relIndex hP q)
    (fun p => X.s * (z p.val.val).val) (X.s * (z q.val).val) ?_ ?_
  · intro p
    erw [mul_div_mul_left_eq_div]
    exact E.div_mem_induced hP q.val (hz q.val) (hz' q.val) (hz' p.val.val) p.property.symm
  · intro p r h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (hz p.val.val).symm.trans (h.trans (hz r.val.val))

end Langlands.Endoscopy.Weighted
