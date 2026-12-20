import Langlands.Ngo.Counting.CompletedCocycle
import Langlands.Ngo.Counting.CompletedPointDescentProof
import Langlands.Cohomology.Profinite.Dimension.Procyclic

/-! # Descent of Frobenius conjugators -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPoint
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel Endoscopy.TwistedConjugacy

universe u v w

section Unramified

variable {Γ : Type u} [Group Γ] {B : Type v} [Group B]
  [MulDistribMulAction Γ B] {I : Subgroup Γ} [I.Normal]
  {R : Type w} [Group R]

private lemma atOne (z : Cocycle Γ B) : z.val 1 = 1 := by
  have e := z.property 1 1
  rw [mul_one, one_smul] at e
  exact (mul_left_cancel ((mul_one _).trans e)).symm

private def trivialSubgroup (z : Cocycle Γ B) : Subgroup Γ where
  carrier := {g | z.val g = 1}
  one_mem' := atOne z
  mul_mem' := by
    intro x y hx hy
    change z.val (x*y) = 1
    rw [z.property, show z.val x = 1 from hx, show z.val y = 1 from hy, smul_one, mul_one]
  inv_mem' := by
    intro x hx
    have e := z.property x⁻¹ x
    rw [inv_mul_cancel, atOne, show z.val x = 1 from hx, smul_one, mul_one] at e
    exact e.symm

private def unramifiedValue (z : Cocycle Γ B) (hi : ∀ i : I, z.val i.val = 1)
    (g : Γ) : fixedGroup I B :=
  ⟨z.val g, fun i => by
    have hI : I.Normal := inferInstance
    have h := z.property g (g⁻¹ * i.val * g)
    rw [show g * (g⁻¹ * i.val * g) = i.val * g by group, z.property,
      hi i, hi ⟨_, hI.conj_mem' i.val i.property g⟩, one_mul, smul_one, mul_one] at h
    exact h⟩

private lemma evalPower (D : Γ) (j : fixedGroup I B →* R) (s : R ≃* R)
    (hs : ∀ a : fixedGroup I B, ∃ b, b.val = D • a.val ∧ j b = s (j a))
    (z : Cocycle Γ B) (hi : ∀ i : I, z.val i.val = 1) (n : ℕ) :
    j (unramifiedValue z hi (D^(n+1))) =
      j (unramifiedValue z hi D) * s (j (unramifiedValue z hi (D^n))) := by
  obtain ⟨b, hb, hb'⟩ := hs (unramifiedValue z hi (D^n))
  rw [← hb', ← map_mul]
  apply congrArg j
  apply Subtype.ext
  change z.val (D^(n+1)) = z.val D * b.val
  rw [pow_succ', z.property, hb]
  rfl

private lemma conjugatePower (D : Γ) (j : fixedGroup I B →* R) (s : R ≃* R)
    (hs : ∀ a : fixedGroup I B, ∃ b, b.val = D • a.val ∧ j b = s (j a))
    (z w : Cocycle Γ B) (hi : ∀ i : I, z.val i.val = 1) (hi' : ∀ i : I, w.val i.val = 1)
    (g : R) (hg : j (unramifiedValue w hi' D) = g⁻¹ * j (unramifiedValue z hi D) * s g)
    (n : ℕ) : j (unramifiedValue w hi' (D^n)) =
      g⁻¹ * j (unramifiedValue z hi (D^n)) * s^[n] g := by
  induction n with
  | zero =>
    rw [pow_zero, show unramifiedValue w hi' 1 = 1 from Subtype.ext (atOne w),
      show unramifiedValue z hi 1 = 1 from Subtype.ext (atOne z), map_one, iterate_zero_apply]
    group
  | succ n ih =>
    rw [evalPower D j s hs w hi', evalPower D j s hs z hi, hg, ih, map_mul, map_mul,
      map_inv, iterate_succ_apply']
    group

variable [TopologicalSpace Γ]

private lemma conjugatorPeriodic [IsTopologicalGroup Γ] [CompactSpace Γ]
    (D : Γ) (j : fixedGroup I B →* R) (s : R ≃* R)
    (hs : ∀ a : fixedGroup I B, ∃ b, b.val = D • a.val ∧ j b = s (j a))
    (z w : Cocycle Γ B) (hz : IsLocallyConstant z.val) (hw : IsLocallyConstant w.val)
    (hi : ∀ i : I, z.val i.val = 1) (hi' : ∀ i : I, w.val i.val = 1)
    (g : R) (hg : j (unramifiedValue w hi' D) = g⁻¹ * j (unramifiedValue z hi D) * s g) :
    ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n g := by
  obtain ⟨n, hn, hzn, hwn⟩ := ProfiniteCohomology.exists_pow_mem_of_isOpen
    (trivialSubgroup z ⊓ trivialSubgroup w) ((hz.isOpen_fiber 1).inter (hw.isOpen_fiber 1)) D
  have h := conjugatePower D j s hs z w hi hi' g hg n
  rw [show unramifiedValue w hi' (D^n) = 1 from Subtype.ext hwn,
    show unramifiedValue z hi (D^n) = 1 from Subtype.ext hzn, map_one, mul_one] at h
  exact ⟨n, hn, (inv_mul_eq_one.mp h.symm).symm⟩

omit [TopologicalSpace Γ] in
private lemma atLift (D : Γ) (j : fixedGroup I B →* R) (hj : Injective j) (s : R ≃* R)
    (hs : ∀ a : fixedGroup I B, ∃ b, b.val = D • a.val ∧ j b = s (j a))
    (z w : Cocycle Γ B) (hi : ∀ i : I, z.val i.val = 1) (hi' : ∀ i : I, w.val i.val = 1)
    (u : fixedGroup I B) :
    j (unramifiedValue w hi' D) = (j u)⁻¹ * j (unramifiedValue z hi D) * s (j u) ↔
    w.val D = u.val⁻¹ * z.val D * (D • u.val) := by
  obtain ⟨b, hb, hb'⟩ := hs u
  rw [← hb', ← map_inv, ← map_mul, ← map_mul, hj.eq_iff, Subtype.ext_iff,
    Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hb]
  rfl

omit [I.Normal] in
private lemma atAll (D : Γ) (hD : IsFrobeniusLift I D)
    (z w : Cocycle Γ B) (hz : IsLocallyConstant z.val) (hw : IsLocallyConstant w.val)
    (hi : ∀ i : I, z.val i.val = 1) (hi' : ∀ i : I, w.val i.val = 1)
    (u : fixedGroup I B) (hu : IsLocallyConstant (fun g : Γ => g • u.val))
    (hD' : w.val D = u.val⁻¹ * z.val D * (D • u.val)) :
    ∀ v : Γ, w.val v = u.val⁻¹ * z.val v * (v • u.val) := by
  have hpow (n : ℕ) : w.val (D^n) = u.val⁻¹ * z.val (D^n) * (D^n • u.val) := by
    induction n with
    | zero => rw [pow_zero, atOne, atOne, one_smul, mul_one, inv_mul_cancel]
    | succ n ih =>
      rw [pow_succ', w.property, z.property, hD', ih, smul_mul', smul_mul', smul_inv', mul_smul]
      group
  suffices eq : w.val = fun v => u.val⁻¹ * z.val v * (v • u.val) from congrFun eq
  apply Langlands.IsLocallyConstant.eq_of_eqOn_dense hw
    (((IsLocallyConstant.const u.val⁻¹).mul hz).mul hu) hD.1
  rintro _ ⟨n, i, rfl⟩
  change w.val (D^n * i.val) = u.val⁻¹ * z.val (D^n * i.val) * ((D^n * i.val) • u.val)
  rw [w.property, z.property, hi i, hi' i, smul_one, mul_one, mul_one, mul_smul,
    show i.val • u.val = u.val from u.property i, hpow]

private theorem detectsEquivalence [IsTopologicalGroup Γ] [CompactSpace Γ]
    (D : Γ) (hD : IsFrobeniusLift I D)
    (ha : ∀ x : B, IsLocallyConstant (fun g : Γ => g • x))
    (j : fixedGroup I B →* R) (hj : Injective j) (s : R ≃* R)
    (hs : ∀ a : fixedGroup I B, ∃ b, b.val = D • a.val ∧ j b = s (j a))
    (hp : ∀ g, (∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n g) ↔ ∃ u, j u = g)
    (z w : Cocycle Γ B) (hz : IsLocallyConstant z.val) (hw : IsLocallyConstant w.val)
    (hi : ∀ i : I, z.val i.val = 1) (hi' : ∀ i : I, w.val i.val = 1) :
    ∃ a b : fixedGroup I B, a.val = z.val D ∧ b.val = w.val D ∧
      (Quotient.mk (cohomologySetoid Γ B) z = Quotient.mk _ w ↔
        ∃ g, j b = g⁻¹ * j a * s g) ∧
      ∀ g, j b = g⁻¹ * j a * s g →
        ∃! u : fixedGroup I B, j u = g ∧
          ∀ v : Γ, w.val v = u.val⁻¹ * z.val v * (v • u.val) := by
  let a := unramifiedValue z hi D
  let b := unramifiedValue w hi' D
  have descend (g : R) (hg : j b = g⁻¹ * j a * s g) :
      ∃! u : fixedGroup I B, j u = g ∧
        ∀ v : Γ, w.val v = u.val⁻¹ * z.val v * (v • u.val) := by
    obtain ⟨u, rfl⟩ := (hp g).mp (conjugatorPeriodic D j s hs z w hz hw hi hi' g hg)
    exact ⟨u, ⟨rfl, atAll D hD z w hz hw hi hi' u (ha u.val)
      ((atLift D j hj s hs z w hi hi' u).mp hg)⟩, fun _ h => hj h.1⟩
  refine ⟨a, b, rfl, rfl, ⟨?_, ?_⟩, descend⟩
  · intro e
    obtain ⟨x, hx⟩ := Quotient.exact e
    have hfix : x ∈ fixedGroup I B := by
      intro i
      have h := hx i.val
      rw [hi i, hi' i, mul_one] at h
      exact (inv_mul_eq_one.mp h.symm).symm
    let u : fixedGroup I B := ⟨x, hfix⟩
    exact ⟨j u, (atLift D j hj s hs z w hi hi' u).mpr (hx D)⟩
  · rintro ⟨g, hg⟩
    obtain ⟨u, ⟨_, hu⟩, _⟩ := descend g hg
    exact Quotient.sound ⟨u.val, hu⟩

end Unramified

private theorem algebraicOrbit (F K : Type u) [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (x : G.affinePoints (CommAlgCat.of F K)) :
    IsLocallyConstant (fun g : Gal(K/F) => g • x) := by
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => coordinates F G K x)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have ho := E.fixingSubgroup_isOpen.preimage
    (show Continuous (fun t => g⁻¹ * t) from continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (x := g) (by simp)] with t ht
  have he : (g⁻¹ * t) • x = x := by
    apply (coordinates F G K).injective
    ext a
    change coordinates F G K (conjugate F K G (g⁻¹ * t) x) a = _
    rw [coordinates_conjugate]
    exact DFunLike.congr_fun (hfix _ ht PUnit.unit) a
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (g • ·) he

set_option maxHeartbeats 1400000 in
/-- Two unramified cocycles are cohomologous exactly when their completed
Frobenius values are conjugate, with descent of every conjugator. -/
theorem completedCocycle : CompletedCocycleStatement.{u} := by
  intro F _ _ _ _ G _ _ K Γ I L B
  have ha := algebraicOrbit F K G
  refine ⟨ha, ?_⟩
  intro Fr hFr σ s j hj
  have hd := (completedPointDescent F G).2 j hj
  obtain ⟨hs, hp, _⟩ := hd.2.1 Fr hFr
  exact detectsEquivalence Fr ((completedPoints F).2 Fr hFr).1 ha j hd.1 s hs hp

end Langlands.Ngo.Counting
