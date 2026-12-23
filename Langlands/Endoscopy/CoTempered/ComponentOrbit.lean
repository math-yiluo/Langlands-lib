import Langlands.Endoscopy.CoTempered.ComponentSaturation
import Langlands.Representation.Geometric.OpenSupportOrbitQuotient

/-! # Restriction to a fixed double coset and its outside action -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Induction Geometric Langlands.Aubert.Twisted Saturation
universe g i v r

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι)
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ G) (s : Finset ι) (hs : s.map C.action.a.toEmbedding = s)
    {Q : Subgroup H} (σ : Induction.SmoothRep.{0,g,r} ℂ Q)
    (q : (Langlands.SmoothRep.restrictSubgroup H A).representation.Equiv (smoothInduced Q σ.obj.ρ))
    (hq : ∀ f x, eval Q σ.obj.ρ (q f) (C.action.θ x) = 0 →
      eval Q σ.obj.ρ (q (A.representation D.ε f)) x = 0)
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q)
    {n : ℕ} (d : OrderedDoubleCosets Q (C.P s) n) (j : Fin n)
    (hj : IsFixed d C.action.θ j)

local notation "X" => opens d C.action.θ hQ
local notation "w" => d.representative j
local notation "t" => orderedFlag C A s hs q hQ d

include hs in
private theorem invariant (k : Fin (n + 1)) (p : C.P s) (x : LeftQuotient Q)
    (hx : x ∈ X k) : quotientRight Q p.val x ∈ X k := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  apply stable d C.action.θ hQ (fun z => (C.action.parabolic_of_eq hs z).symm) k p⁻¹ (y * p.val)
  rw [Subgroup.coe_inv, mul_inv_cancel_right]
  exact hx

/-- The open pair at a fixed label in the saturated filtration. -/
def fixedPair : OpenOrbitSupportPair Q (C.P s) w where
  lower := X j.castSucc
  upper := X j.succ
  lower_invariant := invariant C s hs hQ d _
  upper_invariant := invariant C s hs hQ d _
  lower_open := Saturation.isOpen d C.action.θ hQ _
  upper_open := Saturation.isOpen d C.action.θ hQ _
  lower_subset_upper := monotone d C.action.θ hQ (Fin.castSucc_le_succ j)
  difference := fixed_diff d C.action.θ hQ (fun z => (C.action.parabolic_of_eq hs z).symm)
    (involutive C) j hj

local notation "L" => fixedPair C s hs hQ d j hj

variable [CompactSpace (LeftQuotient Q)]

/-- Turn an upper-step vector into the corresponding compactly supported
section. -/
def upperSection (f : (t).subrepresentation j.succ) :
    (supportSubfunctor (R := ℂ) Q (C.P s) (L).upper (L).upper_invariant).representation σ :=
  ⟨⟨q f.val, (isClosed_quotientSupport Q σ.obj.ρ (q f.val)).isCompact⟩,
    fun x hx => Classical.byContradiction fun hn => hx (f.property x hn)⟩

theorem upperSection_surjective : Function.Surjective (upperSection C A s hs σ q hQ d j hj) := by
  intro f
  refine ⟨⟨q.symm f.val.val, ?_⟩, ?_⟩
  · intro x hx
    change eval Q σ.obj.ρ (q (q.symm f.val.val)) x = 0
    rw [Representation.Equiv.apply_symm_apply]
    exact Classical.byContradiction fun h => hx (f.property x h)
  · exact Subtype.ext (Subtype.ext (Representation.Equiv.apply_symm_apply q f.val.val))

variable [SigmaCompactSpace H] [T2Space H] (hcQ : IsClosed (Q : Set H))
    (hcP : IsClosed (C.P s : Set H))

local notation "E" => upperSection C A s hs σ q hQ d j hj
/-- The compact induction attached to the orbit. -/
abbrev orbitRep : Rep.{max g r} ℂ (C.P s) := (orbitPiece Q (C.P s) w).obj σ
local notation "O" => orbitRep C s σ d j

/-- Evaluation at the translates of the inverse representative, in the
compact induction model of the orbit. -/
def restrict : ((t).subrepresentation j.succ).toRepresentation.IntertwiningMap (O).ρ where
  toLinearMap := {
    toFun f := (((L).restriction hcQ hcP).app σ).hom (E f)
    map_add' f k := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext p
      change eval Q σ.obj.ρ (q (f.val + k.val)) ((w)⁻¹ * p.val) =
        eval Q σ.obj.ρ (q f.val) ((w)⁻¹ * p.val) + eval Q σ.obj.ρ (q k.val) ((w)⁻¹ * p.val)
      rw [map_add]
      rfl
    map_smul' c f := by
      refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun p => ?_)))
      change eval Q σ.obj.ρ (q (c • f.val)) ((w)⁻¹ * p.val) =
        c • eval Q σ.obj.ρ (q f.val) ((w)⁻¹ * p.val)
      rw [map_smul]
      rfl }
  isIntertwining' p := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun b => ?_)))
    change eval Q σ.obj.ρ (q.toIntertwiningMap
        ((Langlands.SmoothRep.restrictSubgroup H A).representation p.val f.val)) ((w)⁻¹ * b.val) =
      eval Q σ.obj.ρ (q f.val) ((w)⁻¹ * (b.val * p.val))
    rw [Representation.IntertwiningMap.isIntertwining _ _ q.toIntertwiningMap, ← mul_assoc]
    rfl

local notation "F" => restrict C A s hs σ q hQ d j hj hcQ hcP

theorem restrict_surjective : Function.Surjective (F) :=
  ((L).restriction_surjective hcQ hcP σ).comp (upperSection_surjective C A s hs σ q hQ d j hj)

omit [T2Space H] in
theorem restrict_kernel (f : (t).subrepresentation j.succ) :
    F f = 0 ↔ f.val ∈ (t).subrepresentation j.castSucc := by
  rw [show F f = (((L).restriction hcQ hcP).app σ).hom (E f) from rfl,
    ← (L).restriction_kernel hcQ hcP σ (E f)]
  exact ⟨fun h x hx => Classical.byContradiction fun h' => hx (h x h'),
    fun h x hx => Classical.byContradiction fun h' => hx (h x h')⟩

/-- The fixed support grade, before taking the Jacquet module. -/
def orbitEquiv : ((t).gradedRepresentation j).ρ.Equiv (O).ρ :=
  (t).gradedEquivOfSurjection j F (restrict_surjective C A s hs σ q hQ d j hj hcQ hcP)
    (restrict_kernel C A s hs σ q hQ d j hj hcQ hcP)

local notation "e" => orbitEquiv C A s hs σ q hQ d j hj hcQ hcP

theorem orbitEquiv_projection (f : (t).subrepresentation j.succ) (b : C.P s) :
    eval _ _ (e (((t).gradedProjection j).hom f)).val b =
      eval Q σ.obj.ρ (q f.val) ((w)⁻¹ * b.val) := rfl

include hj in
omit [CompactSpace (LeftQuotient Q)] [SigmaCompactSpace H] [T2Space H] in
/-- An invariant double coset allows a left and a right correction to the
chosen lift. -/
theorem exists_corrections :
    ∃ (y : Q) (a : C.P s), C.action.θ ((w)⁻¹) = y.val * ((w)⁻¹ * a.val) := by
  obtain ⟨a, ha⟩ := hj
  have hm : C.action.θ ((w)⁻¹) * ((w)⁻¹ * a.val)⁻¹ ∈ Q :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact ha)
  exact ⟨⟨_, hm⟩, a, (inv_mul_cancel_right _ _).symm⟩

/-- Action of the component on the orbit model. -/
def orbitOperator : Module.End ℂ (O) :=
  (e).toLinearEquiv.toLinearMap ∘ₗ (t).gradedEndomorphism (A.representation D.ε)
    (preserves_ordered C A s hs q hq hQ d) j ∘ₗ (e).symm.toLinearEquiv.toLinearMap

local notation "T" => orbitOperator C A s hs σ q hq hQ d j hj hcQ hcP

theorem orbitOperator_restrict (f : (t).subrepresentation j.succ) :
    T (F f) = F ((t).stepEndomorphism (A.representation D.ε)
      (preserves_ordered C A s hs q hq hQ d) j.succ f) := by
  change e ((t).gradedEndomorphism _ _ j ((e).symm (e (((t).gradedProjection j).hom f)))) = _
  rw [Representation.Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 1000000 in
/-- With `θ(w⁻¹) = y w⁻¹ a`, the outside operator acts on orbit functions
by the coefficient operator after the action of `y`, and the new argument
is `a θ(b)`. -/
theorem orbitOperator_eval (B : Module.End ℂ σ.obj)
    (hB : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))
    (y : Q) (a : C.P s) (ha : C.action.θ ((w)⁻¹) = y.val * ((w)⁻¹ * a.val))
    (k : O) (b : C.P s) :
    eval _ _ (T k).val b =
      B (σ.obj.ρ y (eval _ _ k.val (a * ⟨C.action.θ b.val,
        (C.action.parabolic_of_eq hs _).mp b.property⟩))) := by
  obtain ⟨f, rfl⟩ := restrict_surjective C A s hs σ q hQ d j hj hcQ hcP k
  rw [orbitOperator_restrict]
  change eval Q σ.obj.ρ (q (A.representation D.ε f.val)) ((w)⁻¹ * b.val) =
    B (σ.obj.ρ y (eval Q σ.obj.ρ (q f.val) ((w)⁻¹ * (a.val * C.action.θ b.val))))
  refine (hB f.val ((w)⁻¹ * b.val)).trans (congrArg B ?_)
  rw [map_mul, ha, mul_assoc, mul_assoc]
  exact eval_covariant Q σ.obj.ρ (q f.val) y _

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
