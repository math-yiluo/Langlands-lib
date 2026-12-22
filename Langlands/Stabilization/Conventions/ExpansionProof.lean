import Langlands.Stabilization.Conventions.ExpansionStatement
import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Coefficient.ArthurDeterminantProof
import Langlands.Endoscopy.Data.StandardOutKernelProof
import Langlands.Stabilization.Coefficient.ComparisonProof
import Mathlib.Tactic.NormNum

/-! # The geometric recursion and endoscopic sums at the identity twist -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Global Langlands.Stabilization.Geometric Ordinary Coefficient
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open Multiplicative Representation

universe u v w r

section

private theorem separate {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    (x y : X) (eq : ∀ f : Multiplicative X →* ℂˣ, f (ofAdd x) = f (ofAdd y)) : x = y := by
  let b := Module.Free.chooseBasis ℤ X
  apply b.ext_elem
  intro i
  let z : ℂˣ := Units.mk0 2 (by norm_num)
  let f : Multiplicative X →* ℂˣ := {
    toFun a := z ^ (b.repr (toAdd a) i)
    map_one' := by simp
    map_mul' a c := by simp [zpow_add] }
  have h : (2 : ℂ) ^ (b.repr x i) = 2 ^ (b.repr y i) := by
    simpa [f, z] using congrArg Units.val (eq f)
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  exact Complex.ofReal_injective (by simpa using h)

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : MatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L.untwisted a}

private theorem untwisted_action (A : GlobalData F D) : A.θ = 1 := by
  apply LinearEquiv.ext
  intro x
  have hs : Function.Surjective A.G.splitMap :=
    (Submodule.mkQ_surjective _).comp (Coinvariants.mk_surjective A.G.ρ)
  obtain ⟨m, rfl⟩ := hs x
  rw [A.descends]
  have : Module.Finite ℤ (Coinvariants A.G.ρ) := Coinvariants.instFinite A.G.ρ
  apply separate
  intro f
  obtain ⟨z, hz⟩ := A.G.eval.surjective (f.comp A.G.splitMap.toAddMonoidHom.toMultiplicative)
  obtain ⟨y, hy, h⟩ := A.twist z
  change y.val = 1 * z.val * 1⁻¹ at hy
  have hyz : y = z := Subtype.ext (by simpa using hy)
  specialize h m
  rw [hyz, hz] at h
  exact h.symm

/-- The connected centralizer argument uses only the ambient twist, so also
applies when the auxiliary cocycle is merely locally trivial. -/
private theorem mem_dual_of_commute_untwisted (hR : L.IsReductiveModel)
    (D : EndoscopicDatum L.untwisted a)
    {g : ComplexGL L.untwisted.n} (hg : g ∈ L.untwisted.dual)
    (hc : ∀ z : ComplexGL L.untwisted.n, z ∈ D.dual → z * g = g * z) : g ∈ D.dual := by
  let s : ComplexGL L.n := D.s
  have hs : s ∈ L.dual := by
    have h : s * (1 : ComplexGL L.n)⁻¹ ∈ L.dual := D.s_mem
    simpa using h
  obtain ⟨Q, mu, s', hs'L, hmu, hs'Q, hiff⟩ :=
    StandardOutKernel.exists_elliptic_replacement hR.1 hs D.semisimple
  obtain ⟨H, hH, hle, hs'H⟩ :=
    StandardOutKernel.exists_compact_subgroup_of_elliptic hR.1 Q mu hmu hs'L hs'Q
  have hset : {x : ComplexGL L.n | x ∈ L.dual ∧ s' * x = x * s'} =
      {x : ComplexGL L.n | x ∈ L.dual ∧ s * x = x * s} := by
    ext x
    exact and_congr_right fun _ => (hiff x).symm
  have hmem : ∀ x : ComplexGL L.n,
      x ∈ D.dual ↔ x ∈ connectedComponentIn {x | x ∈ L.dual ∧ s' * x = x * s'} 1 := by
    intro x
    rw [hset]
    exact D.mem_dual_iff
  refine (hmem g).2 (hR.mem_connectedCentralizer_of_compact H hH hle hs'H hg fun x hx => ?_)
  exact (hc x ((hmem x).2 hx)).symm

private theorem kernel_untwisted (hR : L.IsReductiveModel) : D.outKernel = D.dual := by
  refine le_antisymm (fun x hx => ?_) D.dual_le_outKernel
  obtain ⟨hxaut, h, hh, hconj⟩ := hx
  have hhL : h ∈ L.dual := D.dual_le hh
  have hxL : x ∈ L.dual := hxaut.1
  have hg : h⁻¹ * x ∈ D.dual := by
    refine mem_dual_of_commute_untwisted hR D
      (L.dual.mul_mem (L.dual.inv_mem hhL) hxL) fun z hz => ?_
    have h1 := hconj z hz
    calc z * (h⁻¹ * x) = h⁻¹ * (h * z * h⁻¹) * x := by group
      _ = h⁻¹ * (x * z * x⁻¹) * x := by rw [h1]
      _ = h⁻¹ * x * z := by group
  simpa using D.dual.mul_mem hh hg

private theorem weight_eq (cmp : MWArthurCoefficientStatement.{u}) (A : GlobalData F D)
    (hL : L.IsReductiveModel) (hD : HasDiagonalCartan D.dual) :
    mwCoefficient A = arthurCoefficient A := by
  obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := cmp A hL hD
  obtain ⟨_, _, _, _, _, _, hs⟩ := arthurDeterminant A
  exact he.mpr ⟨(hs (Or.inl (untwisted_action A))).1,
    Subgroup.relIndex_eq_one.mpr ((kernel_untwisted (D := D) hL).le.trans le_sup_left)⟩

end

private theorem eval_part {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{0,u,w,r} D) (q : C.proper.reps.Index → ℚ)
    (h : ∀ e, (C.proper.aux e).MatchesBasis)
    (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space)
    (hg : ∀ e, (C.proper.aux e).Match f (g e)) (k : GeometricRange) (p : ζ.Part V) :
    ((withEllipticWeights C q).properSum k p).val f = transferredPart C q k p g := by
  change (CoefficientFibre.proper C.pullback (fun x => (q x.val.1.1 : ℂ))
    (C.lowerFibre k p)).val f = _
  rw [CoefficientFibre.proper, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, LinearMap.sum_apply, transferredPart]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := h x.val.1.1 f (g x.val.1.1) (hg x.val.1.1) x.val.1.2
  rw [x.property] at hx
  rw [hx, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

theorem expansion_of_comparison (cmp : MWArthurCoefficientStatement.{u}) :
    TrivialTwistExpansionStatement.{u,v,w,r} := by
  constructor
  · intro F _ _ G Z ζ V T D C R A hL hD M B
    let _ := R.group
    let _ := R.topology
    let _ := R.localGroup
    let _ := R.localTopology
    have hw : (fun e => mwCoefficient (A e)) = fun e => arthurCoefficient (A e) :=
      funext fun e => weight_eq cmp (A e) hL (hD e)
    have hMB : M = B := congrArg (withEllipticWeights C) hw
    rw [hMB, hw]
    exact ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩,
      eval_part C (fun e => arthurCoefficient (A e))⟩
  · intro F _ _ W _ _ L T a D A hL hD I hT S hS f g hg B m P
    have hm (e : T.Datum) : m e = B.coeff e * B.transferValue hT S e f := by
      change (mwCoefficient (A e) : ℂ) * S e (g e) =
        (arthurCoefficient (A e) : ℂ) * T.transferValue hT S e f
      rw [weight_eq cmp (A e) hL (hD e), T.transferValue_eq (hS e) (hg e)]
    have hp : B.endoscopicSum hT S f = P :=
      Finset.sum_congr rfl fun e _ => (hm e).symm
    refine ⟨Finset.sum_congr rfl fun e _ => hm e, hp, ?_, ?_⟩
    · exact congrArg (fun x => I f - x) hp
    · exact congrArg (fun x => x + T.self.elim 0 (fun _ => I f - x)) hp

/-- The comparison of geometric coefficients and endoscopic sums at the identity
twist, from the global comparison `mwArthurCoefficient`. -/
theorem trivialTwistExpansion : TrivialTwistExpansionStatement.{u,v,w,r} :=
  expansion_of_comparison mwArthurCoefficient

open scoped Classical in
/-- In both geometric ranges the semisimple parts assemble to the proper
contribution on matching tests, with the MW weights. -/
theorem trivialTwistGeometricForms :
  ∀ {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{0,u,w,r} D),
    let R := C.proper.reps
    letI := R.group
    letI := R.topology
    letI := R.localGroup
    letI := R.localTopology
    ∀ (A : ∀ e, GlobalData F (R.datum e).datum),
      R.L.IsReductiveModel → (∀ e, HasDiagonalCartan (R.datum e).datum.dual) →
      let M := withEllipticWeights C (fun e => mwCoefficient (A e))
      let B := withEllipticWeights C (fun e => arthurCoefficient (A e))
      (∀ e, (C.proper.aux e).MatchesBasis) →
      ∀ (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space),
        (∀ e, (C.proper.aux e).Match f (g e)) → ∀ k,
          let P := ∑ᶠ p, transferredPart C (fun e => mwCoefficient (A e)) k p g
          D.blockSum (B.properSum k) f = P ∧
          D.blockSum (M.properSum k) f = P ∧
          (∀ h, B.residualForm k h f = C.invariantForm k f - P) ∧
          B.endoscopicForm k f =
            if G.toMultipleGroup.IsQuasiSplit then C.invariantForm k f else P := by
  intro F _ _ G Z ζ V T D C R A hL hD M B h f g hg k P
  let _ := R.group
  let _ := R.topology
  let _ := R.localGroup
  let _ := R.localTopology
  obtain ⟨_, _, hs, he⟩ := (trivialTwistExpansion.{u,0,w,r}).1 C A hL hD
  have hb : D.blockSum (B.properSum k) f = P :=
    congrArg finsum (funext (he h f g hg k))
  have hm : M.properSum k = B.properSum k := funext fun p => (hs k p).1
  refine ⟨hb, by rw [hm, hb], ?_, ?_⟩
  · intro hq
    rw [CoefficientFamilies.residualForm, hb]
    rfl
  · rw [CoefficientFamilies.endoscopicForm, hb]
    rfl

end Langlands.Stabilization.Conventions
