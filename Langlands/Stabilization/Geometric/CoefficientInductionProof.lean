import Langlands.Stabilization.Geometric.CoefficientInduction
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! Well-founded construction of the geometric coefficients on distribution bases. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- Evaluation of a distribution on a test through the coordinates in a basis. -/
private theorem evaluate_block {p : ζ.Part V} {J : Type*}
    (B : Module.Basis J ℂ (D.U p)) (d : D.U p) (f : T.space) :
    d.val f = ∑ j ∈ (B.repr d).support, B.repr d j * (B j).val f := by
  have h := congrArg (fun x : D.U p => x.val f) (B.repr.symm_apply_apply d).symm
  simpa only [B.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using h

/-- A distribution on a semisimple part vanishes on every test whose support
misses the locus of that part. -/
private theorem vanishes_away (p : ζ.Part V) (d : D.U p) (f : T.space)
    (h : Disjoint (T.support f) (ζ.locus V p)) : d.val f = 0 := by
  rw [evaluate_block (D.A p)]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  obtain ⟨C, _, hc, hv⟩ := D.supported ⟨p, i⟩
  apply hv f
  refine h.mono_right ?_
  rintro x ⟨c, hC, hx⟩
  exact ⟨_, D.liesOver ⟨p, i⟩, c, hc c hC, hx⟩

/-- The semisimple parts carrying a nonzero proper contribution are locally
finite, by discreteness of the lower coefficients and bounded preimages. -/
private theorem proper_parts (C : CoefficientFamilies D) (k : GeometricRange)
    (hd : C.LowerDiscrete k) (hb : ∀ e, (C.proper.aux e).BoundedPreimages) :
    T.LocallyFinite {p | C.properSum k p ≠ 0} := by
  let _ := C.proper.reps.finite
  intro X hX
  let parts := fun e => {p : ζ.Part V | ¬ Disjoint X (ζ.locus V p) ∧
    ∃ d i, C.lower k ⟨e, d⟩ ≠ 0 ∧ (C.proper.aux e).image d = some ⟨p, i⟩}
  have he (e) : (parts e).Finite := by
    obtain ⟨Y, hY, hy⟩ := hb e X hX
    let φ := fun d => ((C.proper.aux e).image d).map Sigma.fst
    have h := (hd e Y hY).image φ
    apply Set.Finite.of_finite_image (f := (some : ζ.Part V → Option (ζ.Part V)))
      _ (Option.some_injective _).injOn
    refine h.subset ?_
    rintro _ ⟨p, ⟨hm, d, i, hc, hi⟩, rfl⟩
    exact ⟨d, ⟨hc, hy d _ hi hm⟩, by simp [φ, hi]⟩
  refine (Set.finite_iUnion he).subset ?_
  rintro p ⟨hp, hm⟩
  have hf : C.lowerFibre k p ≠ 0 := by
    intro hz
    apply hp
    rw [CoefficientFamilies.properSum, CoefficientFibre.proper, hz, map_zero]
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hf
  exact Set.mem_iUnion.mpr ⟨x.val.1.1, hm, x.val.1.2, x.val.2,
    Finsupp.mem_support_iff.mp hx, x.property⟩

private theorem residual_discrete (C : CoefficientFamilies D) (k : GeometricRange)
    (h : T.LocallyFinite {p | C.residualCoordinates k p ≠ 0}) (Y) (hY : T.Bounded Y) :
    {d : ↥D.Δ | C.residualCoordinates k d.val.1 d.val.2 ≠ 0 ∧
      ¬ Disjoint Y (ζ.locus V d.val.1)}.Finite := by
  let J (p : ζ.Part V) := (Sigma.mk p : D.delta p → D.ΔE) ''
    (↑(C.residualCoordinates k p).support : Set (D.delta p))
  have hJ (p) : (J p).Finite := (C.residualCoordinates k p).support.finite_toSet.image _
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  apply ((h Y hY).biUnion fun p _ => hJ p).subset
  rintro _ ⟨d, ⟨hd, hm⟩, rfl⟩
  exact Set.mem_biUnion ⟨fun hz => hd (by rw [hz]; rfl), hm⟩
    ⟨d.val.2, Finsupp.mem_support_iff.mpr hd, rfl⟩

private theorem part_meets_test (p : ζ.Part V) (j : D.delta p) :
    ∃ f : T.space, ¬ Disjoint (T.support f) (ζ.locus V p) := by
  by_contra! h
  apply (D.B p).ne_zero j
  apply Subtype.ext
  apply LinearMap.ext
  exact fun f => vanishes_away p (D.B p j) f (h f)

private theorem fibre_finite (P : ProperTransfers D) (a : P.Pair → ℂ)
    (hb : ∀ e, (P.aux e).BoundedPreimages)
    (hd : ∀ e Y, (P.aux e).tests.Bounded Y →
      {d : ↥(P.aux e).basis.Δ | a ⟨e, d⟩ ≠ 0 ∧
        ¬ Disjoint Y ((P.aux e).character.locus V d.val.1)}.Finite)
    (p : ζ.Part V) : (Function.support fun x : P.Fibre p => a x.val.1).Finite := by
  let _ := P.reps.finite
  by_cases hx : Nonempty (P.Fibre p)
  case neg =>
    let _ := not_nonempty_iff.mp hx
    exact Set.toFinite _
  obtain ⟨f, hf⟩ := part_meets_test (D := D) p hx.some.val.2
  let J (e : P.reps.Index) := {d : ↥(P.aux e).basis.Δ |
    a ⟨e, d⟩ ≠ 0 ∧ ∃ j, (P.aux e).image d = some ⟨p, j⟩}
  have hJ (e) : (J e).Finite := by
    obtain ⟨Y, hY, hm⟩ := hb e (T.support f) ⟨{f}, by simp⟩
    apply (hd e Y hY).subset
    rintro d ⟨hd', j, hj⟩
    exact ⟨hd', hm d _ hj hf⟩
  have hinj : Function.Injective (fun x : P.Fibre p => x.val.1) := by
    rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
    change a = b at h
    subst b
    have he : (⟨p, j⟩ : D.ΔE) = ⟨p, l⟩ := Option.some.inj (hj.symm.trans hl)
    cases he
    rfl
  apply Set.Finite.of_finite_image _ hinj.injOn
  let K (e : P.reps.Index) : Set P.Pair := Sigma.mk e '' J e
  have hK (e) : (K e).Finite := (hJ e).image (fun d => (⟨e, d⟩ : P.Pair))
  apply (Set.finite_iUnion hK).subset
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_iUnion.mpr ⟨x.val.1.1, x.val.1.2, ⟨hx, x.val.2, x.property⟩, rfl⟩

private theorem residual_parts (C : CoefficientFamilies D) (k : GeometricRange)
    (hs : C.FormSupport k) : T.LocallyFinite {p | C.residualCoordinates k p ≠ 0} := by
  intro X hX
  have hp := proper_parts C k hs.2.1 hs.2.2
  apply ((hs.1 X hX).union (hp X hX)).subset
  rintro p ⟨h, hm⟩
  by_cases ha : C.invariant k p = 0
  · refine Or.inr ⟨fun he => h ?_, hm⟩
    simp [CoefficientFamilies.residualCoordinates, CoefficientFibre.stableCoeff,
      CoefficientFibre.residual, ha, he]
  · exact Or.inl ⟨ha, hm⟩

namespace CoefficientSystem

variable (S : CoefficientSystem.{u,v,w,r} F)

private theorem decreases (i : ↥S.settings) (e : (S.transfers i).reps.Index) :
    (S.next i e).val.G.inductionRank < i.val.G.inductionRank := by
  let H := ((S.transfers i).aux e).H
  change H.inductionRank < i.val.G.inductionRank
  unfold GlobalKGroup.inductionRank
  rcases ((S.transfers i).aux e).smaller H.nonempty.some i.val.G.nonempty.some with
    hlt | ⟨heq, hH, hG⟩
  · unfold H
    split_ifs <;> omega
  · rw [ite_eq_left hH, ite_eq_right hG, heq]
    omega

private abbrev Built (i : ↥S.settings) := {b : S.Lower i // S.Supported i b}

variable (i : ↥S.settings) (c : ∀ e, S.Built (S.next i e))

private def smallerFamily (e : (S.transfers i).reps.Index) :
    CoefficientFamilies.{u,v,w,r} ((S.transfers i).aux e).basis :=
  S.families (S.next i e) (c e).val

private def pullCoeff (k : GeometricRange) (x : (S.transfers i).Pair) : ℂ :=
  let E := (S.transfers i).aux x.1
  let B := S.smallerFamily i c x.1
  match k with
  | orbital => B.stable orbital E.quasiSplit x.2
  | elliptic => if E.basis.admissibleΔE x.2.val then B.stable elliptic E.quasiSplit x.2 else 0

private theorem pull_discrete (k : GeometricRange) (e : (S.transfers i).reps.Index)
    (Y) (hY : ((S.transfers i).aux e).tests.Bounded Y) :
    {d : ↥((S.transfers i).aux e).basis.Δ | S.pullCoeff i c k ⟨e, d⟩ ≠ 0 ∧
      ¬ Disjoint Y (((S.transfers i).aux e).character.locus i.val.V d.val.1)}.Finite := by
  apply (residual_discrete (S.smallerFamily i c e) k ((c e).property.2 k).2 Y hY).subset
  rintro d ⟨hd, hm⟩
  refine ⟨fun hz => hd ?_, hm⟩
  cases k with
  | orbital => exact hz
  | elliptic => simp [pullCoeff, CoefficientFamilies.stable, hz]

private def assemble (hs : S.Inputs) : S.Lower i where
  coeff := S.pullCoeff i c
  ell := {x | x.2.val ∈ (S.smallerFamily i c x.1).Δell}
  finite k := fibre_finite (S.transfers i) _ (hs i).2.2 (S.pull_discrete i c k)

private theorem assemble_supported (hs : S.Inputs) :
    S.Supported i (S.assemble i c hs) := by
  constructor
  · refine ⟨(hs i).2.1, ?_⟩
    rintro ⟨e, d⟩ h
    let E := (S.transfers i).aux e
    let B := S.smallerFamily i c e
    change (if E.basis.admissibleΔE d.val then B.stable elliptic E.quasiSplit d else 0) ≠ 0 at h
    split at h
    · rename_i ha
      have hb := ((coefficientRecursion B).2.2.2.2.2.2 (c e).property.1).1 d.val h
      exact ⟨⟨hb, d.property⟩, ha⟩
    · exact (h rfl).elim
  · intro k
    have h : (S.families i (S.assemble i c hs)).FormSupport k :=
      ⟨(hs i).1 k, S.pull_discrete i c k, (hs i).2.2⟩
    exact ⟨h, residual_parts _ _ h⟩

private def build (hs : S.Inputs) (j : ↥S.settings) : S.Built j :=
  let aux := fun e => build hs (S.next j e)
  ⟨S.assemble j aux hs, S.assemble_supported j aux hs⟩
termination_by j.val.G.inductionRank
decreasing_by exact S.decreases j _

private theorem solution (hs : S.Inputs) :
    S.IsSolution (fun j => (S.build hs j).val) := by
  intro j e
  change (S.problem j (S.build hs j).val).Uses e
    (S.families (S.next j e) (S.build hs (S.next j e)).val)
  rw [build.eq_1 S hs j]
  exact fun _ => ⟨Iff.rfl, rfl, rfl⟩

private theorem lower_ext {b b' : S.Lower i} (hc : b.coeff = b'.coeff)
    (he : b.ell = b'.ell) : b = b' := by
  cases b
  cases b'
  cases hc
  cases he
  rfl

private theorem induction_settings (Q : ↥S.settings → Prop)
    (step : ∀ j, (∀ e, Q (S.next j e)) → Q j) : ∀ j, Q j := by
  intro j
  apply (measure fun i : ↥S.settings => i.val.G.inductionRank).wf.induction j
  intro t ih
  exact step t fun e => ih _ (S.decreases t e)

private theorem unique {b b' : ∀ i, S.Lower i} (h : S.IsSolution b)
    (h' : S.IsSolution b') : b = b' := by
  funext j
  apply S.induction_settings (fun t => b t = b' t) _ j
  intro t ih
  have eq (e : (S.transfers t).reps.Index) :
      (S.problem t (b t)).Uses e (S.families (S.next t e) (b' (S.next t e))) := by
    rw [← ih e]
    exact h t e
  apply S.lower_ext
  · funext k x
    obtain ⟨e, d⟩ := x
    cases k with
    | orbital => exact (eq e d).2.1.trans (h' t e d).2.1.symm
    | elliptic => exact (eq e d).2.2.trans (h' t e d).2.2.symm
  · apply Set.ext
    rintro ⟨e, d⟩
    exact (eq e d).1.trans (h' t e d).1.symm

private theorem closure {b : ∀ i, S.Lower i} (h : S.IsSolution b) :
    CoefficientCase.ClosedUnderAuxiliaries (Set.range fun i => S.problem i (b i)) := by
  rintro _ ⟨j, rfl⟩ e
  exact ⟨S.families (S.next j e) (b (S.next j e)), ⟨S.next j e, rfl⟩, h j e⟩

end CoefficientSystem

theorem coefficientInduction : CoefficientInductionStatement.{u,v,w,r} := by
  intro F _ _ S
  refine ⟨S.decreases, ?_⟩
  intro hs
  have h := S.solution hs
  refine ⟨⟨_, h, fun _ hb => S.unique hb h⟩, ?_⟩
  intro b hb
  refine ⟨?_, S.closure hb, fun P => S.induction_settings (fun j => P (S.problem j (b j)))⟩
  rw [S.unique hb h]
  exact fun j => (S.build hs j).property

end Langlands.Stabilization.Geometric
