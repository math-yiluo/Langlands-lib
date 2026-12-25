import Langlands.Stabilization.Global.HeckeNormalization

/-! # Change of local normalization on the rows of adelic transfer: proof

`heckeNormalization` proves `HeckeNormalizationStatement`. A finite set of
finite places containing the support of the scalars exists because the scalars
are one almost everywhere. At a level containing the support, the product of
the block scalars is the global product, which is one. Each rescaled row is the
scalar multiple of the original row, so the product functional of the rescaled
rows at a finite set of blocks is the product of the block scalars times the
original one, and the finite matching equations agree whenever that product is
one. Local transfer existence is preserved by scaling the witness, the
determination condition only involves the regular indices, and the unit matches
are unchanged since the scalars outside the level are one. For transfer tests
whose bad set contains the support, these facts give `Valid`, the same
predicate `IsMatch` and hence the same `transfer`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Langlands.FiniteTensor Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global
open Spectral Spectral.AdelicTwist.Stability

universe v w

namespace HeckeNormalization

/-- Rescaling the factor functionals rescales the product functional by the
product of the scalars. -/
private theorem productFunctional_smul {X : Type*} [Fintype X] {V : X → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (c : X → ℂ)
    (ℓ : ∀ i, Module.Dual ℂ (V i)) :
    productFunctional (fun i => c i • ℓ i) = (∏ i, c i) • productFunctional ℓ := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, productFunctional_tprod, LinearMap.smul_apply,
    smul_eq_mul, Finset.prod_mul_distrib]

variable {F : Type} [Field F] [NumberField F] (e : Place F → ℂˣ)

/-- The blocks of a level: the joint infinite block and the finite places of the level. -/
private theorem blocks_places (V : Finset (FinitePlace F)) :
    blocks (places V) = Finset.insertNone V := by
  ext i
  cases i with
  | none => simp
  | some p => simp [places]

/-- The product of the block scalars of a level is the product of `e` over its places. -/
private theorem prod_blocks (V : Finset (FinitePlace F)) :
    ∏ i ∈ blocks (places V), scalar e i = ∏ u ∈ places V, e u := by
  rw [blocks_places, Finset.prod_insertNone, places, Finset.prod_disjSum]
  rfl

omit [NumberField F] in
/-- A finite set containing the finite support of `e`. -/
private theorem exists_contains (h : HasFiniteProduct e 1) : ∃ V, Contains e V := by
  have hfin : (Sum.inr ⁻¹' Function.mulSupport e : Set (FinitePlace F)).Finite :=
    Set.Finite.preimage Sum.inr_injective.injOn h.1
  refine ⟨hfin.toFinset, fun p hp => ?_⟩
  by_contra hne
  exact hp ((Set.Finite.mem_toFinset hfin).mpr hne)

omit [NumberField F] in
/-- A level above one containing the support also contains it. -/
private theorem contains_mono {V W : Finset (FinitePlace F)} (hV : Contains e V) (h : V ⊆ W) :
    Contains e W :=
  fun p hp => hV p fun hpV => hp (h hpV)

/-- Outside the blocks of a level containing the support, the scalars are one. -/
private theorem scalar_eq_one {V : Finset (FinitePlace F)} (hV : Contains e V) :
    ∀ i ∉ blocks (places V), scalar e i = 1
  | none, hi => absurd (none_mem_blocks _) hi
  | some p, hi => hV p fun hp =>
      hi ((some_mem_blocks _ p).mpr (Finset.inr_mem_disjSum.mpr hp))

/-- At a level containing the support the block scalars have product one. -/
private theorem prod_scalar (h : HasFiniteProduct e 1) {V : Finset (FinitePlace F)}
    (hV : Contains e V) : ∏ i ∈ blocks (places V), scalar e i = 1 := by
  rw [prod_blocks, ← finprod_eq_prod_of_mulSupport_subset e ?_, h.2]
  rintro (u | p) hu
  · simp [places]
  · by_contra hp
    exact hu (hV p fun hpV => hp (by simpa [places] using hpV))

/-- The same holds for every larger finite set of blocks. -/
private theorem prod_scalar_of_subset (h : HasFiniteProduct e 1) {V : Finset (FinitePlace F)}
    (hV : Contains e V) {S : Finset (Block F)} (hS : blocks (places V) ⊆ S) :
    ∏ i ∈ S, scalar e i = 1 := by
  rw [← Finset.prod_subset hS fun i _ hi => scalar_eq_one e hV i hi, prod_scalar e h hV]

variable {A B : OrbitalFamily.{0,0,0} (Block F)} (R : MatchingFamily A B)

/-- Each rescaled row is the scalar multiple of the original row. -/
private theorem row_rows (i : Block F) (j : (R.atPlace i).regular) :
    ((rows e R).atPlace i).row j = (scalar e i : ℂ) • (R.atPlace i).row j :=
  map_smul (Finsupp.linearCombination ℂ (A.atPlace i).orbital) (scalar e i : ℂ)
    ((R.atPlace i).coeff j)

private theorem row_rows_apply (i : Block F) (j : (R.atPlace i).regular) (x : A.Local i) :
    ((rows e R).atPlace i).row j x = (scalar e i : ℂ) * (R.atPlace i).row j x := by
  rw [row_rows]
  rfl

/-- On a finite set of blocks whose scalars have product one, the finite matching
equations are unchanged. -/
private theorem matchesAt_rows {S : Finset (Block F)} (hS : ∏ i ∈ S, scalar e i = 1)
    (x : A.At S) (y : B.At S) : (rows e R).MatchesAt S x y ↔ R.MatchesAt S x y := by
  have hc : ∏ i : S, (scalar e i : ℂ) = 1 := by
    rw [Finset.prod_coe_sort S (fun i => (scalar e i : ℂ)), ← Units.coe_prod, hS, Units.val_one]
  unfold MatchingFamily.MatchesAt
  show (∀ j : ∀ i : S, (R.atPlace i).regular, B.orbitalAt S (fun i => (j i).val) y =
      productFunctional (fun i : S => ((rows e R).atPlace i).row (j i)) x) ↔ _
  refine forall_congr' fun j => ?_
  have hrow : (fun i : S => ((rows e R).atPlace i).row (j i)) =
      fun i : S => (scalar e i : ℂ) • (R.atPlace i).row (j i) :=
    funext fun i => row_rows e R i (j i)
  rw [hrow, productFunctional_smul, hc, one_smul]

/-- Local transfer existence is unchanged: scale the witness. -/
private theorem existsMatches_rows (i : Block F) :
    ((rows e R).atPlace i).ExistsMatches ↔ (R.atPlace i).ExistsMatches := by
  have hc : (scalar e i : ℂ) ≠ 0 := (scalar e i).ne_zero
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h f
    refine ⟨(scalar e i : ℂ)⁻¹ • g, fun j => ?_⟩
    calc (B.atPlace i).orbital j.val ((scalar e i : ℂ)⁻¹ • g)
        = (scalar e i : ℂ)⁻¹ * (B.atPlace i).orbital j.val g := map_smul _ _ _
      _ = (scalar e i : ℂ)⁻¹ * ((scalar e i : ℂ) * (R.atPlace i).row j f) :=
          congrArg (fun z => (scalar e i : ℂ)⁻¹ * z) ((hg j).trans (row_rows_apply e R i j f))
      _ = (R.atPlace i).row j f := inv_mul_cancel_left₀ hc _
  · intro h f
    obtain ⟨g, hg⟩ := h f
    refine ⟨(scalar e i : ℂ) • g, fun j => ?_⟩
    calc (B.atPlace i).orbital j.val ((scalar e i : ℂ) • g)
        = (scalar e i : ℂ) * (B.atPlace i).orbital j.val g := map_smul _ _ _
      _ = (scalar e i : ℂ) * (R.atPlace i).row j f := congrArg (fun z => (scalar e i : ℂ) * z) (hg j)
      _ = ((rows e R).atPlace i).row j f := (row_rows_apply e R i j f).symm

/-- Where the scalar is one, the local matching relation is unchanged. -/
private theorem matchesLocal_rows {i : Block F} (hi : scalar e i = 1) (x : A.Local i)
    (y : B.Local i) : (rows e R).MatchesLocal i x y ↔ R.MatchesLocal i x y := by
  have hrow (j : (R.atPlace i).regular) :
      ((rows e R).atPlace i).row j x = (R.atPlace i).row j x := by
    rw [row_rows_apply, hi, Units.val_one, one_mul]
  exact ⟨fun h j => (h j).trans (hrow j), fun h j => (h j).trans (hrow j).symm⟩

/-- The transfer inputs are unchanged when the scalars outside `E` are one. -/
private theorem inputs_rows {E : Finset (Block F)} (hE : ∀ i ∉ E, scalar e i = 1) :
    (rows e R).Inputs E ↔ R.Inputs E := by
  constructor
  · intro h
    exact ⟨fun i => (existsMatches_rows e R i).mp (h.existsMatches i), fun i => h.determines i,
      fun i hi => (matchesLocal_rows e R (hE i hi) _ _).mp (h.unit i hi)⟩
  · intro h
    exact ⟨fun i => (existsMatches_rows e R i).mpr (h.existsMatches i), fun i => h.determines i,
      fun i hi => (matchesLocal_rows e R (hE i hi) _ _).mpr (h.unit i hi)⟩

/-- The restricted tensor matches are unchanged: compare at the witnessing stage. -/
private theorem matches_rows (h : HasFiniteProduct e 1) {V : Finset (FinitePlace F)}
    (hV : Contains e V) (f : A.Test (blocks (places V))) (g : B.Test (blocks (places V))) :
    (rows e R).Matches f g ↔ R.Matches f g :=
  exists_congr fun W => exists_congr fun x => exists_congr fun y =>
    and_congr Iff.rfl (and_congr (matchesAt_rows e R (prod_scalar_of_subset e h hV W.2) x y)
      Iff.rfl)

end HeckeNormalization

open HeckeNormalization

/-- Product-one rescaling of the local matching rows preserves the matching
equations, the transfer inputs, the matches of transfer tests at every level and
the transferred trace. -/
theorem heckeNormalization : HeckeNormalizationStatement.{v, w} := by
  intro F _ _ e h
  refine ⟨exists_contains e h, fun V hV => ⟨prod_scalar e h hV, fun {A B} R =>
    ⟨fun x y => matchesAt_rows e R (prod_scalar e h hV) x y, inputs_rows e R (scalar_eq_one e hV),
      matches_rows e R h hV⟩⟩, ?_⟩
  intro G J _ _ _ _ D D' K K' ram I S H M hM
  have hvalid : Valid e M :=
    ⟨(inputs_rows e M.rows (scalar_eq_one e hM)).mpr M.inputs,
      fun V hV x y => matchesAt_rows e M.rows (prod_scalar e h (contains_mono e hM hV)) x y⟩
  have hmatch : ∀ V f g, (HeckeNormalization.change e M hvalid).IsMatch V f g ↔ M.IsMatch V f g :=
    fun V f g => and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun hV =>
      exists_congr fun x => exists_congr fun y =>
        and_congr Iff.rfl (and_congr (hvalid.matchesAt V hV x y) Iff.rfl)))
  have heq : (HeckeNormalization.change e M hvalid).IsMatch = M.IsMatch :=
    funext fun V => funext fun f => funext fun g => propext (hmatch V f g)
  refine ⟨hvalid, hmatch, fun a f => ?_⟩
  exact congrArg (fun P : Finset (FinitePlace F) → D.Test → D'.Test → Prop =>
    if hP : ∃ V g, P V f g then
      ∑' ν, ∑' c, S.trace (S.part a hP.choose ν c) hP.choose_spec.choose
    else 0) heq

end Langlands.Stabilization.Global
