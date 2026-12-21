import Langlands.Endoscopy.Global.OrbitalTensor
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # From local matching rows to a restricted tensor transfer -/

noncomputable section

open Langlands.Endoscopy.SimultaneousTransfer Langlands.RestrictedTensor Langlands.FiniteTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

universe w u v

variable {ι : Type w} {A B : OrbitalFamily.{w,u,v} ι}

/-- Rows of local matching in the prescribed Haar coordinates. -/
structure MatchingFamily (A B : OrbitalFamily.{w,u,v} ι) where
  atPlace : ∀ i, Matching (A.atPlace i) (B.atPlace i)

namespace MatchingFamily

variable (M : MatchingFamily A B)

def MatchesLocal (i : ι) (x : A.Local i) (y : B.Local i) : Prop :=
  ∀ j : (M.atPlace i).regular, (B.atPlace i).orbital j.val y = (M.atPlace i).row j x

/-- All products of strongly regular rows, extended by linearity. -/
def MatchesAt (V : Finset ι) (f : A.At V) (g : B.At V) : Prop :=
  ∀ j : ∀ i : V, (M.atPlace i).regular,
    B.orbitalAt V (fun i => (j i).val) g =
      productFunctional (fun i : V => (M.atPlace i).row (j i)) f

/-- Include finite matches by the reference tests and saturate by stable orbital equivalence. -/
def Matches {E : Finset ι} (f : A.Test E) (g : B.Test E) : Prop :=
  ∃ (V : Index E) (x : A.At V.1) (y : B.At V.1), f = A.includeAt V x ∧
    M.MatchesAt V.1 x y ∧ B.Equivalent g (B.includeAt V y)

theorem matchesAt_tprod_iff {V : Finset ι} (x : ∀ i : V, A.Local i) (y : ∀ i : V, B.Local i) :
    M.MatchesAt V (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) ↔
      ∀ j : ∀ i : V, (M.atPlace i).regular,
        (∏ i : V, (B.atPlace i).orbital (j i).val (y i)) = ∏ i : V, (M.atPlace i).row (j i) (x i) := by
  simp only [MatchesAt, OrbitalFamily.orbitalAt_tprod, productFunctional_tprod]

theorem matchesAt_tprod {V : Finset ι} {x : ∀ i : V, A.Local i} {y : ∀ i : V, B.Local i}
    (h : ∀ i : V, M.MatchesLocal i (x i) (y i)) :
    M.MatchesAt V (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) :=
  (M.matchesAt_tprod_iff x y).mpr fun j => Finset.prod_congr rfl (fun i _ => h i (j i))

theorem matches_includeAt {E : Finset ι} {V : Index E} {x : A.At V.1} {y : B.At V.1}
    (h : M.MatchesAt V.1 x y) : M.Matches (A.includeAt V x) (B.includeAt V y) :=
  ⟨V, x, y, rfl, h, (B.classOf_eq_iff _ _).mp rfl⟩

theorem matches_pure {E : Finset ι} (V : Index E) {x : ∀ i : V.1, A.Local i}
    {y : ∀ i : V.1, B.Local i} (h : ∀ i : V.1, M.MatchesLocal i (x i) (y i)) :
    M.Matches (pure E A.unit V x) (pure E B.unit V y) :=
  M.matches_includeAt (V := V) (M.matchesAt_tprod h)

/-- Local existence, stable determination on strongly regular rows and the unit lemma. -/
structure Inputs (E : Finset ι) : Prop where
  existsMatches : ∀ i, (M.atPlace i).ExistsMatches
  determines : ∀ i, (M.atPlace i).Determines
  unit : ∀ i ∉ E, M.MatchesLocal i (A.unit i) (B.unit i)

variable {M} {E : Finset ι}

namespace Inputs

variable (H : M.Inputs E)

def localMap (i : ι) : A.LocalQ i →ₗ[ℂ] B.LocalQ i :=
  (transferDescent _ _ _ (H.existsMatches i) (H.determines i)).choose

theorem localMap_spec (i : ι) : (M.atPlace i).IsTransfer (H.localMap i) :=
  (transferDescent _ _ _ (H.existsMatches i) (H.determines i)).choose_spec.1

theorem matchesLocal_iff (i : ι) (x : A.Local i) (y : B.Local i) :
    M.MatchesLocal i x y ↔ (B.atPlace i).classOf y = H.localMap i ((A.atPlace i).classOf x) := by
  constructor
  · intro h
    exact (H.determines i).eq_of_eval_eq fun j => (h j).trans (H.localMap_spec i x j).symm
  · intro h j
    change (B.atPlace i).eval j.val ((B.atPlace i).classOf y) = _
    rw [h, H.localMap_spec i x j]

theorem localMap_unit (i : ι) (hi : i ∉ E) : H.localMap i (A.unitQ i) = B.unitQ i :=
  ((H.matchesLocal_iff i _ _).mp (H.unit i hi)).symm

def transferAt (V : Finset ι) : A.AtQ V →ₗ[ℂ] B.AtQ V :=
  PiTensorProduct.map (fun i : V => H.localMap i)

def transfer : A.Q E →ₗ[ℂ] B.Q E :=
  mapWithBound E E A.unitQ B.unitQ H.localMap E (Finset.Subset.refl _) H.localMap_unit

@[simp] theorem transfer_includeAtQ (V : Index E) (x : A.AtQ V.1) :
    H.transfer (A.includeAtQ V x) = B.includeAtQ V (H.transferAt V.1 x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, transferAt, PiTensorProduct.map_tprod]
    exact congrArg (c • ·) (mapWithBound_pure_of_subset E E A.unitQ B.unitQ H.localMap E
      (Finset.Subset.refl _) H.localMap_unit V V.2 v)
  | add y z hy hz => simp only [map_add, hy, hz]

theorem matchesAt_iff (V : Finset ι) (x : A.At V) (y : B.At V) :
    M.MatchesAt V x y ↔ B.classAt V y = H.transferAt V (A.classAt V x) := by
  let L (i : V) (j : (M.atPlace i).regular) := (B.atPlace i).eval j.val
  have source (j : ∀ i : V, (M.atPlace i).regular) :
      productFunctional (fun i : V => L i (j i)) (H.transferAt V (A.classAt V x)) =
        productFunctional (fun i : V => (M.atPlace i).row (j i)) x := by
    rw [transferAt, productFunctional_map, OrbitalFamily.classAt, productFunctional_map]
    congr 2
    funext i
    exact LinearMap.ext (fun a => H.localMap_spec i a (j i))
  have target (j : ∀ i : V, (M.atPlace i).regular) :
      productFunctional (fun i : V => L i (j i)) (B.classAt V y) =
        B.orbitalAt V (fun i => (j i).val) y := productFunctional_map _ _ _
  constructor
  · intro h
    apply sub_eq_zero.mp
    refine productFunctional_separates L ?_ _ ?_
    · intro i z hz
      apply (H.determines i).eq_of_eval_eq
      intro j
      rw [map_zero]
      exact hz j
    · intro j
      rw [map_sub, target, source, h, sub_self]
  · intro h j
    rw [← target, h, source]

include H in
theorem exists_at (V : Finset ι) (x : A.At V) : ∃ y, M.MatchesAt V x y := by
  obtain ⟨y, hy⟩ := B.classAt_surjective V (H.transferAt V (A.classAt V x))
  exact ⟨y, (H.matchesAt_iff V _ _).mpr hy⟩

theorem matches_iff (x : A.Test E) (y : B.Test E) :
    M.Matches x y ↔ B.classOf E y = H.transfer (A.classOf E x) := by
  constructor
  · rintro ⟨V, f, g, rfl, h, hy⟩
    rw [(B.classOf_eq_iff _ _).mpr hy, OrbitalFamily.classOf_includeAt,
      OrbitalFamily.classOf_includeAt, transfer_includeAtQ, (H.matchesAt_iff _ _ _).mp h]
  · intro h
    obtain ⟨V, f, rfl⟩ := exists_of E A.unit x
    obtain ⟨g, hg⟩ := H.exists_at V.1 f
    refine ⟨V, f, g, rfl, hg, (B.classOf_eq_iff _ _).mp ?_⟩
    change B.classOf E y = H.transfer (A.classOf E (A.includeAt V f)) at h
    rw [h, OrbitalFamily.classOf_includeAt, OrbitalFamily.classOf_includeAt,
      transfer_includeAtQ, (H.matchesAt_iff _ _ _).mp hg]

/-- Transfer on tests with values in the stable quotient. -/
def onTests : A.Test E →ₗ[ℂ] B.Q E := H.transfer.comp (A.classOf E)

include H

theorem exists_match (x : A.Test E) : ∃ y, M.Matches x y := by
  obtain ⟨y, hy⟩ := B.classOf_surjective E (H.onTests x)
  exact ⟨y, (H.matches_iff _ _).mpr hy⟩

theorem matches_iff_equivalent {x : A.Test E} {y : B.Test E}
    (hy : M.Matches x y) (z : B.Test E) : M.Matches x z ↔ B.Equivalent z y := by
  rw [H.matches_iff, ← B.classOf_eq_iff, (H.matches_iff _ _).mp hy]

theorem unique_transfer (L : A.Q E →ₗ[ℂ] B.Q E)
    (h : ∀ x y, M.Matches x y → B.classOf E y = L (A.classOf E x)) : L = H.transfer := by
  apply LinearMap.ext
  intro a
  obtain ⟨x, rfl⟩ := A.classOf_surjective E a
  obtain ⟨y, hy⟩ := H.exists_match x
  exact (h x y hy).symm.trans ((H.matches_iff x y).mp hy)

/-- With nonzero stable unit classes, transfer can also be read back at a given stage. -/
theorem matches_includeAt_iff (hn : ∀ i ∉ E, B.unitQ i ≠ 0)
    (V : Index E) (x : A.At V.1) (y : B.At V.1) :
    M.Matches (A.includeAt V x) (B.includeAt V y) ↔ M.MatchesAt V.1 x y := by
  rw [H.matches_iff, OrbitalFamily.classOf_includeAt, OrbitalFamily.classOf_includeAt,
    transfer_includeAtQ, H.matchesAt_iff]
  exact (of_injective E B.unitQ hn V).eq_iff

/-- The finite transfer with adjoined units agrees with the original finite transfer. -/
theorem transferAt_transition {V W : Index E} (h : V ≤ W) (x : A.AtQ V.1) :
    H.transferAt W.1 (transition A.unitQ h x) =
      transition B.unitQ h (H.transferAt V.1 x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, transition_tprod, transferAt, PiTensorProduct.map_tprod]
    congr 2
    funext i
    by_cases hi : i.val ∈ V.1
    · simp [extend, hi]
    · simpa [extend, hi] using H.localMap_unit i (fun hE => hi (V.2 hE))
  | add a b ha hb => simp only [map_add, ha, hb]

theorem matchesAt_transition {V W : Index E} (h : V ≤ W) {x : A.At V.1} {y : B.At V.1}
    (hm : M.MatchesAt V.1 x y) :
    M.MatchesAt W.1 (transition A.unit h x) (transition B.unit h y) := by
  have step (C : OrbitalFamily.{w,u,v} ι) (a : C.At V.1) :
      C.classAt W.1 (transition C.unit h a) = transition C.unitQ h (C.classAt V.1 a) := by
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul, transition_tprod, OrbitalFamily.classAt, PiTensorProduct.map_tprod]
      congr 2
      funext i
      by_cases hi : i.val ∈ V.1 <;> simp [extend, hi, OrbitalFamily.unitQ]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [H.matchesAt_iff, step, step, H.transferAt_transition h, (H.matchesAt_iff _ _ _).mp hm]

/-- Different exceptional bounds give the same local quotient map by uniqueness. -/
theorem localMap_eq {F : Finset ι} (K : M.Inputs F) (i : ι) :
    H.localMap i = K.localMap i := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (A.atPlace i).kernel.mkQ_surjective x
  exact (H.determines i).eq_of_eval_eq fun j =>
    (H.localMap_spec i y j).trans (K.localMap_spec i y j).symm

theorem preserves : ∀ᶠ i in Filter.cofinite, H.localMap i (A.unitQ i) = B.unitQ i := by
  apply Filter.eventually_cofinite.mpr
  exact E.finite_toSet.subset fun i hi => by
    by_contra hn
    exact hi (H.localMap_unit i hn)

theorem transfer_eq_map : H.transfer =
    RestrictedTensor.map E E A.unitQ B.unitQ H.localMap H.preserves :=
  (map_eq_mapWithBound _ _ _ _ _ _ E (Finset.Subset.refl E) H.localMap_unit).symm

/-- Canonical changes of exceptional set intertwine the two transfer maps. -/
theorem change_transfer {F : Finset ι} (K : M.Inputs F) :
    (change E F B.unitQ B.unitQ (Filter.Eventually.of_forall fun _ => rfl)).toLinearMap.comp
        H.transfer = K.transfer.comp
      (change E F A.unitQ A.unitQ (Filter.Eventually.of_forall fun _ => rfl)).toLinearMap := by
  rw [H.transfer_eq_map, K.transfer_eq_map, change_natural E F E F A.unitQ A.unitQ B.unitQ B.unitQ
    (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
    H.localMap H.preserves H.preserves]
  have hm : H.localMap = K.localMap := funext (H.localMap_eq K)
  simp only [hm]

end Inputs
end MatchingFamily
end Langlands.Endoscopy.Global
