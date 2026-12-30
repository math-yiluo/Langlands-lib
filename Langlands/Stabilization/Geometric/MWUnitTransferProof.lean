import Langlands.Stabilization.Geometric.MWUnitTransfer

/-! # Transfer on adjoining locally matching tests -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor Langlands.FiniteTensor
open scoped Classical

universe u

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric Descent.GeometricCoefficients

section Tensor

variable {ι : Type} {V W : Finset ι}

private theorem product_transition {A : ι → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Module ℂ (A i)] (h : V ⊆ W) (a : ∀ i, A i)
    (L : ∀ i : W, Module.Dual ℂ (A i)) (x : Stage ℂ A V) :
    productFunctional L (transition a h x) =
      productFunctional (fun i : V => L ⟨i.val, h i.property⟩) x *
        ∏ i : {i : W // i.val ∉ V}, L i.val (a i.val) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, transition_tprod, productFunctional_tprod, smul_eq_mul, mul_assoc]
    rw [← (splitIndex h).prod_comp (fun i : W => L i (extend a v i)), Fintype.prod_sum_type]
    congr 2
    · apply Finset.prod_congr rfl
      intro i _
      change L ⟨i.val, h i.property⟩ (extend a v ⟨i.val, h i.property⟩) = _
      simp [extend, i.property]
    · apply Finset.prod_congr rfl
      intro i _
      change L i.val (extend a v i.val) = _
      simp [extend, i.property]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_mul]

variable {A B : OrbitalFamily.{0,0,0} ι} (M : MatchingFamily A B)

private theorem add_matches (h : V ⊆ W) {x : A.At V} {y : B.At V}
    (a : ∀ i, A.Local i) (b : ∀ i, B.Local i) (m : M.MatchesAt V x y)
    (hm : ∀ i ∈ W, i ∉ V → M.MatchesLocal i (a i) (b i)) :
    M.MatchesAt W (transition a h x) (transition b h y) := by
  intro j
  unfold OrbitalFamily.orbitalAt
  rw [product_transition (A := B.Local) h b (fun i : W => (B.atPlace i).orbital (j i).val) y,
    product_transition (A := A.Local) h a (fun i : W => (M.atPlace i).row (j i)) x]
  exact congrArg₂ (· * ·) (m fun i => j ⟨i.val, h i.property⟩)
    (Finset.prod_congr rfl fun i _ => hm _ i.val.property i.property (j i.val))

private theorem zero_match (h : V ⊆ W) (x : A.At V) (a : ∀ i, A.Local i)
    (hm : ∃ i ∈ W, i ∉ V ∧ M.MatchesLocal i (a i) 0) :
    M.MatchesAt W (transition a h x) 0 := by
  obtain ⟨i, hi, hn, hz⟩ := hm
  intro j
  rw [map_zero, product_transition (A := A.Local) h a (fun i : W => (M.atPlace i).row (j i)) x]
  have hv := hz (j ⟨i, hi⟩)
  rw [map_zero] at hv
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨⟨i, hi⟩, hn⟩ : {i : W // i.val ∉ V})) hv.symm,
    mul_zero]

end Tensor

namespace Geometric.RealizedTransfer

variable {F : Type} [Field F] [NumberField F] {L : Setting F} {Z : GlobalCentralTorus L.G}
    {ζ : Z.Character} {V W : Finset (Place F)} {T : GeometricTests ζ W}
    {D : DistributionBasis ζ W T} {c : ProperClass L W} {R : RealizedTransfer D c}
    {h : V ⊆ W} {t : T.space} {g : R.tests.space}

/-- Local matches on the added blocks preserve the original matching equations. -/
theorem WithUnits.matches (H : R.WithUnits h t g) : R.Match t g := by
  obtain ⟨x, y, a, b, m, hm, hs, ht⟩ := H
  exact ⟨transition a (blocks_mono h) x, transition b (blocks_mono h) y, hs,
    ⟨R.good, add_matches R.data.matrix.family (blocks_mono h) a b m hm⟩, ht⟩

/-- One added block matching zero annihilates every extended source row. -/
theorem WithZero.matches (H : R.WithZero h t) : R.Match t 0 := by
  obtain ⟨x, a, hs, hm⟩ := H
  refine ⟨transition a (blocks_mono h) x, 0, hs,
    ⟨R.good, zero_match R.data.matrix.family (blocks_mono h) x a hm⟩, ?_⟩
  simp

end Geometric.RealizedTransfer

/-- Both constructions in realized coordinates induce auxiliary matching. -/
theorem Geometric.AuxiliaryTransfer.UnitLift.matches
    {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)} {h : V ⊆ W}
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ W} {D : DistributionBasis ζ W T}
    {E : AuxiliaryTransfer D} {t : T.space} {g : E.tests.space}
    (H : UnitLift h E t g) : E.Match t g := by
  cases H with
  | old R e H => exact H.matches
  | newDatum R e H => exact H.matches

/-- Construct the ordinary restriction using the local conditions on the added tests. -/
theorem mwUnitTransfer : MWUnitTransferStatement.{u} := by
  intro F _ _ V S A H P i O f t r
  refine ⟨⟨r.invariant, r.σ, r.weight, r.extend, r.lower,
    fun j => (r.old j).matches, ?_⟩⟩
  intro e he d δ hd
  have hrow := (H e).2 t 0 (r.newDatum e he).matches d
  simpa [hd] using hrow.symm

end Langlands.Stabilization
