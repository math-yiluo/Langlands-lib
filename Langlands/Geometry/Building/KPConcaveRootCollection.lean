import Langlands.Geometry.Building.KPConcaveRootCommutator
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Mathlib.Data.List.OfFn

/-! # Ordered collection of concave root spans -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot.CentralExtension
open Langlands.GroupTheory.HeightCollection

namespace Langlands.Geometry.Building

/-- The product of a rectangular array in row order is the ordered product
of the row products. -/
private theorem prod_ofFn_rows {M : Type*} [Monoid M] {n m : ℕ} (f : Fin (n * m) → M) :
    (List.ofFn f).prod = (List.ofFn fun i : Fin n =>
      (List.ofFn fun j : Fin m => f (finProdFinEquiv (i, j))).prod).prod := by
  conv_lhs => rw [List.ofFn_mul, List.prod_flatten]
  simp only [List.map_ofFn, Function.comp_def]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  apply congrArg f
  apply Fin.ext
  change (i : ℕ) * m + j = (j : ℕ) + m * i
  ac_rfl

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom G.X.hom]
  (B : BuildingData F G) (x : B.Apartment) (f : characterLattice B.S → DepthIndex)

/-- Inclusion of selected sets induces inclusion of the corresponding root spans. -/
theorem concaveRootSpan_mono {Ψ Ψ' : Set (characterLattice B.S)} (h : Ψ ⊆ Ψ') :
    B.concaveRootSpan x f Ψ ≤ B.concaveRootSpan x f Ψ' := by
  refine iSup_le fun a => ?_
  exact le_iSup_of_le (⟨a.val, h a.property⟩ : {b : relativeRoots B.i // b.val ∈ Ψ'}) le_rfl

/-- For any finite ordered cover of the positive roots, multiplication of the
associated concave spans has range equal to the full positive span. -/
def OrderedConcaveRootSpansStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom G.X.hom]
    (B : BuildingData F G) (x : B.Apartment) (f : characterLattice B.S → DepthIndex),
    KPApartmentData.IsDepthConcave (i := B.i) f →
    ∀ (ν : cocharacterLattice B.S) (n : ℕ) (Ψ : Fin n → Set (characterLattice B.S)),
      (∀ j, Ψ j ⊆ positiveRelativeRoots B.i ν) →
      (∀ b ∈ positiveRelativeRoots B.i ν, ∃ j, b ∈ Ψ j) →
      Set.range (orderedProduct (fun j => (B.concaveRootSpan x f (Ψ j)).subtype)) =
        (B.concaveRootSpan x f (positiveRelativeRoots B.i ν) : Set (rationalPoints G))

set_option maxHeartbeats 2600000 in
theorem range_orderedConcaveRootSpans_eq : OrderedConcaveRootSpansStatement.{u} := by
  intro F _ _ _ _ G _ B x f hf ν n Ψ hsub hcov
  classical
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hR := relativeRootSystem (UnramifiedClosure F) G B.isConnectedReductive B.S B.i
    B.isMaximalSplitTorus
  have hfin : (positiveRelativeRoots B.i ν).Finite :=
    (hS.finite_relativeRoots B.i).subset (positiveRelativeRoots_subset_relativeRoots B.i ν)
  obtain ⟨m, b, -, hb⟩ := hfin.fin_param
  let I : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let a (l : Fin (n * m)) : characterLattice B.S := b (I l).2
  let U (l : Fin (n * m)) : Subgroup (rationalPoints G) :=
    if a l ∈ Ψ (I l).1 then B.apartment.depthFiltration x (a l) (f (a l)) else ⊥
  let w (l : Fin (n * m)) : ℕ := (latticePairing B.S (a l) ν).toNat
  have hapos (j : Fin (n * m)) : a j ∈ positiveRelativeRoots B.i ν := hb ▸ Set.mem_range_self _
  have hfull (c : characterLattice B.S) (hc : c ∈ positiveRelativeRoots B.i ν) :
      ∃ l : Fin (n * m), a l = c ∧ a l ∈ Ψ (I l).1 := by
    obtain ⟨i, hi⟩ := hcov c hc
    obtain ⟨j, rfl⟩ : c ∈ Set.range b := hb.symm ▸ hc
    refine ⟨finProdFinEquiv (i, j), ?_, ?_⟩
    · simp only [a, I, Equiv.symm_apply_apply]
    · simpa only [a, I, Equiv.symm_apply_apply] using hi
  have hcomm (j k : Fin (n * m)) : ⁅U j, U k⁆ ≤ ⨆ l, ⨆ (_ : max (w j) (w k) < w l), U l := by
    by_cases hj : a j ∈ Ψ (I j).1
    · by_cases hk : a k ∈ Ψ (I k).1
      · have hjU : U j = B.apartment.depthFiltration x (a j) (f (a j)) := ite_eq_left hj
        have hkU : U k = B.apartment.depthFiltration x (a k) (f (a k)) := ite_eq_left hk
        rw [hjU, hkU]
        refine (B.apartment.depthFiltration_commutator_le hS hR x hf
          (hapos j).1 (hapos k).1 (KPApartmentData.positiveRoots_nonopposite ν (hapos j) (hapos k))).trans ?_
        refine iSup_le fun p => iSup_le fun q => iSup_le fun hp => iSup_le fun hq =>
          iSup_le fun hc => ?_
        obtain ⟨hcpos, hh⟩ := KPApartmentData.positiveRootCombination_height ν
          (hapos j) (hapos k) hp hq hc
        obtain ⟨l, hl, hmem⟩ := hfull (p • a j + q • a k) hcpos
        have hw : w l = (latticePairing B.S (p • a j + q • a k) ν).toNat := by
          dsimp only [w]
          rw [hl]
        refine le_iSup_of_le l (le_iSup_of_le (hw.symm ▸ hh) ?_)
        dsimp only [U]
        rw [ite_eq_left hmem, hl]
      · simp only [U, ite_eq_right hk, Subgroup.commutator_bot_right, bot_le]
    · simp only [U, ite_eq_right hj, Subgroup.commutator_bot_left, bot_le]
  have hle : B.concaveRootSpan x f (positiveRelativeRoots B.i ν) ≤ ⨆ l, U l := by
    refine iSup_le fun c => ?_
    obtain ⟨l, hl, hmem⟩ := hfull c.val.val c.property
    refine le_iSup_of_le l ?_
    dsimp only [U]
    rw [ite_eq_left hmem, hl]
  have hrow (i : Fin n) (j : Fin m) : U (finProdFinEquiv (i, j)) ≤ B.concaveRootSpan x f (Ψ i) := by
    dsimp only [U, a, I]
    simp only [Equiv.symm_apply_apply]
    split_ifs with hmem
    · exact le_iSup_of_le
        (⟨⟨b j, (hsub i hmem).1⟩, hmem⟩ : {c : relativeRoots B.i // c.val ∈ Ψ i}) le_rfl
    · exact bot_le
  ext g
  constructor
  · rintro ⟨v, rfl⟩
    apply (B.concaveRootSpan x f (positiveRelativeRoots B.i ν)).list_prod_mem
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact (B.concaveRootSpan_mono x f (hsub i)) (v i).property
  · intro hg
    have hg' : g ∈ (Set.range (orderedProduct (fun l => (U l).subtype))) := by
      rw [range_orderedProduct_eq_iSup U w hcomm]
      exact hle hg
    obtain ⟨v, hv⟩ := hg'
    let t : ∀ i, B.concaveRootSpan x f (Ψ i) := fun i =>
      ⟨(List.ofFn fun j : Fin m => (v (finProdFinEquiv (i, j)) : rationalPoints G)).prod, by
        apply (B.concaveRootSpan x f (Ψ i)).list_prod_mem
        intro z hz
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
        exact hrow i j (v (finProdFinEquiv (i, j))).property⟩
    refine ⟨t, ?_⟩
    rw [← hv]
    exact (prod_ofFn_rows (fun l => (v l : rationalPoints G))).symm

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
