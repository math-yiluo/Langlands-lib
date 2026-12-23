import Langlands.Endoscopy.CoTempered.MixedPairedColumns
import Langlands.Endoscopy.Parameter.ConstituentDuality

/-! # The infinitesimal involution for the tempered sign -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators.RowContext
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Correspondence PadicField.TopologicalData TwistedAubert
open Langlands.Classification.SegmentCenter _root_.Matrix
open scoped Classical
universe u t l
set_option maxHeartbeats 2000000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : RowContext.{u,t,l} F E) {n : ℕ}

/-- Duality on the infinitesimal Weil classes appearing in `MixedCross.sign`. -/
def weilDual (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) :=
  match r.lift with
  | none => dualBasisEquiv b
  | some s => s.conjugateDual b

theorem weilDual_involutive : Function.Involutive r.weilDual := by
  intro b
  unfold weilDual
  cases r.lift with
  | none => exact dualBasisEquiv_apply_apply b
  | some s => exact s.conjugateDual_involutive b

private theorem dual_stable (A : ContinuousObjects.{u,0} (weilSubgroup F E))
    (e : FiniteRepresentation.Equiv A.val (dual A.val)) :
    (weilConstituents A).map dualBasisEquiv = weilConstituents A := by
  have he : dualLatticeEquiv (coefficients A) = coefficients A := by
    apply realizeExact_injective
    rw [realizeExact_dualLatticeEquiv, coefficients, realizeExact_seriesSum]
    erw [ExactGrothendieckGroup.continuousDual_ofRepresentation]
    exact ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _ e.symm
  apply Multiset.ext.mpr
  intro b
  obtain ⟨b,rfl⟩ := dualBasisEquiv.surjective b
  rw [Multiset.count_map_eq_count' _ _ dualBasisEquiv.injective]
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count,weilConstituents_count]
  exact (dualLatticeEquiv_coefficient _ b).symm.trans (congrArg (fun f => f (dualBasisEquiv b)) he)

private theorem ordinary_stable (A : ARep nonarchimedean (weilSubgroup F E) n)
    {B : LinearMap.BilinForm ℂ (Fin n → ℂ)}
    (h : IsInvariantPairing (ConjugationData.untwisted _) A.val B) :
    (infinitesimalClasses (aClassOf A)).map dualBasisEquiv = infinitesimalClasses (aClassOf A) := by
  let ρ := diagonalWeil A (artinNorm F E)
  change (matrixConstituents ρ).map dualBasisEquiv = matrixConstituents ρ
  rw [diagonalWeil_constituents]
  apply dual_stable
  refine Representation.Equiv.mk (LinearMap.BilinForm.toDual _ h.1.flip) ?_
  intro w
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  change B x ((ρ w).val *ᵥ y) = B ((ρ w⁻¹).val *ᵥ x) y
  let d := (artinNorm F E).diagonal w
  have hi : B ((ρ w).val *ᵥ ((ρ w⁻¹).val *ᵥ x)) ((ρ w).val *ᵥ y) = B ((ρ w⁻¹).val *ᵥ x) y :=
    h.2 ((w,d),d) _ y
  erw [mulVec_mulVec,← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one,one_mulVec] at hi
  exact hi

theorem weilDual_stable (A : ARep nonarchimedean (weilSubgroup F E) n) {δ : ℂ}
    (hp : r.Parity A δ) :
    (infinitesimalClasses (aClassOf A)).map r.weilDual = infinitesimalClasses (aClassOf A) := by
  obtain ⟨_,B,h,_⟩ := hp
  unfold weilDual
  cases hl : r.lift with
  | none =>
    rw [hl] at h
    exact ordinary_stable A h
  | some s =>
    rw [hl] at h
    exact s.infinitesimalClasses_stable A h

/-- Compatibility needed on individual infinitesimal classes. The same map is
used in every rank and for every summand of the row. -/
structure WeilColumns (r : RowContext.{u,t,l} F E)
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p))) where
  ρ : IrreducibleBasis.{u,0} (weilSubgroup F E) → (fieldData F E).CuspidalDatum.{max u l,u}
  faithful : Function.Injective ρ
  matched : ∀ b, r.Matched (ρ b) (ρ (r.weilDual b))
  content : ∀ {m : ℕ} (A : ARep nonarchimedean (weilSubgroup F E) m), 0 < m →
    (infinitesimalClasses (aClassOf A)).map ρ = (rowLabel c₀ A).cuspidalContent

variable {r} {c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p))}
    (L : r.WeilColumns c₀)

/-- Collect the labels before counting pairs, allowing matches across summands. -/
def WeilColumns.paired {k : ℕ} {a : Fin k → ℕ}
    (Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (a i)) {δ : ℂ}
    (hp : ∀ i, r.Parity (Y i) δ) (hd : ∀ i, 0 < a i) :
    PairedColumns r r.weilDual (∑ i, infinitesimalClasses (aClassOf (Y i)))
      (∑ i, rowLabel c₀ (Y i)) where
  involutive := r.weilDual_involutive
  stable := by
    change Multiset.mapAddMonoidHom r.weilDual (∑ i, infinitesimalClasses (aClassOf (Y i))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => r.weilDual_stable _ (hp i)
  ρ := L.ρ
  content := by
    let f : (fieldData F E).Multisegment.{max u l,u} →+
        Multiset (fieldData F E).CuspidalDatum.{max u l,u} :=
      ⟨⟨Multisegment.cuspidalContent,by simp⟩, Multisegment.cuspidalContent_add⟩
    change Multiset.mapAddMonoidHom L.ρ (∑ i, infinitesimalClasses (aClassOf (Y i))) =
      f (∑ i, rowLabel c₀ (Y i))
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => L.content _ (hd i)
  faithful := fun _ _ _ _ h => L.faithful h
  matched := fun b _ => L.matched b

include L in
theorem WeilColumns.tempered (h₀ : IsSupercuspidalCorrespondence _ c₀)
    (hc : IsAssemblyOf _ c₀ r.c) (weyl : ColumnWeylStatement.{u,l,u}) :
    r.TemperedComparison := by
  intro k a Y δ hp ht hd src tgt
  have hx := HasParameter.rowLabelHead c₀ src.parameter hc hd
  have hy := HasParameter.rowLabelHead c₀ tgt.parameter hc hd
  refine (L.paired Y hp hd).terminal src tgt ?_ weyl ?_ hx rfl
  · rw [map_sum]
    have h (i : Fin k) := rowLabel_swap_tempered c₀ h₀ (Y i) (hd i) (ht i)
    simpa only [h] using hy
  · refine Finset.sum_induction _ (fun M => ∀ Δ ∈ M, HasCenter Δ 0) ?_ ?_ ?_
    · intro A B hA hB Δ hΔ
      exact (Multiset.mem_add.mp hΔ).elim (hA Δ) (hB Δ)
    · simp
    · exact fun i _ => rowLabel_center c₀ h₀ (Y i) (hd i) (ht i)

end Langlands.Endoscopy.CoTempered.MixedOperators.RowContext
