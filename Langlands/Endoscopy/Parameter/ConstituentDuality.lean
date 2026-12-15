import Langlands.Endoscopy.Parameter.InfinitesimalPairs
import Langlands.VirtualRepresentation.Weil.ExactOperations
import Langlands.VirtualRepresentation.Weil.ExactRealizationProof

/-! # Conjugate-dual stability of the infinitesimal constituents -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.QuadraticWeilLift
open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Matrix
open scoped Classical
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n t : ℕ}
  (s : QuadraticWeilLift F E)

private theorem exactConjugateDual {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (c : G ≃ₜ* G)
    (A : {A : FiniteRepresentation.{0,u,v} ℂ G // A.IsContinuous})
    (e : FiniteRepresentation.Equiv A.val (dual (restrict (c : G →ₜ* G).toMonoidHom A.val))) :
    ExactGrothendieckGroup.continuousDual
      (ExactGrothendieckGroup.continuousRestrict (c : G →ₜ* G)
        (ExactGrothendieckGroup.ofRepresentation _ A)) =
      ExactGrothendieckGroup.ofRepresentation _ A := by
  rw [ExactGrothendieckGroup.continuousRestrict, ExactGrothendieckGroup.restrict_ofRepresentation,
    ExactGrothendieckGroup.continuousDual_ofRepresentation]
  exact ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _ e.symm

theorem weilConstituents_stable (A : ContinuousObjects.{u,v} (weilSubgroup F E))
    (e : FiniteRepresentation.Equiv A.val (dual (restrict s.action.toMonoidHom A.val))) :
    (weilConstituents A).map s.conjugateDual = weilConstituents A := by
  have he : dualLatticeEquiv (restrictLatticeEquiv s.continuousAction (coefficients A)) =
      coefficients A := by
    apply realizeExact_injective
    rw [realizeExact_dualLatticeEquiv, realizeExact_restrictLatticeEquiv,
      coefficients, realizeExact_seriesSum]
    exact exactConjugateDual s.continuousAction A e
  apply Multiset.ext.mpr
  intro b
  obtain ⟨b,rfl⟩ := s.conjugateDual.surjective b
  rw [Multiset.count_map_eq_count' _ _ s.conjugateDual.injective]
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count, weilConstituents_count]
  have h := congrArg (fun f : IrreducibleLattice.{u,v} (weilSubgroup F E) => f (s.conjugateDual b)) he
  simpa only [conjugateDual, Equiv.trans_apply, dualLatticeEquiv_coefficient,
    restrictLatticeEquiv_coefficient] using h

variable (ρ : weilSubgroup F E →* ComplexGL n)
  {B : LinearMap.BilinForm ℂ (Fin n → ℂ)}

/-- Evaluation of the pairing in the second slot intertwines the Weil action with
its conjugate dual. -/
def pairingEquiv (h : IsInvariantPairing s.weilData ρ B) :
    FiniteRepresentation.Equiv (matrixObject ρ)
      (dual (restrict s.action.toMonoidHom (matrixObject ρ))) := by
  let f := LinearMap.BilinForm.toDual _ h.1.flip
  refine Representation.Equiv.mk f ?_
  intro w
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  change B x ((ρ w).val *ᵥ y) = B ((ρ (s.action w⁻¹)).val *ᵥ x) y
  have hi := h.2 w ((ρ (s.action w⁻¹)).val *ᵥ x) y
  change B ((ρ (s.action w)).val *ᵥ _) _ = _ at hi
  erw [mulVec_mulVec, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel,
    map_one, map_one, Units.val_one, one_mulVec] at hi
  exact hi

theorem diagonalWeil_pairing (A : ARep nonarchimedean (weilSubgroup F E) n)
    (h : IsInvariantPairing s.aData A.val B) :
    IsInvariantPairing s.weilData (diagonalWeil A (artinNorm F E)) B := by
  refine ⟨h.1, fun w x y => ?_⟩
  let d := (artinNorm F E).diagonal
  change B ((A.val ((s.action w, d (s.action w)), d (s.action w))).val *ᵥ x)
    ((A.val ((w,d w),d w)).val *ᵥ y) = B x y
  have hd : d (s.action w) = d w := s.diagonal_action w
  rw [hd]
  exact h.2 ((w,d w),d w) x y

theorem infinitesimalClasses_stable (A : ARep nonarchimedean (weilSubgroup F E) n)
    (h : IsInvariantPairing s.aData A.val B) :
    (infinitesimalClasses (aClassOf A)).map s.conjugateDual = infinitesimalClasses (aClassOf A) := by
  change (matrixConstituents (diagonalWeil A (artinNorm F E))).map s.conjugateDual =
    matrixConstituents (diagonalWeil A (artinNorm F E))
  rw [diagonalWeil_constituents]
  exact s.weilConstituents_stable _ (s.pairingEquiv _ (s.diagonalWeil_pairing A h))

theorem infinitesimalPairs_of_parity {d : Fin t → ℕ}
    (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))
    {a : ℂ} (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) :
    ∃ L S, DualPairs.Labeling s.conjugateDual (∑ i, infinitesimalClasses (Y i)) L S ∧
      L.card = s.infinitesimalPairs Y := by
  apply s.infinitesimalPairs_exists
  change Multiset.mapAddMonoidHom s.conjugateDual (∑ i, infinitesimalClasses (Y i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨A,hA,_,B,h,_⟩ := hp i
  rw [← hA]
  exact s.infinitesimalClasses_stable A h

end Langlands.Endoscopy.Parameter.QuadraticWeilLift
