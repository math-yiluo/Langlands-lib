import Langlands.Endoscopy.Parameter.WeilWeights
import Langlands.Endoscopy.Parameter.PairOverlap

/-! # Transport of infinitesimal pairs under character twists -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.VirtualRepresentation Langlands.VirtualRepresentation.Weil ExactCoefficients
open Langlands.FiniteRepresentation LocalKind DualPairs
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v

namespace DualPairs
variable {α β : Type*} {D : α → α} {D' : β → β} (e : α ≃ β)
    (he : ∀ a, D' (e a) = e (D a)) (M : Multiset α)

include he in
theorem residual_map : residual D' (M.map e) = (residual D M).map e.toEmbedding := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_residual, mem_residual, he,
    e.injective.eq_iff, Multiset.count_map_eq_count' _ _ e.injective]

include he in
theorem pairCount_map : pairCount D' (M.map e) = pairCount D M := by
  rw [pairCount, pairCount, residual_map e he, Finset.card_map, Multiset.card_map]

end DualPairs

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The actual twist of a continuous complex representation. -/
def twistContinuous (χ : G →ₜ* ℂˣ) (A : ContinuousObjects.{u,v} G) : ContinuousObjects.{u,v} G :=
  ⟨FiniteRepresentation.twist χ.toMonoidHom A.val, isContinuous_twist χ A.property⟩

theorem weilConstituents_twist (χ : G →ₜ* ℂˣ) (A : ContinuousObjects.{u,v} G) :
    weilConstituents (twistContinuous χ A) = (weilConstituents A).map (twistBasisEquiv χ) := by
  have he : twistLatticeEquiv χ (coefficients A) = coefficients (twistContinuous χ A) := by
    apply realizeExact_injective
    rw [realizeExact_twistLatticeEquiv, coefficients, coefficients, realizeExact_seriesSum,
      realizeExact_seriesSum]
    exact ExactGrothendieckGroup.twist_ofRepresentation χ.toMonoidHom _ _
      (fun _ h => isContinuous_twist χ h) A
  apply Multiset.ext.mpr
  intro b
  obtain ⟨b,rfl⟩ := (twistBasisEquiv χ).surjective b
  rw [Multiset.count_map_eq_count' _ _ (twistBasisEquiv χ).injective]
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count, weilConstituents_count, ← he, twistLatticeEquiv_coefficient]

namespace QuadraticWeilLift
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : QuadraticWeilLift F E) (χ : weilSubgroup F E →ₜ* ℂˣ)
  (hχ : ∀ w, χ (s.action w⁻¹) = χ w)

include hχ in
theorem pairCount_twist (M : Multiset (IrreducibleBasis.{u,v} (weilSubgroup F E))) :
    pairCount s.conjugateDual (M.map (twistBasisEquiv χ)) = pairCount s.conjugateDual M :=
  pairCount_map _ (fun b => s.conjugateDual_twist b χ χ hχ) M

include hχ in
theorem infinitesimalPairs_of_twist {t : ℕ} {d : Fin t → ℕ}
    (X Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))
    (h : ∀ i, FiniteRepresentation.Equiv (matrixObject (diagonalWeil (Y i) (artinNorm F E)))
      (FiniteRepresentation.twist χ.toMonoidHom (matrixObject (diagonalWeil (X i) (artinNorm F E))))) :
    s.infinitesimalPairs (d := d) (fun i => aClassOf (Y i)) =
      s.infinitesimalPairs (d := d) (fun i => aClassOf (X i)) := by
  rw [infinitesimalPairs, infinitesimalPairs, ← s.pairCount_twist χ hχ (∑ i, infinitesimalClasses (aClassOf (X i)))]
  congr 1
  change _ = Multiset.mapAddMonoidHom (twistBasisEquiv χ) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change matrixConstituents (diagonalWeil (Y i) (artinNorm F E)) =
    (matrixConstituents (diagonalWeil (X i) (artinNorm F E))).map (twistBasisEquiv χ)
  rw [diagonalWeil_constituents, diagonalWeil_constituents]
  refine Eq.trans ?_ (weilConstituents_twist χ ⟨_, diagonalWeil_continuous (artinNorm F E) (X i)⟩)
  exact weilConstituents_equiv (h i)

end QuadraticWeilLift
end Langlands.Endoscopy.Parameter
