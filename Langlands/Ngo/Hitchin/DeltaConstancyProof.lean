import Langlands.Ngo.Hitchin.DeltaConstancy
import Langlands.Ngo.Hitchin.DeltaSplitGeometry
import Langlands.Ngo.DeltaStrataConstancy

/-! # Constancy of the cameral defect on the pointed strata -/

universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Ngo.Hitchin

/-- Ngô, Lemme 5.6.1. The two assertions follow from the same comparison
of the invariant defect on spectra of local rings. -/
theorem deltaConstantOnStrata : DeltaConstantOnStrataStatement.{u,v,w,z} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ Wₛ _ _ ρ hπ a x W _ _ D _ _ φ P _ _ F L _ _ _ κ ho
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularBase X rs a
  let y := (splitCameralFamily X rs a π P).hom
  let σ := splitCameralFamilyAction X rs a ρ π hπ P F
  rcases splitCameralFamily_geometry k X hX A T C π rs Wₛ ρ hπ a W D φ P F with hp | ⟨hy, hN⟩
  · have : IsEmpty (splitCameralFamily X rs a π P).left :=
      Function.isEmpty (splitCameralSnd X P π (regularParameter X rs a) ≫
        pullback.fst P.hom (family X U).hom)
    have hd (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ U.left) :
        cameralDelta X rs a ρ π hπ P F κ K b = 0 :=
      fibrewiseNormalizationDefect_of_isEmpty y σ κ K b
    exact ⟨fun _ _ _ _ _ _ _ _ => (hd _ _).trans (hd _ _).symm,
      fun _ _ _ _ _ _ => ⟨0, fun _ _ => hd _ _⟩⟩
  · have : Finite (SemidirectProduct W D φ) :=
      Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
    have hu : (Nat.card (SemidirectProduct W D φ) : k) ≠ 0 := by
      rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
      exact ho
    obtain ⟨he, hs⟩ := defect_on_strata U.hom y σ κ hu hy
    exact ⟨he, fun N p M hM S i => hs N p (fun B c => hN B (c ≫ p) (hM.1 B c).choose)
      _ (forgetToRegular X rs a π x) S i⟩

end Langlands.Ngo.Hitchin
