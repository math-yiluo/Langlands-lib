import Langlands.Global.AdelicEqualLeviBruhatPieces
import Langlands.Global.AdelicFullSourceWeylCellParameters

/-! # The Weyl indices matching both Levi factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints RealTorusSpace
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (I J : StandardIndex F G fam.i fam.ν)

/-- The Weyl elements carrying the source Levi's simple roots onto the
target Levi's simple roots, with the positive ordering on each Levi. -/
abbrev LeviMatchingWeylIndex :=
  {w : relativeWeylGroup fam.i // schemeWeylCharacterAction fam.i w⁻¹ '' J.val = I.val}

variable {fam I J}

/-- A Weyl element matching both sets of Levi simple roots is minimal
on its Weyl double coset, and its two Bruhat intersections are full. -/
def StandardBruhatConstantTermData.equalLeviIndexEquivMatchingRoots
    (b : StandardBruhatConstantTermData fam I J) :
    b.EqualLeviIndex ≃ fam.LeviMatchingWeylIndex I J where
  toFun w := ⟨w.val.val.val, (b.fullEndpoints_iff w.val.val).mp ⟨w.val.property, w.property⟩⟩
  invFun w := by
    let act := schemeWeylCharacterAction fam.i
    let v := w.val
    have hv : act v⁻¹ '' J.val = I.val := w.property
    have hInv (α) (hα : α ∈ J.val) : act w.val⁻¹ α ∈ I.val := by
      have hm : act v⁻¹ α ∈ act v⁻¹ '' J.val := ⟨α, hα, rfl⟩
      exact (congrArg (fun S : Set _ => act v⁻¹ α ∈ S) hv).mp hm
    have hPos (α) (hα : α ∈ I.val) : act w.val α ∈ J.val := by
      obtain ⟨β, hβ, hb⟩ : α ∈ act v⁻¹ '' J.val :=
        (congrArg (fun S : Set _ => α ∈ S) hv).mpr hα
      change act v α ∈ J.val
      rw [← hb, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      exact hβ
    have hmin : IsMinimal b.system (fam.simpleRootsOfIndex J) (fam.simpleRootsOfIndex I) w.val := by
      refine ((minimalityLengthCriterion_proof b.system) _ _ w.val).mpr
        ⟨fun a ha => ?_, fun a ha => ?_⟩
      · have h := (b.realizes.2.2.1 w.val⁻¹ a).mpr
          (I.property (hInv a.val ((fam.mem_simpleRootsOfIndex_iff_val a).mp ha))).1
        have he : b.system.length (w.val⁻¹ * b.system.simple a) =
            b.system.length (b.system.simple a * w.val) := by
          rw [← b.system.length_inv, mul_inv_rev, inv_inv, b.system.inv_simple]
        rwa [b.system.length_inv, he] at h
      · exact (b.realizes.2.2.1 w.val a).mpr
          (J.property (hPos a.val ((fam.mem_simpleRootsOfIndex_iff_val a).mp ha))).1
    let wt : b.Index := ⟨w.val, hmin⟩
    have hEnd := (b.fullEndpoints_iff wt).mpr w.property
    exact ⟨⟨wt, hEnd.1⟩, hEnd.2⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl

end Langlands.Global.StandardParabolicFamily
