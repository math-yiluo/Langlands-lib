import WeilConjectures.AlgebraicGeometry.Curve.DenseOpenFiniteComplement
import WeilConjectures.AlgebraicGeometry.Curve.ZeroDimensional
import WeilConjectures.SixFunctors.OpenClosed.Exact

/-! # Sections of an étale sheaf supported at finitely many closed points -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry.Etale

noncomputable section

namespace Langlands.AbelianScheme

/-- The reduction of the complement of an open subscheme. -/
abbrev reducedClosedComplement {X : Scheme.{u}} (V : X.Opens) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal V.compl

/-- On a proper curve over an algebraically closed field, the global sections of an étale
sheaf vanishing on a dense open are the product of its geometric stalks on the complement. -/
theorem nonempty_equiv_sheafH_zero_pi_complement {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve p] (V : X.Opens) (hV : Dense (V : Set X))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : IsZero ((Etale.upperStar AddCommGrpCat.{u + 1} V.ι).obj F)) :
    let I := reducedClosedComplement V
    let Z := I.subscheme
    let i := I.subschemeι
    Nonempty (Sheaf.H F 0 ≃
      ∀ z : Z, ((Scheme.pointSmallEtale (Z.algClosurePoint z ≫ i)).sheafFiber
        (A := AddCommGrpCat.{u + 1})).obj F) := by
  let I := reducedClosedComplement V
  let Z := I.subscheme
  let i := I.subschemeι
  let A := AddCommGrpCat.{u + 1}
  let G := (Etale.upperStar A i).obj F
  have hi : Set.range i.base = (Set.range V.ι.base)ᶜ := by
    rw [Scheme.Opens.range_ι]
    exact V.range_closedComplement
  let S := Etale.openClosedShortComplex A V.ι i
    (disjoint_range_of_range_eq_compl _ _ hi) F
  have hS := Etale.shortExact_openClosedShortComplex A V.ι i F hi
  haveI : IsIso S.g := hS.isIso_g_iff.mpr ((Etale.openImmersionLowerShriek A V.ι).map_isZero hF)
  let e := ((Sheaf.functorH _ 0).mapIso (asIso S.g)).addCommGroupIsoToAddEquiv
  let e' : Sheaf.H S.X₃ 0 ≃ Sheaf.H G 0 :=
    Equiv.ofBijective _ (Etale.bijective_edgeMap_of_isFinite i G 0)
  obtain ⟨hfin, hcl, -⟩ := IsCurve.dense_open_finite_complement p V hV
  have hmem (z : Z) : i z ∉ V := by
    have hz : i z ∈ Set.range i.base := ⟨z, rfl⟩
    rwa [hi, Scheme.Opens.range_ι] at hz
  haveI : Finite Z := by
    haveI : Finite {x : X // x ∉ V} := hfin.to_subtype
    exact Finite.of_injective (fun z ↦ (⟨i z, hmem z⟩ : {x : X // x ∉ V}))
      (fun z w h ↦ i.isEmbedding.injective (congrArg Subtype.val h))
  haveI : T1Space Z := ⟨fun z ↦ by
    have hz : {z} = i.base ⁻¹' ({i z} : Set X) := by
      ext w
      exact ⟨fun h ↦ congrArg i h, fun h ↦ i.isEmbedding.injective h⟩
    rw [hz]
    exact (hcl (i z) (hmem z)).preimage i.continuous⟩
  haveI : DiscreteTopology Z := inferInstance
  have hdim : topologicalKrullDim Z ≤ 0 := topologicalKrullDim_zero_of_discreteTopology _
  obtain ⟨h⟩ := nonempty_addEquiv_sheafH_zero_pi_sheafFiber (i ≫ p) hdim G
  let b (z : Z) := ((Etale.upperStarCompSheafFiberIso A i (Z.algClosurePoint z)).app F
    ).addCommGroupIsoToAddEquiv
  exact ⟨e.toEquiv.trans (e'.trans (h.toEquiv.trans (Equiv.piCongrRight fun z ↦ (b z).toEquiv)))⟩

end Langlands.AbelianScheme
