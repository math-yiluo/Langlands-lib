import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurveConstantCohomology
import Langlands.Correspondence.Laumon.TorsionCompactCohomologyFinite
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.BettiCardinalities
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar
import Langlands.Correspondence.Laumon.TorsionCompactEulerAdditivity
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks
import Langlands.Correspondence.Laumon.CurveDifferentialsStalk
import Langlands.Correspondence.Laumon.SplitCoverTrivial
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardReduction
import Langlands.Correspondence.Laumon.FinitePushforwardRiemannHurwitzProof
import WeilConjectures.AlgebraicGeometry.Etale.Compact.EtaleCompactSupportOpenClosedTriangle
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import WeilConjectures.SixFunctors.Etale.SupportCohomologyRestriction
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.AbelianConstant
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import WeilConjectures.ConstructibleSheaf.Defs
import WeilConjectures.WeilSheaf.UpperStarLowerStarAdjunction
import WeilConjectures.AlgebraicGeometry.Curve.ZeroDimensional
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# The Hurwitz formula on open curves with finite coefficients

This file proves `Langlands.Henniart.Laumon.TorsionOpenCurveRiemannHurwitzStatement`
(`torsionOpenCurveRiemannHurwitz`): let `f : Y ⟶ X` be a finite morphism of proper smooth
integral curves over a finite field `k`, étale over a nonempty open `U ⊆ X` with nonempty
preimage `V = f⁻¹(U)`, let `n = [K(Y) : K(X)]` and let `Λ` be a finite field of characteristic
different from that of `k`. Then
`χ_c(V_k̄, Λ) = n · χ_c(U_k̄, Λ) - Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`.

The proof combines the following steps.

* `torsionCompactEulerCharacteristic_constant_of_isProper`: `χ(Y_k̄, Λ) = 2 χ(Y, 𝒪_Y)` for every
  proper `Y` smooth of relative dimension one over a field, connected or not, from the
  cardinalities of `H^q(Y_k̄, ℤ/ℓ)`
  (`AlgebraicGeometry.Scheme.natCard_sheafH_constantZMod_of_smoothOfRelativeDimension_one`)
  and flat base change of coherent cohomology
  (`AlgebraicGeometry.Scheme.Modules.eulerChar_pullback`).
* `torsionCompactEulerCharacteristic_constant_openClosed`: `χ_c` is additive for an open
  subscheme and a complementary closed subscheme, by the open–closed distinguished triangle of
  compactly supported cohomology
  (`AlgebraicGeometry.Etale.exists_compactSupport_openClosed_triangle`) on the geometric fibre.
* `torsionCompactEulerCharacteristic_constant_specMap`: `χ_c((Spec L)_k̄, Λ) = [L : k]` for a
  finite separable extension `L/k`.
* `torsionCompactEulerCharacteristic_constant_openOver`: on a curve,
  `χ_c(V_k̄, Λ) = χ_c(Y_k̄, Λ) - Σ_{y ∉ V} deg(y)`, removing the finitely many closed points
  outside `V` one at a time (`torsionCompactEulerCharacteristic_constant_removePoint`).
* `torsionCompactEulerCharacteristic_constant_riemannHurwitz`:
  `χ(Y_k̄, Λ) = n χ(X_k̄, Λ) - Σ_y deg(y) δ_y`, from the ℓ-adic Riemann–Hurwitz formula
  (`finitePushforwardRiemannHurwitz`) and `χ(Z_k̄, ℚ̄_ℓ) = 2 χ(Z, 𝒪_Z)`
  (`compactEulerCharacteristic_unit_eq_two_mul_eulerChar`) for `ℓ = char Λ`.
* `curveDifferentExponent_eq_zero_of_etale`: `δ_y = 0` at the closed points of `V`;
  `isSeparable_functionField_of_locallyOfFiniteType_of_etale_morphismRestrict`: `K(Y)/K(X)` is separable.
* The fundamental identity `Σ_{y ↦ z} e_y deg(y) = n deg(z)`
  (`sum_fibreFinset_ramificationIndex_mul_degreeOver`), summed over the closed points `z ∉ U`
  (`finsum_notMem_finsum_fibre`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped TensorProduct

namespace Langlands.Henniart.Laumon

section Numerical

/-- An integer sequence supported in `{0, 1, 2}` has alternating sum `b 0 - b 1 + b 2`. -/
theorem finsum_negOnePow_mul_of_support_subset {b : ℤ → ℤ}
    (hb : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → b i = 0) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * b i = b 0 - b 1 + b 2 := by
  rw [finsum_eq_sum_of_support_subset (s := {0, 1, 2}) _ fun i hi ↦ ?_]
  · simp [Finset.sum_insert, Int.negOnePow_one, Int.negOnePow_even 2 even_two]
    ring
  · simp only [Function.mem_support, ne_eq, mul_eq_zero, Units.ne_zero, false_or] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra h
    push Not at h
    exact hi (hb i h.1 h.2.1 h.2.2)

end Numerical

section Proper

variable {k : Type u} [Field k] (Y : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom]
  (Λ : Type (u + 1)) [Field Λ] [Finite Λ]

/-- The geometric fibre of a smooth proper curve is a smooth proper curve over `k̄`. -/
theorem smoothOfRelativeDimension_isProper_geometricFiberToAlgebraicClosure :
    SmoothOfRelativeDimension 1 Y.hom.geometricFiberToAlgebraicClosure ∧
      IsProper Y.hom.geometricFiberToAlgebraicClosure :=
  ⟨(smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback _ _) ‹_›,
    IsProper.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **The compact-support Euler characteristic of a smooth proper curve with finite
coefficients.** Let `Y` be proper and smooth of relative dimension one over a field `k`, not
necessarily connected or geometrically connected, and `Λ` a finite field of characteristic
different from that of `k`. Then the groups `H^i(Y_k̄, Λ)` are finite-dimensional, finitely
many are nonzero, and `χ(Y_k̄, Λ) = 2 χ(Y, 𝒪_Y)`. -/
theorem torsionCompactEulerCharacteristic_constant_of_isProper (hΛ : ringChar Λ ≠ ringChar k) :
    (∀ i : ℤ, FiniteDimensional Λ
        (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) i)) ∧
      (Function.support fun i : ℤ ↦ Module.finrank Λ
        (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) i)).Finite ∧
      torsionCompactEulerCharacteristic Λ Y.hom (constantTorsionSheaf Λ Y.left) =
        letI : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
        2 * Scheme.Modules.eulerChar (X := Y.left) k (SheafOfModules.unit Y.left.ringCatSheaf) := by
  obtain ⟨hs, hp⟩ := smoothOfRelativeDimension_isProper_geometricFiberToAlgebraicClosure Y
  let : Y.hom.geometricFiber.Over (Spec (.of (AlgebraicClosure k))) :=
    ⟨Y.hom.geometricFiberToAlgebraicClosure⟩
  have : SmoothOfRelativeDimension 1
      (Y.hom.geometricFiber ↘ Spec (.of (AlgebraicClosure k))) := hs
  have : IsProper (Y.hom.geometricFiber ↘ Spec (.of (AlgebraicClosure k))) := hp
  have : IsNoetherian Y.hom.geometricFiber :=
    Scheme.isNoetherian_of_isProper (Y.hom.geometricFiber ↘ Spec (.of (AlgebraicClosure k)))
  have hℓ := natCast_ne_zero_algebraicClosure (k := k) (CharP.prime_ringChar Λ) hΛ
  obtain ⟨h0, h1, h2, h3⟩ :=
    Scheme.natCard_sheafH_constantZMod_of_smoothOfRelativeDimension_one (k := AlgebraicClosure k)
      (Y := Y.hom.geometricFiber) _ hℓ
  set c := Nat.card (_root_.ConnectedComponents Y.hom.geometricFiber)
  set g := Scheme.arithmeticGenus (AlgebraicClosure k) Y.hom.geometricFiber
  -- dimensions of the cohomology groups
  have hdim (q : ℕ) {b : ℕ}
      (hb : Nat.card (Sheaf.H (Y.hom.geometricFiber.constantZMod (ringChar Λ)) q) =
        ringChar Λ ^ b) :
      FiniteDimensional Λ (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) q) ∧
        Module.finrank Λ
          (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) q) = b := by
    let e := (torsionCompactCohomologyConstantIso Λ Y.hom (q : ℤ)).toLinearEquiv
    obtain ⟨h1, h2⟩ := finrank_cohomology_constantTorsionSheaf Λ Y.hom.geometricFiber q hb
    exact ⟨LinearEquiv.finiteDimensional e.symm, e.finrank_eq.trans h2⟩
  have hneg {i : ℤ} (hi : i < 0) :
      Subsingleton (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) i) := by
    have h := Etale.isZero_cohomology_singleFunctor_of_neg Λ Y.hom.geometricFiber
      (constantTorsionSheaf Λ Y.hom.geometricFiber) hi
    exact ModuleCat.isZero_iff_subsingleton.1
      (h.of_iso (torsionCompactCohomologyConstantIso Λ Y.hom i))
  have hD0 := hdim 0 h0
  have hD1 := hdim 1 h1
  have hD2 := hdim 2 h2
  have hD3 (q : ℕ) (hq : 2 < q) := hdim q (b := 0) (by rw [h3 q hq, pow_zero])
  have hfd (i : ℤ) : FiniteDimensional Λ
      (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) i) := by
    rcases lt_or_ge i 0 with hi | hi
    · have := hneg hi
      have : Finite (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) i) :=
        Finite.of_subsingleton
      infer_instance
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rcases lt_or_ge 2 q with hq | hq
      · exact (hD3 q hq).1
      · interval_cases q
        · exact hD0.1
        · exact hD1.1
        · exact hD2.1
  have hzero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
      Module.finrank Λ (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) i) =
        0 := by
    rcases lt_or_ge i 0 with hi | hi
    · have := hneg hi
      exact Module.finrank_zero_of_subsingleton
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact (hD3 q (by omega)).2
  refine ⟨hfd, (Set.finite_le_nat 2).image (fun n : ℕ ↦ (n : ℤ)) |>.subset fun i hi ↦ ?_, ?_⟩
  · by_contra hni
    apply hi
    refine hzero i ?_ ?_ ?_ <;> rintro rfl <;> exact hni ⟨_, by norm_num, rfl⟩
  · unfold torsionCompactEulerCharacteristic
    rw [finsum_negOnePow_mul_of_support_subset fun i h0 h1 h2 ↦ by
      rw [hzero i h0 h1 h2, Nat.cast_zero]]
    have e0 : Module.finrank Λ
        (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) 0) = c := hD0.2
    have e1 : Module.finrank Λ
        (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) 1) = 2 * g := hD1.2
    have e2 : Module.finrank Λ
        (torsionCompactCohomology Λ Y.hom (constantTorsionSheaf Λ Y.left) 2) = c := hD2.2
    rw [e0, e1, e2]
    -- coherent side
    let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
    have hc : Scheme.Modules.finrankH (X := Y.hom.geometricFiber) (AlgebraicClosure k)
        (SheafOfModules.unit Y.hom.geometricFiber.ringCatSheaf) 0 = c :=
      Scheme.finrankH_unit_zero_eq_natCard_connectedComponents
    have hG : Scheme.Modules.eulerChar (X := Y.hom.geometricFiber) (AlgebraicClosure k)
        (SheafOfModules.unit Y.hom.geometricFiber.ringCatSheaf) = (c : ℤ) - g := by
      have := SheafOfModules.isQuasicoherent_unit (R := Y.hom.geometricFiber.ringCatSheaf)
      exact (Scheme.Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one
        (k := AlgebraicClosure k) (SheafOfModules.unit Y.hom.geometricFiber.ringCatSheaf)).trans
        (congrArg (fun n : ℕ ↦ (n : ℤ) - g) hc)
    have hY : Scheme.Modules.eulerChar (X := Y.hom.geometricFiber) (AlgebraicClosure k)
        (SheafOfModules.unit Y.hom.geometricFiber.ringCatSheaf) =
        Scheme.Modules.eulerChar (X := Y.left) k (SheafOfModules.unit Y.left.ringCatSheaf) := by
      have := SheafOfModules.isQuasicoherent_unit (R := Y.left.ringCatSheaf)
      exact (Scheme.Modules.eulerChar_congr (AlgebraicClosure k)
        (Scheme.Modules.pullbackObjUnitIso _).symm).trans
        (Scheme.Modules.eulerChar_pullback (AlgebraicClosure k)
          (SheafOfModules.unit Y.left.ringCatSheaf))
    rw [← hY, hG]
    push_cast
    ring

end Proper

section Excision

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

variable {k : Type u} [Field k]

/-- A compactification of `g₂` is one of any `g₁ = g₂`, with the same factorisation. -/
def compactificationOfEq {X S : Scheme.{u}} {g₁ g₂ : X ⟶ S} (h : g₁ = g₂)
    (c : Compactification g₂) : Compactification g₁ where
  Z := c.Z
  g := c.g
  i := c.i
  comm := h.trans c.comm
  isProper := c.isProper
  isOpenImmersion := c.isOpenImmersion

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ]

/-- The pullback of the constant sheaf `Λ` along a morphism is the constant sheaf `Λ`. -/
noncomputable def upperStarConstantTorsionSheafIso {X S : Scheme.{u}} (g : X ⟶ S) :
    (Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj (constantTorsionSheaf Λ S) ≅
      constantTorsionSheaf Λ X :=
  (Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) g).app (ModuleCat.of Λ Λ)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Open-closed additivity of `χ_c(-, Λ)`.** Let `a : Y ⟶ Spec k` be separated, quasi-compact
and locally of finite type, `j : V ⟶ Y` a quasi-compact open immersion and `i : Z ⟶ Y` a closed
immersion whose image is the complement of that of `j`. For a finite field `Λ` of characteristic
different from that of `k`, `χ_c(Y_k̄, Λ) = χ_c(V_k̄, Λ) + χ_c(Z_k̄, Λ)`. -/
theorem torsionCompactEulerCharacteristic_constant_openClosed (hΛ : ringChar Λ ≠ ringChar k)
    {Y V Z : Scheme.{u}} (a : Y ⟶ Spec (.of k)) [IsSeparated a] [LocallyOfFiniteType a]
    [QuasiCompact a] (j : V ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (i : Z ⟶ Y)
    [IsClosedImmersion i] (hij : Set.range i.base = (Set.range j.base)ᶜ) :
    torsionCompactEulerCharacteristic Λ a (constantTorsionSheaf Λ Y) =
      torsionCompactEulerCharacteristic Λ (j ≫ a) (constantTorsionSheaf Λ V) +
        torsionCompactEulerCharacteristic Λ (i ≫ a) (constantTorsionSheaf Λ Z) := by
  let A := ModuleCat.{u + 1} Λ
  let f := a.geometricFiberToAlgebraicClosure
  let j' := Scheme.Hom.geometricFiberMap j (rfl : j ≫ a = j ≫ a)
  let i' := Scheme.Hom.geometricFiberMap i (rfl : i ≫ a = i ≫ a)
  have hij' : Set.range i'.base = (Set.range j'.base)ᶜ := by
    rw [Scheme.Hom.range_geometricFiberMap, Scheme.Hom.range_geometricFiberMap, hij,
      Set.preimage_compl]
  have : IsSeparated f :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (IsPullback.of_hasPullback _ _) ‹_›
  have : QuasiSeparatedSpace a.geometricFiber := quasiSeparatedSpace_of_quasiSeparated f
  let K : DerivedCategory.Plus (Sheaf a.geometricFiber.smallEtaleTopology A) :=
    (DerivedCategory.Plus.singleFunctor _ 0).obj
      ((Etale.upperStar A a.geometricFiberProj).obj (constantTorsionSheaf Λ Y))
  let cf := HasCompactification.compactification f
  let cg : Compactification (j' ≫ f) := compactificationOfEq
    (Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure j rfl)
    (HasCompactification.compactification (j ≫ a).geometricFiberToAlgebraicClosure)
  let ch : Compactification (i' ≫ f) := compactificationOfEq
    (Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure i rfl)
    (HasCompactification.compactification (i ≫ a).geometricFiberToAlgebraicClosure)
  obtain ⟨T, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩, hT, -⟩ :=
    Etale.exists_compactSupport_openClosed_triangle Λ f j' i' hij' K cf cg ch
  let G := Etale.rightDerivedGlobalSections A (Spec (.of (AlgebraicClosure k)))
  let T' := G.mapTriangle.obj T
  have hT' : T' ∈ distTriang _ := G.map_distinguished T hT
  -- the restrictions of `K` to the open and closed parts
  let K₁ : (Etale.upperStar A j').mapDerivedCategoryPlus.obj K ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((Etale.upperStar A (j ≫ a).geometricFiberProj).obj (constantTorsionSheaf Λ V)) :=
    ((Etale.upperStar A j').mapDerivedCategoryPlusSingleFunctor 0).app _ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((Etale.upperStar A j').mapIso (upperStarConstantTorsionSheafIso Λ _) ≪≫
          upperStarConstantTorsionSheafIso Λ j' ≪≫
            (upperStarConstantTorsionSheafIso Λ _).symm)
  let K₃ : (Etale.upperStar A i').mapDerivedCategoryPlus.obj K ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((Etale.upperStar A (i ≫ a).geometricFiberProj).obj (constantTorsionSheaf Λ Z)) :=
    ((Etale.upperStar A i').mapDerivedCategoryPlusSingleFunctor 0).app _ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((Etale.upperStar A i').mapIso (upperStarConstantTorsionSheafIso Λ _) ≪≫
          upperStarConstantTorsionSheafIso Λ i' ≪≫
            (upperStarConstantTorsionSheafIso Λ _).symm)
  have iso₁ (n : ℤ) : (DerivedCategory.homologyFunctor A n).obj T'.obj₁ ≅
      torsionCompactCohomology Λ (j ≫ a) (constantTorsionSheaf Λ V) n :=
    (DerivedCategory.homologyFunctor A n).mapIso (G.mapIso (e₁ ≪≫
      (Etale.rightDerivedLowerShriekOfCompactificationPlusCompatibility A cg).app _ ≪≫
        (Etale.rightDerivedLowerShriekOfCompactification A cg).mapIso
          (DerivedCategory.Plus.ι.mapIso K₁)))
  have iso₂ (n : ℤ) : (DerivedCategory.homologyFunctor A n).obj T'.obj₂ ≅
      torsionCompactCohomology Λ a (constantTorsionSheaf Λ Y) n :=
    (DerivedCategory.homologyFunctor A n).mapIso (G.mapIso (e₂ ≪≫
      (Etale.rightDerivedLowerShriekOfCompactificationPlusCompatibility A cf).app K))
  have iso₃ (n : ℤ) : (DerivedCategory.homologyFunctor A n).obj T'.obj₃ ≅
      torsionCompactCohomology Λ (i ≫ a) (constantTorsionSheaf Λ Z) n :=
    (DerivedCategory.homologyFunctor A n).mapIso (G.mapIso (e₃ ≪≫
      (Etale.rightDerivedLowerShriekOfCompactificationPlusCompatibility A ch).app _ ≪≫
        (Etale.rightDerivedLowerShriekOfCompactification A ch).mapIso
          (DerivedCategory.Plus.ι.mapIso K₃)))
  have := Etale.isConstructibleSheaf_constantSheaf_self Λ Y
  have := Etale.isConstructibleSheaf_constantSheaf_self Λ V
  have := Etale.isConstructibleSheaf_constantSheaf_self Λ Z
  have h₁ (n : ℤ) : FiniteDimensional Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₁) :=
    have := finiteDimensional_torsionCompactCohomology Λ (j ≫ a) hΛ (constantTorsionSheaf Λ V) n
    LinearEquiv.finiteDimensional (iso₁ n).toLinearEquiv.symm
  have h₂ (n : ℤ) : FiniteDimensional Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₂) :=
    have := finiteDimensional_torsionCompactCohomology Λ a hΛ (constantTorsionSheaf Λ Y) n
    LinearEquiv.finiteDimensional (iso₂ n).toLinearEquiv.symm
  have h₃ (n : ℤ) : FiniteDimensional Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₃) :=
    have := finiteDimensional_torsionCompactCohomology Λ (i ≫ a) hΛ (constantTorsionSheaf Λ Z) n
    LinearEquiv.finiteDimensional (iso₃ n).toLinearEquiv.symm
  have r₁ : (fun n : ℤ ↦ Module.finrank Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₁)) =
      fun n ↦ Module.finrank Λ (torsionCompactCohomology Λ (j ≫ a) (constantTorsionSheaf Λ V) n) :=
    funext fun n ↦ (iso₁ n).toLinearEquiv.finrank_eq
  have r₂ : (fun n : ℤ ↦ Module.finrank Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₂)) =
      fun n ↦ Module.finrank Λ (torsionCompactCohomology Λ a (constantTorsionSheaf Λ Y) n) :=
    funext fun n ↦ (iso₂ n).toLinearEquiv.finrank_eq
  have r₃ : (fun n : ℤ ↦ Module.finrank Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₃)) =
      fun n ↦ Module.finrank Λ (torsionCompactCohomology Λ (i ≫ a) (constantTorsionSheaf Λ Z) n) :=
    funext fun n ↦ (iso₃ n).toLinearEquiv.finrank_eq
  have s₁ := finite_support_finrank_torsionCompactCohomology Λ (j ≫ a) hΛ (constantTorsionSheaf Λ V)
  have s₃ := finite_support_finrank_torsionCompactCohomology Λ (i ≫ a) hΛ (constantTorsionSheaf Λ Z)
  rw [← r₁] at s₁
  rw [← r₃] at s₃
  have key := finsum_negOnePow_finrank_homology_obj₂ T' hT' s₁ s₃
  unfold torsionCompactEulerCharacteristic
  have d₁ : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₁) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ (torsionCompactCohomology Λ (j ≫ a) (constantTorsionSheaf Λ V) n) : ℤ) :=
    finsum_congr fun n ↦ by rw [congrFun r₁ n]
  have d₂ : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₂) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ (torsionCompactCohomology Λ a (constantTorsionSheaf Λ Y) n) : ℤ) :=
    finsum_congr fun n ↦ by rw [congrFun r₂ n]
  have d₃ : ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ ((DerivedCategory.homologyFunctor A n).obj T'.obj₃) : ℤ) =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) *
        (Module.finrank Λ (torsionCompactCohomology Λ (i ≫ a) (constantTorsionSheaf Λ Z) n) : ℤ) :=
    finsum_congr fun n ↦ by rw [congrFun r₃ n]
  rw [← d₁, ← d₂, ← d₃]
  exact key

end Excision

section Point

variable {k : Type u} [Field k]

/-- **The geometric points of a finite separable extension.** For a finite separable extension
`L/k`, the geometric fibre `Spec(L) ×_k k̄ ≅ Spec(k̄ ⊗_k L)` has exactly `[L : k]` points and
dimension zero. -/
theorem natCard_geometricFiber_specMap (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]
    [Algebra.IsSeparable k L] :
    Nat.card (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber =
        Module.finrank k L ∧
      topologicalKrullDim (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber ≤ 0 := by
  let B := AlgebraicClosure k ⊗[k] L
  let e : (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber ≅ Spec (.of B) :=
    pullbackSymmetry _ _ ≪≫ pullbackSpecIso k (AlgebraicClosure k) L
  let h := Scheme.homeoOfIso e
  have : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  have : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale k L := {}
  have : IsArtinianRing B := isArtinian_of_tower (AlgebraicClosure k) inferInstance
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr h.toEquiv]
    have := Fintype.ofFinite (PrimeSpectrum B)
    have h1 := (Algebra.FormallyEtale.equivPiOfIsSepClosed (AlgebraicClosure k)
      B).toLinearEquiv.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_baseChange] at h1
    rw [h1, ← Nat.card_eq_fintype_card]
    rfl
  · rw [IsHomeomorph.topologicalKrullDim_eq h h.isHomeomorph]
    change topologicalKrullDim (PrimeSpectrum B) ≤ 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact_mod_cast (Ring.krullDimLE_iff (R := B) (n := 0)).mp inferInstance

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ]

set_option synthInstance.maxHeartbeats 400000 in
/-- **The compact-support Euler characteristic of a point.** For a finite separable extension
`L/k` and a finite field `Λ`, `χ_c((Spec L)_k̄, Λ) = [L : k]`: the geometric fibre is a finite
set of `[L : k]` points with residue field `k̄`, so `H⁰ = Λ^{[L : k]}` and the higher cohomology
vanishes. -/
theorem torsionCompactEulerCharacteristic_constant_specMap
    (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L] :
    torsionCompactEulerCharacteristic Λ (Spec.map (CommRingCat.ofHom (algebraMap k L)))
      (constantTorsionSheaf Λ (Spec (.of L))) = Module.finrank k L := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsProper
      (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) inferInstance
  obtain ⟨hcard, hdim⟩ := natCard_geometricFiber_specMap (k := k) L
  have : QuasiSeparatedSpace (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber :=
    quasiSeparatedSpace_of_quasiSeparated
      (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiberToAlgebraicClosure
  have := (Scheme.finite_and_isClosed_singleton_of_topologicalKrullDim_le_zero
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiberToAlgebraicClosure hdim).1
  have := Fintype.ofFinite (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber
  have hp : Fact (ringChar Λ).Prime := ⟨CharP.prime_ringChar Λ⟩
  have hb (q : ℕ) : Nat.card (Sheaf.H ((Spec.map (CommRingCat.ofHom
      (algebraMap k L))).geometricFiber.constantZMod (ringChar Λ)) q) =
        ringChar Λ ^ (if q = 0 then Module.finrank k L else 0) := by
    rcases q with _ | q
    · obtain ⟨e⟩ := nonempty_addEquiv_sheafH_zero_pi_sheafFiber
        (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiberToAlgebraicClosure hdim
        ((Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber.constantZMod
          (ringChar Λ))
      rw [Nat.card_congr e.toEquiv, Nat.card_pi]
      have hx (x : (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber) :
          Nat.card (((Scheme.pointSmallEtale
            ((Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber.algClosurePoint
              x)).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
            ((Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber.constantZMod
              (ringChar Λ))) = ringChar Λ := by
        have : PreservesFilteredColimitsOfSize.{u, u}
            (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
          preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
        have e' := ((Scheme.pointSmallEtale
          ((Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber.algClosurePoint
            x)).sheafFiberConstantSheafIso
              (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ringChar Λ))))).addCommGroupIsoToAddEquiv
        exact (Nat.card_congr e'.toEquiv).trans (by simp)
      simp only [hx, Finset.prod_const, Finset.card_univ, ← hcard, Nat.card_eq_fintype_card,
        ite_true]
    · have := subsingleton_sheafH_of_topologicalKrullDim_le_zero
        (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiberToAlgebraicClosure hdim
        ((Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber.constantZMod
          (ringChar Λ)) q
      simp
  have hdimq (q : ℕ) := finrank_cohomology_constantTorsionSheaf Λ
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber q (hb q)
  have hfr (i : ℤ) : Module.finrank Λ (torsionCompactCohomology Λ
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) (constantTorsionSheaf Λ (Spec (.of L))) i) =
        if i = 0 then Module.finrank k L else 0 := by
    rcases lt_or_ge i 0 with hi | hi
    · have h := Etale.isZero_cohomology_singleFunctor_of_neg Λ
        (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber
        (constantTorsionSheaf Λ (Spec.map (CommRingCat.ofHom (algebraMap k L))).geometricFiber) hi
      have := ModuleCat.isZero_iff_subsingleton.1
        (h.of_iso (torsionCompactCohomologyConstantIso Λ _ i))
      rw [Module.finrank_zero_of_subsingleton]
      simp [hi.ne]
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [(torsionCompactCohomologyConstantIso Λ _ (q : ℤ)).toLinearEquiv.finrank_eq,
        (hdimq q).2]
      simp
  unfold torsionCompactEulerCharacteristic
  rw [finsum_eq_single _ (0 : ℤ) fun i hi ↦ by simp [hfr i, hi], hfr 0]
  simp

end Point

section Removal

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ] {k : Type u} [Field k]

omit [Finite Λ] in
/-- For a fixed sheaf `G`, two equal structure morphisms `b₁ = b₂` (each with a compactification)
give the same compact-support Euler characteristic of `G`. -/
theorem torsionCompactEulerCharacteristic_congr_hom {X : Scheme.{u}} {b₁ b₂ : X ⟶ Spec (.of k)}
    (h : b₁ = b₂) [HasCompactification b₁] [HasCompactification b₂]
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    torsionCompactEulerCharacteristic Λ b₁ G = torsionCompactEulerCharacteristic Λ b₂ G := by
  subst h
  rfl

omit [Finite Λ] in
/-- The compact-support Euler characteristic of the empty scheme vanishes. -/
theorem torsionCompactEulerCharacteristic_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z]
    (b : Z ⟶ Spec (.of k)) [HasCompactification b]
    (G : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    torsionCompactEulerCharacteristic Λ b G = 0 := by
  have : IsEmpty b.geometricFiber := ⟨fun x ↦ isEmptyElim (b.geometricFiberProj x)⟩
  have hz (n : ℤ) : Module.finrank Λ (torsionCompactCohomology Λ b G n) = 0 := by
    have h0 := Scheme.Etale.isZero_sheaf_of_isEmpty
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) b.geometricFiberProj).obj G)
    have h1 := Functor.map_isZero (DerivedCategory.singleFunctor
      (Sheaf b.geometricFiber.smallEtaleTopology (ModuleCat.{u + 1} Λ)) 0) h0
    have h2 := Functor.map_isZero (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} Λ)
      b.geometricFiberToAlgebraicClosure) h1
    have h3 := Functor.map_isZero (Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} Λ)
      (Spec (.of (AlgebraicClosure k)))) h2
    have h4 := Functor.map_isZero (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) n) h3
    have : Subsingleton (torsionCompactCohomology Λ b G n) := ModuleCat.isZero_iff_subsingleton.1 h4
    exact Module.finrank_zero_of_subsingleton
  simp [torsionCompactEulerCharacteristic, hz]

variable {Y : Scheme.{u}} [IsNoetherian Y] (a : Y ⟶ Spec (.of k)) [IsSeparated a]
  [LocallyOfFiniteType a]

set_option synthInstance.maxHeartbeats 400000 in
/-- `χ_c` of the open subscheme `⊤` of `Y` is that of `Y`. -/
theorem torsionCompactEulerCharacteristic_constant_top (hΛ : ringChar Λ ≠ ringChar k) :
    torsionCompactEulerCharacteristic Λ ((⊤ : Y.Opens).ι ≫ a)
        (constantTorsionSheaf Λ (⊤ : Y.Opens)) =
      torsionCompactEulerCharacteristic Λ a (constantTorsionSheaf Λ Y) := by
  have h := torsionCompactEulerCharacteristic_constant_openClosed Λ hΛ a (⊤ : Y.Opens).ι
    (⊤ : Y.Opens).closedComplement
    (by rw [Scheme.Opens.range_closedComplement, Scheme.Opens.range_ι])
  have := Set.range_eq_empty_iff.mp (show Set.range (⊤ : Y.Opens).closedComplement.base = ∅ by
    rw [Scheme.Opens.range_closedComplement]
    simp)
  rw [h, torsionCompactEulerCharacteristic_of_isEmpty Λ ((⊤ : Y.Opens).closedComplement ≫ a),
    add_zero]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Removing a closed point.** Let `W` be an open subscheme of `Y` and `y ∈ W` a closed point of
`Y` with finite residue field, over a finite field `k`. Then
`χ_c(W_k̄, Λ) = χ_c((W ∖ {y})_k̄, Λ) + [κ(y) : k]`. -/
theorem torsionCompactEulerCharacteristic_constant_removePoint [Finite k]
    (hΛ : ringChar Λ ≠ ringChar k) (W : Y.Opens) (y : Y) (hyW : y ∈ W)
    (hy : IsClosed ({y} : Set Y)) (hfin : Finite (Y.residueField y)) :
    torsionCompactEulerCharacteristic Λ (W.ι ≫ a) (constantTorsionSheaf Λ W) =
      torsionCompactEulerCharacteristic Λ ((W ⊓ ⟨{y}ᶜ, hy.isOpen_compl⟩ : Y.Opens).ι ≫ a)
          (constantTorsionSheaf Λ (W ⊓ ⟨{y}ᶜ, hy.isOpen_compl⟩ : Y.Opens)) +
        a.degreeOver y := by
  let W' : Y.Opens := W ⊓ ⟨{y}ᶜ, hy.isOpen_compl⟩
  let y' : W.toScheme := ⟨y, hyW⟩
  have hy' : IsClosed ({y'} : Set W.toScheme) := by
    have h := hy.preimage W.ι.continuous
    convert h using 1
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h⟩
  have : IsClosedImmersion (W.toScheme.fromSpecResidueField y') :=
    isClosed_singleton_iff_isClosedImmersion.1 hy'
  have hle : W' ≤ W := inf_le_left
  have hij : Set.range (W.toScheme.fromSpecResidueField y').base =
      (Set.range (Y.homOfLE hle).base)ᶜ := by
    rw [Scheme.range_fromSpecResidueField]
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_range]
    constructor
    · rintro rfl ⟨⟨x, hx⟩, hxz⟩
      rw [Scheme.homOfLE_apply'] at hxz
      have := congrArg Subtype.val hxz
      exact hx.2 this
    · intro h
      by_contra hne
      exact h ⟨⟨z.1, z.2, fun hz ↦ hne (Subtype.ext hz)⟩, Scheme.homOfLE_apply' hle z.1 _⟩
  have h := torsionCompactEulerCharacteristic_constant_openClosed Λ hΛ (W.ι ≫ a)
    (Y.homOfLE hle) (W.toScheme.fromSpecResidueField y') hij
  rw [h, torsionCompactEulerCharacteristic_congr_hom Λ (Y.homOfLE_ι_assoc hle a)]
  congr 1
  -- the point term
  have hspec := Scheme.Hom.specMap_residueFieldAlgebraMap (W.ι ≫ a) y'
  let := ((W.ι ≫ a).residueFieldAlgebraMap y').toAlgebra
  have : Finite (Y.residueField (W.ι y')) := hfin
  have : Finite (W.toScheme.residueField y') :=
    Finite.of_equiv _ (asIso (W.ι.residueFieldMap y')).commRingCatIsoToRingEquiv.toEquiv
  have : Module.Finite k (W.toScheme.residueField y') := Module.Finite.of_finite
  have : Algebra.IsSeparable k (W.toScheme.residueField y') := inferInstance
  have : IsFinite (Spec.map (CommRingCat.ofHom ((W.ι ≫ a).residueFieldAlgebraMap y'))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  rw [← torsionCompactEulerCharacteristic_congr_hom Λ hspec]
  refine (torsionCompactEulerCharacteristic_constant_specMap Λ
    (W.toScheme.residueField y')).trans ?_
  exact congrArg (fun n : ℕ ↦ (n : ℤ)) (Scheme.Hom.degreeOver_comp_of_isIso W.ι a y')

set_option synthInstance.maxHeartbeats 400000 in
/-- **Removing finitely many closed points.** For a finite set `S` of closed points of `Y` with
finite residue fields, over a finite field `k`, and `W = Y ∖ S`,
`χ_c(W_k̄, Λ) = χ_c(Y_k̄, Λ) - Σ_{y ∈ S} [κ(y) : k]`. -/
theorem torsionCompactEulerCharacteristic_constant_compl_finset [Finite k]
    (hΛ : ringChar Λ ≠ ringChar k) (S : Finset Y.finitePoints) (W : Y.Opens)
    (hW : (W : Set Y) = (⋃ y ∈ S, {y.1})ᶜ) :
    torsionCompactEulerCharacteristic Λ (W.ι ≫ a) (constantTorsionSheaf Λ W) =
      torsionCompactEulerCharacteristic Λ a (constantTorsionSheaf Λ Y) -
        ∑ y ∈ S, (a.degreeOver y.1 : ℤ) := by
  classical
  have hcl (y : Y.finitePoints) : IsClosed ({y.1} : Set Y) :=
    (Set.ext_iff.mp a.finitePoints_eq_closedPoints y.1).mp y.2
  induction S using Finset.induction_on generalizing W with
  | empty =>
    obtain rfl : W = ⊤ := TopologicalSpace.Opens.ext (by simpa using hW)
    rw [torsionCompactEulerCharacteristic_constant_top Λ a hΛ]
    simp
  | insert y S hyS ih =>
    let W₀ : Y.Opens :=
      ⟨(⋃ z ∈ S, {z.1})ᶜ, (isClosed_biUnion_finset fun z _ ↦ hcl z).isOpen_compl⟩
    have hyW₀ : y.1 ∈ W₀ := by
      change y.1 ∈ (⋃ z ∈ S, {z.1})ᶜ
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff, not_exists]
      intro z hz hyz
      exact hyS (Subtype.ext hyz ▸ hz)
    obtain rfl : W = W₀ ⊓ ⟨{y.1}ᶜ, (hcl y).isOpen_compl⟩ := by
      refine TopologicalSpace.Opens.ext ?_
      rw [hW, TopologicalSpace.Opens.coe_inf, Finset.set_biUnion_insert, Set.compl_union,
        Set.inter_comm]
      rfl
    have h₁ := torsionCompactEulerCharacteristic_constant_removePoint Λ a hΛ W₀ y.1 hyW₀
      (hcl y) y.2
    have h₂ := ih W₀ rfl
    rw [Finset.sum_insert hyS]
    linarith

end Removal

section Curve

open TopologicalSpace in
/-- In an irreducible `T₀` space of dimension at most one, a point outside a nonempty open subset
is closed: otherwise its closure would be a proper irreducible closed subset strictly containing
another one, or the whole space. -/
theorem isClosed_singleton_of_notMem_of_topologicalKrullDim_le_one {T : Type*}
    [TopologicalSpace T] [T0Space T] [IrreducibleSpace T] (hT : topologicalKrullDim T ≤ 1)
    {U : Set T} (hU : IsOpen U) (hne : U.Nonempty) {x : T} (hx : x ∉ U) :
    IsClosed ({x} : Set T) := by
  rw [topologicalKrullDim, Order.krullDim_le_one_iff] at hT
  let Z : IrreducibleCloseds T :=
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  rcases hT Z with hmin | hmax
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    let Y : IrreducibleCloseds T :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hYZ : Y ≤ Z := SetLike.coe_subset_coe.1
      (closure_minimal (Set.singleton_subset_iff.2 hy) isClosed_closure)
    have hxy : x ∈ closure {y} := SetLike.coe_subset_coe.2 (hmin hYZ) (subset_closure rfl)
    exact ((specializes_iff_mem_closure.2 hy).antisymm
      (specializes_iff_mem_closure.2 hxy)).eq.symm
  · exfalso
    let V : IrreducibleCloseds T :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
    have hVZ : V ≤ Z := hmax (SetLike.coe_subset_coe.1 (Set.subset_univ _))
    obtain ⟨u, hu⟩ := hne
    have hu' : u ∈ closure ({x} : Set T) := SetLike.coe_subset_coe.2 hVZ (Set.mem_univ u)
    obtain ⟨_, hxU, rfl⟩ := mem_closure_iff.1 hu' U hU hu
    exact hx hxU

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ] {k : Type u} [Field k] [Finite k]

set_option synthInstance.maxHeartbeats 400000 in
/-- **`χ_c` of an open subset of a curve.** Let `Y` be an integral scheme smooth of relative
dimension one, separated and of finite type over a finite field `k`, `V ⊆ Y` a nonempty open
subset and `Λ` a finite field of characteristic different from that of `k`. Then
`χ_c(V_k̄, Λ) = χ_c(Y_k̄, Λ) - Σ_{y ∉ V} deg(y)`, the sum over the closed points of `Y` outside
`V`. -/
theorem torsionCompactEulerCharacteristic_constant_openOver (hΛ : ringChar Λ ≠ ringChar k)
    (Y : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsIntegral Y.left] (V : Y.left.Opens)
    [Nonempty V] :
    torsionCompactEulerCharacteristic Λ (openOver Y V).hom (constantTorsionSheaf Λ V) =
      torsionCompactEulerCharacteristic Λ Y.hom (constantTorsionSheaf Λ Y.left) -
        ∑ᶠ (y : Y.left.finitePoints) (_ : y.1 ∉ V), (Y.hom.degreeOver y.1 : ℤ) := by
  classical
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := {}
  have hfin : {y : Y.left.finitePoints | y.1 ∉ V}.Finite :=
    (finite_compl_of_smoothOfRelativeDimension_one Y V).preimage Subtype.val_injective.injOn
  have hdim : topologicalKrullDim Y.left ≤ 1 := by
    simpa using topologicalKrullDim_le_of_smoothOfRelativeDimension Y.hom 1
  obtain ⟨⟨v, hv⟩⟩ := ‹Nonempty V›
  have hW : (V : Set Y.left) = (⋃ y ∈ hfin.toFinset, {y.1})ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, exists_prop, not_exists, not_and]
    constructor
    · rintro hx y hy rfl
      exact hy hx
    · intro h
      by_contra hx
      have hcl := isClosed_singleton_of_notMem_of_topologicalKrullDim_le_one hdim V.isOpen
        ⟨v, hv⟩ hx
      have hmem : x ∈ Y.left.finitePoints := by
        rw [Y.hom.finitePoints_eq_closedPoints]
        exact hcl
      exact h ⟨x, hmem⟩ hx rfl
  rw [finsum_prop_eq_finset_sum hfin.toFinset (fun y ↦ by simp)]
  exact torsionCompactEulerCharacteristic_constant_compl_finset Λ Y.hom hΛ hfin.toFinset V hW

end Curve

section Different

attribute [local instance] curveStalkFunctionFieldAlgebra curveStalkAlgebra

variable (κ : Type u) [Field κ] [PerfectField κ] {X Y : Scheme.{u}} [X.Over (Spec (.of κ))]
  [Y.Over (Spec (.of κ))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of κ))] [IsIntegral X]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))] [IsIntegral Y] [IsLocallyNoetherian Y]
  (f : Y ⟶ X) [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
  (hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.functionField Y.functionField)

include κ hsep in
/-- **The different exponent vanishes on the étale locus.** If `f` is étale over an open `U` of
`X`, then `δ_y = 0` at every closed point `y` of `f⁻¹(U)`: the stalk map
`𝒪_{X,f(y)} → 𝒪_{Y,y}` is formally unramified, so `Ω_{𝒪_{Y,y}/𝒪_{X,f(y)}} = 0`, and this module
is the cokernel whose length is `δ_y` (`stalkDifferentialsCokernelLength_eq`). -/
theorem curveDifferentExponent_eq_zero_of_etale (U : X.Opens) [Etale (f ∣_ U)] (y : Y)
    (hyU : f y ∈ U) (hy : IsClosed {y}) : curveDifferentExponent f y = 0 := by
  have hu : (f.stalkMap y).hom.FormallyUnramified :=
    (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
      (morphismRestrictStalkMap f U ⟨y, hyU⟩)).mp
        (FormallyUnramified.stalkMap (f ∣_ U) (⟨y, hyU⟩ : (f ⁻¹ᵁ U).toScheme))
  have h := stalkDifferentialsCokernelLength_eq κ f hgen hsep y hy
  suffices h0 : stalkDifferentialsCokernelLength κ f y = 0 by
    rw [h0] at h
    exact_mod_cast h.symm
  dsimp only [stalkDifferentialsCokernelLength]
  have : Algebra.FormallyUnramified (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := hu
  rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
    KaehlerDifferential.range_mapBaseChange, LinearMap.ker_eq_top]
  exact Subsingleton.elim _ _

end Different

section Separable

/-- **Separability of the function field extension of a generically étale morphism.** If
`f : Y ⟶ X` is a morphism locally of finite type of integral schemes, étale over an open `U` with
nonempty preimage, and maps the generic point to the generic point, then `κ(Y)/κ(X)` is
separable: `κ(f⁻¹(U)) = κ(Y)` is separable over `κ(X)` since `f⁻¹(U) → X` is formally
unramified (`isSeparable_functionFieldMap`). -/
theorem isSeparable_functionField_of_locallyOfFiniteType_of_etale_morphismRestrict {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [LocallyOfFiniteType f] (U : X.Opens) [Nonempty (f ⁻¹ᵁ U)]
    [Etale (f ∣_ U)] (hgen : f (genericPoint Y) = genericPoint X) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    Algebra.IsSeparable X.functionField Y.functionField := by
  have : FormallyUnramified ((f ⁻¹ᵁ U).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hι : (f ⁻¹ᵁ U).ι (genericPoint (f ⁻¹ᵁ U)) = genericPoint Y :=
    genericPoint_eq_of_isOpenImmersion _
  have hg : ((f ⁻¹ᵁ U).ι ≫ f) (genericPoint (f ⁻¹ᵁ U)) = genericPoint X := by
    rw [Scheme.Hom.comp_apply, hι, hgen]
  have hs := isSeparable_functionFieldMap ((f ⁻¹ᵁ U).ι ≫ f) hg
  have hcomp := functionFieldMap_comp (f ⁻¹ᵁ U).ι f hι hgen
  let := (f.functionFieldMap hgen).hom.toAlgebra
  let := (((f ⁻¹ᵁ U).ι ≫ f).functionFieldMap hg).hom.toAlgebra
  let φ : Y.functionField →ₐ[X.functionField] (f ⁻¹ᵁ U).toScheme.functionField :=
    { ((f ⁻¹ᵁ U).ι.functionFieldMap hι).hom with
      commutes' := fun r ↦ by
        change _ = (((f ⁻¹ᵁ U).ι ≫ f).functionFieldMap hg).hom r
        rw [hcomp]
        rfl }
  exact Algebra.IsSeparable.of_algHom _ _ φ

end Separable

section OpenCurve

set_option synthInstance.maxHeartbeats 400000 in
/-- **The coherent Riemann–Hurwitz formula in torsion form.** For a finite morphism
`f : Y ⟶ X` of proper smooth integral curves over a finite field `k` with separable extension
of function fields of degree `n`, and a finite field `Λ` of characteristic different from that of
`k`, `χ(Y_k̄, Λ) = n χ(X_k̄, Λ) - Σ_y deg(y) δ_y`, the sum over the closed points of `Y`. -/
theorem torsionCompactEulerCharacteristic_constant_riemannHurwitz (k : Type u) [Field k]
    [Fintype k] (X Y : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsIntegral X.left] [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (hsep : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField)
    (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (hΛ : ringChar Λ ≠ ringChar k) :
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    torsionCompactEulerCharacteristic Λ Y.hom (constantTorsionSheaf Λ Y.left) =
      (Module.finrank X.left.functionField Y.left.functionField : ℤ) *
          torsionCompactEulerCharacteristic Λ X.hom (constantTorsionSheaf Λ X.left) -
        ∑ᶠ y : Y.left.finitePoints,
          (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ) := by
  have : Fact (ringChar Λ).Prime := ⟨CharP.prime_ringChar Λ⟩
  have : Fact (ringChar k ≠ ringChar Λ) := ⟨hΛ.symm⟩
  have hRH := (finitePushforwardRiemannHurwitz k (ringChar Λ) X Y f hgen hsep inferInstance).2
  rw [compactEulerCharacteristic_unit_eq_two_mul_eulerChar,
    compactEulerCharacteristic_unit_eq_two_mul_eulerChar] at hRH
  rw [(torsionCompactEulerCharacteristic_constant_of_isProper Y Λ hΛ).2.2,
    (torsionCompactEulerCharacteristic_constant_of_isProper X Λ hΛ).2.2]
  exact hRH

set_option synthInstance.maxHeartbeats 400000 in
/-- Proof of `TorsionOpenCurveRiemannHurwitzStatement`. -/
theorem torsionOpenCurveRiemannHurwitz : TorsionOpenCurveRiemannHurwitzStatement.{u} := by
  intro k _ _ X Y _ _ _ _ _ _ f _ U _ _ _ hgen Λ _ _ hΛ
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have hsep := isSeparable_functionField_of_locallyOfFiniteType_of_etale_morphismRestrict f.left U hgen
  have hRH := torsionCompactEulerCharacteristic_constant_riemannHurwitz k X Y f hgen hsep Λ hΛ
  have hV := torsionCompactEulerCharacteristic_constant_openOver Λ hΛ Y (f.left ⁻¹ᵁ U)
  have hU := torsionCompactEulerCharacteristic_constant_openOver Λ hΛ X U
  -- the different exponents vanish over `U`
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 X.hom›
  have : SmoothOfRelativeDimension 1 (Y.left ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 Y.hom›
  have hδV (y : Y.left.finitePoints) (hy : y.1 ∈ f.left ⁻¹ᵁ U) :
      curveDifferentExponent f.left y.1 = 0 :=
    curveDifferentExponent_eq_zero_of_etale k f.left hgen hsep U y.1 hy
      ((Set.ext_iff.mp Y.hom.finitePoints_eq_closedPoints y.1).mp y.2)
  -- finite sets of points outside `f⁻¹(U)` and `U`
  have hS : {y : Y.left.finitePoints | y.1 ∉ f.left ⁻¹ᵁ U}.Finite :=
    (finite_compl_of_smoothOfRelativeDimension_one Y (f.left ⁻¹ᵁ U)).preimage
      Subtype.val_injective.injOn
  have hT : {z : X.left.finitePoints | z.1 ∉ U}.Finite :=
    (finite_compl_of_smoothOfRelativeDimension_one X U).preimage Subtype.val_injective.injOn
  have hδ : ∑ᶠ y : Y.left.finitePoints,
      (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ) =
      ∑ y ∈ hS.toFinset, (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ) := by
    refine finsum_eq_sum_of_support_subset _ fun y hy ↦ ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro hyV
    exact hy (by simp [hδV y hyV])
  -- regrouping by fibres
  have hfib : ∑ y ∈ hS.toFinset,
      (f.left.ramificationIndex y.1 : ℤ) * (Y.hom.degreeOver y.1 : ℤ) =
      (Module.finrank X.left.functionField Y.left.functionField : ℤ) *
        ∑ z ∈ hT.toFinset, (X.hom.degreeOver z.1 : ℤ) := by
    rw [← finsum_prop_eq_finset_sum (P := fun y : Y.left.finitePoints ↦ y.1 ∉ f.left ⁻¹ᵁ U)
      hS.toFinset (fun y ↦ by simp), ← finsum_notMem_finsum_fibre f U,
      finsum_prop_eq_finset_sum hT.toFinset (fun z ↦ by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [finsum_finitePoints_fibre_eq_sum f z.1,
      sum_fibreFinset_ramificationIndex_mul_degreeOver f hgen z]
  rw [finsum_prop_eq_finset_sum hS.toFinset (fun y ↦ by simp)] at hV ⊢
  rw [finsum_prop_eq_finset_sum hT.toFinset (fun z ↦ by simp)] at hU
  rw [hδ] at hRH
  have hsplit : ∑ y ∈ hS.toFinset, (Y.hom.degreeOver y.1 : ℤ) *
      ((curveDifferentExponent f.left y.1 : ℤ) + 1 - f.left.ramificationIndex y.1) =
      ∑ y ∈ hS.toFinset, (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ) +
        ∑ y ∈ hS.toFinset, (Y.hom.degreeOver y.1 : ℤ) -
          ∑ y ∈ hS.toFinset, (f.left.ramificationIndex y.1 : ℤ) * (Y.hom.degreeOver y.1 : ℤ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsplit]
  linear_combination hV - (Module.finrank X.left.functionField Y.left.functionField : ℤ) * hU +
    hRH - hfib

end OpenCurve

end Langlands.Henniart.Laumon
