import Langlands.Geometry.LambdaAdicWeilSheaf

/-! # The Weil sheaf of a lisse reduction system: the intermediate statements

The existence statement `LambdaAdicWeilSheafStatement` of `Langlands.Geometry.LambdaAdicWeilSheaf`
splits along the joints of its design into five statements:

- `FibreLatticeStatement`: the realization of the pulled-back system `S = L ⋙ p^*` on the
  geometric fibre `X̄` is a lisse `ℓ`-adic sheaf placed in degree zero (the lattice step);
- `WeilSheafDataOfLatticeStatement`: once the realization is such a sheaf, Weil sheaf data
  `WeilSheafData X₀ D L` exist (the Weil structure taken from the realized Frobenius
  correspondence, and its coherence with every power of the Frobenius);
- `StalkFrobeniusStatement`, `ClosedPointStalkFrobeniusStatement` and
  `CohomologyFrobeniusStatement`: every such data satisfy (S′), (S′) implies (S), and (C) holds
  when the geometric fibre is proper.

The module proves `ClosedPointStalkFrobeniusStatement` (`closedPointStalkFrobenius`) and that the
other four statements imply the existence statement (`lambdaAdicWeilSheafReduction`); it states
those four and does not prove them.

It also proves `fibreFrobeniusLift_left_eq`: a lift `Fj` of the `j`-th power of the Frobenius
of `X₀` to `X̄` over `k̄` is `F ≫ Frʲ`, with `F` the absolute `|k|ʲ`-power Frobenius of `X̄` and `Fr`
the geometric Galois Frobenius. This is the hypothesis `hFr` of the field
`WeilSheafData.frobenius`, which (S′), (S) and (C) do not assume.

The proof of (S) from (S′): let `y` be a geometric point of `X̄` fixed by a lift `Fj` of the
`j`-th Frobenius power, `j > 0`, and `x` the closed point of `X₀` under it, of degree `d`.

- `y ≫ p` is fixed by `σʲ`: it is fixed by `Φ₀ʲ` because `y` is fixed by `Fj`, and on a
  `k̄`-point of `X₀` the `j`-th power of the `q`-power Frobenius `Φ₀` is `σ⁻ʲ`
  (`specGeometricFrobenius_pow_comp_fixedPoint_comp_proj`). Hence `y ≫ Frʲ = σʲ ≫ y`
  (`fixedPoint_comp_geometricGaloisFrobenius_pow`), the hypothesis of (S′) at `y`, and `x` has
  finite residue field and degree dividing `j` (`fixedPoint_mem_finitePoints_and_degreeOver_dvd`).
- Writing `j = c · d`, the stalks at `y` and at the package's point `s_x` over `x`, both with
  their Frobenius relative to `𝔽_{qʲ}`, are isomorphic Frobenius modules
  (`WeilSheaf.nonempty_equiv_stalkAt`), and the Frobenius of the second is the `c`-th power of
  that of `F.stalk x` (`WeilSheaf.frobeniusEnd_stalkAt_mul`). Composing the isomorphism of (S′)
  with the first gives (S).
-/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz LambdaAdicRealization EtaleSmoothProperPurity
open Langlands.Shimura.Coefficients Langlands.Cohomology.Weights
open scoped CategoryTheory.Obj

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

-- As in `Langlands.Geometry.LambdaAdicWeilSheaf`: the ring structure of `condensedRingObj Λ X`
-- is `Functor.monObjObj`, and two global instances of higher priority are erased.
attribute [-instance] ModuleObjectRingedComparison.coefficientMonoid
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

-- Use the same small-hom localization as the package's bounded constructible category.
noncomputable local instance (priority := 30000) adicDerivedInputs {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Lift

variable {k : Type u} [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]

/-- **The lift of a Frobenius power.** A morphism `Fj : X̄ ⟶ X̄` over `k̄` lifting the `j`-th power
of the Frobenius `Φ₀` of `X₀` (`Fj ≫ p = p ≫ Φ₀ʲ`) is `F ≫ Frʲ`, with `F` the absolute
`|k|ʲ`-power Frobenius of `X̄` and `Fr` the geometric Galois Frobenius. Both `Fj` and the `j`-th
power `Φʲ` of the scheme Frobenius `Φ = Φ₀ × 𝟙` have the same composites with the two projections
of the pullback `X̄`, and the package factors `F = Φʲ ≫ Fr⁻ʲ`
(`Scheme.Hom.iterateFrobenius_geometricFiber_mul_eq`). -/
theorem fibreFrobeniusLift_left_eq (j : ℕ)
    (Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base)
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j)) :
    Fj.left = fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom := by
  have hF := (X₀ ↘ Spec (.of k)).iterateFrobenius_geometricFiber_mul_eq
    (FiniteField.ringChar_prime k) (X₀ ↘ Spec (.of k)).isOfCharacteristic_geometricFiber j
  have hrhs : fibreAbsoluteFrobenius k X₀ j ≫ (fibreGaloisFrobenius k X₀ j).hom =
      End.asHom (End.of (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ^ j) := by
    change (X₀ ↘ Spec (.of k)).geometricFiber.iterateFrobenius _ _ _ ≫ _ = _
    rw [hF, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hrhs]
  apply (X₀ ↘ Spec (.of k)).geometricFiber_hom_ext
  · rw [hFj]
    exact (End.asHom_pow_comp_eq_comp_asHom_pow
      ((X₀ ↘ Spec (.of k)).geometricFiberFrobenius_comp_geometricFiberProj) j).symm
  · have hw : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure =
        (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure := Over.w Fj
    have h1 : (X₀ ↘ Spec (.of k)).geometricFiberFrobenius ≫
        (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure =
        (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure ≫ 𝟙 _ := by
      rw [Category.comp_id,
        (X₀ ↘ Spec (.of k)).geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure]
    have h2 := End.asHom_pow_comp_eq_comp_asHom_pow h1 j
    have h3 : End.asHom (End.of (𝟙 (Spec (.of (AlgebraicClosure k)))) ^ j) = 𝟙 _ := by
      change End.asHom ((1 : End (Spec (.of (AlgebraicClosure k)))) ^ j) = 𝟙 _
      rw [one_pow]
      rfl
    rw [hw, h2, h3, Category.comp_id]

end Lift

section Statements

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

variable (k X₀) in
/-- An `ℓ`-adic sheaf `F₀` on the geometric fibre placed in degree zero, as an object of the
bounded constructible category once its module over `ℚ̲̄_ℓ` (the image under the package's
equivalence `ProEtale.adicSheafEquivCondensedMod`) is constructible. For the carrier of a Weil
sheaf this is `derivedCarrier` (`derivedCarrier_eq_adicDerivedCarrier`). -/
abbrev adicDerivedCarrier (F₀ : AdicSheaf ℓ (geometricFibre k X₀).base.left)
    (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀)) :
    Realized ℓ (geometricFibre k X₀).base.left :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj
      ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀),
    boundedConstructible_singleFunctor_obj _ _ 0 _ hc⟩

omit [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] in
/-- The derived carrier of a Weil sheaf is `adicDerivedCarrier` of its underlying `ℓ`-adic sheaf. -/
theorem derivedCarrier_eq_adicDerivedCarrier [Fact (ringChar k ≠ ℓ)] (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      (condensedCarrier F)) :
    derivedCarrier F hF = adicDerivedCarrier k X₀ F.obj.carrier hF :=
  rfl

end Statements

/-- **The lattice step.** Let `k` be a finite field, `X₀` separated of finite type over `k`, `𝒪`
a complete discrete valuation ring of characteristic zero with finite residue field of
characteristic `ℓ ≠ char k`, `K` its fraction field, `P` a presentation of `K` in `ℚ̄_ℓ` and `D`
realization data over `k̄ = AlgebraicClosure k`. For every lisse reduction system `L` on `X₀`, the
realization of `S = L ⋙ p^*` on the geometric fibre `X̄` (the derived extension of scalars to
`ℚ̲̄_ℓ` of the integral limit `lim_n S_n`) is isomorphic, in the bounded constructible category of
`X̄`, to a lisse `ℓ`-adic sheaf `F₀` on `X̄` placed in degree zero whose module over `ℚ̲̄_ℓ` is
constructible (Bhatt–Scholze, Lemma 6.8.2 and Proposition 6.8.4(1)). -/
def FibreLatticeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [CharZero 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ = ringChar (IsLocalRing.ResidueField 𝒪) →
  ∀ [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] (P : CoefficientPresentation ℓ 𝒪 K)
    (D : RealizationData P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀),
    ∃ (F₀ : AdicSheaf ℓ (geometricFibre k X₀).base.left) (_ : IsAdicLisseSheaf F₀)
      (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
        ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀)),
      Nonempty ((D.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D L) ≅
        adicDerivedCarrier k X₀ F₀ hc)

/-- **The Weil sheaf of the realized Frobenius correspondence.** For comparison data `D` over
`k̄` and a lisse reduction system `L` on `X₀`: if the realization of `S = L ⋙ p^*` on `X̄` is
isomorphic to a lisse `ℓ`-adic sheaf `F₀` on `X̄` placed in degree zero, whose module over
`ℚ̲̄_ℓ` is constructible, then there are Weil sheaf data `WeilSheafData X₀ D L`. (By Weil II,
1.1.14, the Weil structure is the realized Frobenius correspondence of `S` for `j = 1`, carried
to `Fr^* F₀ ≅ F₀` by `Φ^* ≅ Fr^*`; the field `frobenius` for `j > 1` is its compatibility with
composition.) -/
def WeilSheafDataOfLatticeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (𝒪 K : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K)
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
    (F₀ : AdicSheaf ℓ (geometricFibre k X₀).base.left), IsAdicLisseSheaf F₀ →
    ∀ (hc : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
        ((adicSheafEquivCondensedMod ℓ (geometricFibre k X₀).base.left).functor.obj F₀)),
      ((D.realization.realize (geometricFibre k X₀)).obj (fibreSystem X₀ D.realization L) ≅
          adicDerivedCarrier k X₀ F₀ hc) →
        Nonempty (WeilSheafData X₀ D L)

/-- **(S′) for all Weil sheaf data.** Every `W : WeilSheafData X₀ D L` satisfies
`W.StalkFrobenius`: at every geometric point `y` of `X̄` fixed by a lift `Fj` of the `j`-th
Frobenius power, the Library's local operator, extended to `ℚ̄_ℓ` and carried by `D.stalkIso` and
`W.iso`, is conjugate to the Frobenius of the package's stalk `W.weilSheaf.stalkAt y j`. -/
def StalkFrobeniusStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (𝒪 K : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K)
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
    (W : WeilSheafData X₀ D L), W.StalkFrobenius

/-- **(S) from (S′).** Weil sheaf data satisfying (S′) satisfy (S): at a geometric point `y`
fixed by a lift `Fj` of the `j`-th Frobenius power and lying over the closed point `x` of `X₀` of
degree `d`, the same operator is conjugate to the `(j / d)`-th power of the Frobenius of the
package's stalk `W.weilSheaf.stalk x`. -/
def ClosedPointStalkFrobeniusStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (𝒪 K : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K)
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
    (W : WeilSheafData X₀ D L), W.StalkFrobenius → W.ClosedPointStalkFrobenius

/-- **(C) for all Weil sheaf data.** When the geometric fibre is proper over `k̄`, every
`W : WeilSheafData X₀ D L` satisfies `W.CohomologyFrobenius`: in every degree `i` the Library's
operator `frobeniusOperator i φ` for a lift `Fj` of the `j`-th Frobenius power, extended to
`ℚ̄_ℓ` and carried by `D.cohomologyIso` and `W.iso`, is conjugate to the `j`-th power of the
Frobenius of the package's cohomology `W.weilSheaf.cohomology i`. -/
def CohomologyFrobeniusStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X₀ : Scheme.{u}) [X₀.Over (Spec (.of k))]
    [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
    [IsSeparated (X₀ ↘ Spec (.of k))]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
    [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (𝒪 K : Type u) [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
    (P : CoefficientPresentation ℓ 𝒪 K)
    (D : ComparisonData.{u, wX, wY, wR} P (Ω := AlgebraicClosure k)) (L : LisseSystems 𝒪 X₀)
    (W : WeilSheafData X₀ D L) [IsProper (geometricFibre k X₀).base.hom]
    [HasDerivedCategory.{wX} (ModuleSheaf (geometricFibre k X₀).base.left 𝒪)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} 𝒪)], W.CohomologyFrobenius

section Points

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))]

omit [Finite k] in
/-- A fixed geometric point is a section of the structure morphism `a : X̄ → Spec k̄`. -/
theorem fixedPoint_comp_toAlgebraicClosure
    {Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base}
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberToAlgebraicClosure = 𝟙 _ := by
  have h := y.2.1
  simp only [Category.id_comp] at h
  exact h

/-- The image `y ≫ p` in `X₀` of a geometric point `y` fixed by a lift of the `j`-th Frobenius
power is fixed by `σ⁻ʲ = Spec (z ↦ z ^ (qʲ))`: `y ≫ p = y ≫ Fj ≫ p = y ≫ p ≫ Φ₀ʲ`, and
`Φ₀ʲ` acts on `k̄`-points over `k` as `Spec (z ↦ z ^ (qʲ))`. -/
theorem specGeometricFrobenius_pow_comp_fixedPoint_comp_proj (j : ℕ)
    {Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base}
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    (specGeometricFrobenius k ^ j).asIso.inv ≫ y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj := by
  let _ : Fintype k := Fintype.ofFinite k
  have hfix : y.1 = y.1 ≫ Fj.left := by
    have h := y.2.2
    simp only [Category.comp_id] at h
    exact h
  have hF := (X₀ ↘ Spec (.of k)).isFrobenius_modelFrobenius.comp_pow_eq_specMap_frobeniusAlgHom_pow
    (X₀ ↘ Spec (.of k)) (y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj) j
  have hinv := Scheme.Hom.specGeometricFrobenius_pow_inv k j
  rw [AlgHom.toRingHom_eq_coe] at hinv
  rw [hinv, ← hF, Category.assoc, ← hFj, ← Category.assoc, ← hfix]

/-- A geometric point fixed by a lift of the `j`-th Frobenius power satisfies
`y ≫ Frʲ = σʲ ≫ y`. -/
theorem fixedPoint_comp_geometricGaloisFrobenius_pow (j : ℕ)
    {Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base}
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    y.1 ≫ ((X₀ ↘ Spec (.of k)).geometricGaloisFrobenius ^ j).asIso.hom =
      (specGeometricFrobenius k ^ j).asIso.hom ≫ y.1 := by
  apply (X₀ ↘ Spec (.of k)).geometricFiber_hom_ext
  · rw [Category.assoc, Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj,
      Category.assoc]
    exact (Iso.inv_comp_eq _).1 (specGeometricFrobenius_pow_comp_fixedPoint_comp_proj j hFj y)
  · rw [Category.assoc,
      Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberToAlgebraicClosure,
      ← Category.assoc, fixedPoint_comp_toAlgebraicClosure y, Category.id_comp, Category.assoc,
      fixedPoint_comp_toAlgebraicClosure y, Category.comp_id]

/-- The point of `X₀` under a geometric point fixed by a lift of the `j`-th Frobenius power,
`j > 0`, has finite residue field and degree dividing `j`. -/
theorem fixedPoint_mem_finitePoints_and_degreeOver_dvd {j : ℕ} (hj : 0 < j)
    {Fj : (geometricFibre k X₀).base ⟶ (geometricFibre k X₀).base}
    (hFj : Fj.left ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj =
      (X₀ ↘ Spec (.of k)).geometricFiberProj ≫
        End.asHom (End.of (X₀ ↘ Spec (.of k)).modelFrobenius ^ j))
    (y : fixedPoints (geometricFibre k X₀).base.hom (𝟙 _) (𝟙 _) Fj.left) :
    (y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj).base
        (IsLocalRing.closedPoint (AlgebraicClosure k)) ∈ X₀.finitePoints ∧
      (X₀ ↘ Spec (.of k)).degreeOver ((y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj).base
        (IsLocalRing.closedPoint (AlgebraicClosure k))) ∣ j := by
  let _ : Fintype k := Fintype.ofFinite k
  have hg : y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj ∈
      (X₀ ↘ Spec (.of k)).fixedFieldPoints
        ((FiniteField.frobeniusAlgHom k (AlgebraicClosure k) ^ j :
          AlgebraicClosure k →ₐ[k] AlgebraicClosure k) :
            AlgebraicClosure k →+* AlgebraicClosure k) := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, Scheme.Hom.geometricFiber_condition, ← Category.assoc,
        fixedPoint_comp_toAlgebraicClosure y, Category.id_comp]
      rfl
    · have hinv := Scheme.Hom.specGeometricFrobenius_pow_inv k j
      rw [AlgHom.toRingHom_eq_coe] at hinv
      rw [← hinv]
      exact specGeometricFrobenius_pow_comp_fixedPoint_comp_proj j hFj y
  have h := (X₀ ↘ Spec (.of k)).mem_finitePoints_of_mem_fixedFieldPoints hj.ne' _
    (frobeniusAlgHom_pow_apply j) hg
  have hpt : (default : Spec (.of (AlgebraicClosure k))) =
      IsLocalRing.closedPoint (AlgebraicClosure k) := Subsingleton.elim _ _
  rw [hpt] at h
  exact h

end Points

/-- Composing a conjugation of `T` into the Frobenius of `M` with an isomorphism of Frobenius
modules `M ≃ N` gives a conjugation of `T` into the Frobenius of `N`. -/
theorem comp_trans_eq_frobeniusEnd_comp {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {M N : FrobeniusModule K} (e : V ≃ₗ[K] M.carrier) (T : V →ₗ[K] V)
    (he : e.toLinearMap ∘ₗ T = M.frobeniusEnd ∘ₗ e.toLinearMap) (φ : M.Equiv N) :
    (e.trans φ.toLinearEquiv).toLinearMap ∘ₗ T =
      N.frobeniusEnd ∘ₗ (e.trans φ.toLinearEquiv).toLinearMap := by
  refine LinearMap.ext fun v => ?_
  have hv := LinearMap.congr_fun he v
  change φ.toLinearEquiv (e (T v)) = N.frobenius (φ.toLinearEquiv (e v))
  change e (T v) = M.frobenius (e v) at hv
  rw [hv]
  exact φ.map_frobenius _

/-- **(S) from (S′).** Weil sheaf data satisfying the geometric-point stalk compatibility (S′)
satisfy the closed-point one (S): at a geometric point `y` fixed by a lift of the `j`-th
Frobenius power over the closed point `x` of degree `d`, the stalk operator is conjugate to the
`(j / d)`-th power of the Frobenius of `F.stalk x`. -/
theorem closedPointStalkFrobenius : ClosedPointStalkFrobeniusStatement.{u, wX, wY, wR} := by
  intro k _ _ X₀ _ _ _ _ ℓ _ _ _ _ 𝒪 K _ _ _ _ P D L W hS' j hj Fj hFj y x hx
  have hy := fixedPoint_comp_geometricGaloisFrobenius_pow j hFj y
  obtain ⟨e', he'⟩ := hS' j hj Fj hFj y hy
  obtain ⟨hfin, hd⟩ := fixedPoint_mem_finitePoints_and_degreeOver_dvd hj hFj y
  rw [hx] at hd
  obtain ⟨c, hc⟩ := hd
  rw [mul_comm] at hc
  subst hc
  have hdpos : 0 < (X₀ ↘ Spec (.of k)).degreeOver x.1 :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hj; exact lt_irrefl 0 hj
  have h_d :=
    (X₀ ↘ Spec (.of k)).geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow x
  have hss' : (y.1 ≫ (X₀ ↘ Spec (.of k)).geometricFiberProj).base
        (IsLocalRing.closedPoint (AlgebraicClosure k)) =
      ((X₀ ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x ≫
        (X₀ ↘ Spec (.of k)).geometricFiberProj).base
        (IsLocalRing.closedPoint (AlgebraicClosure k)) := by
    rw [hx, Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base]
  have h'' := AlgebraicGeometry.WeilSheaf.comp_geometricGaloisFrobenius_pow_mul _ h_d c
  obtain ⟨φ⟩ := W.weilSheaf.nonempty_equiv_stalkAt y.1
    ((X₀ ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x) hss' hfin _ hy h''
  have hfe : (W.weilSheaf.stalk x).frobeniusEnd ^
        (c * (X₀ ↘ Spec (.of k)).degreeOver x.1 / (X₀ ↘ Spec (.of k)).degreeOver x.1) =
      (W.weilSheaf.stalkAt ((X₀ ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x)
        (c * (X₀ ↘ Spec (.of k)).degreeOver x.1)
        h'').frobeniusEnd := by
    rw [Nat.mul_div_cancel c hdpos]
    exact (W.weilSheaf.frobeniusEnd_stalkAt_mul _ hdpos h_d c).symm
  refine ⟨e'.trans φ.toLinearEquiv, ?_⟩
  rw [hfe]
  exact comp_trans_eq_frobeniusEnd_comp e' _ he' φ

/-- **The reduction.** The lattice step, the Weil sheaf data, (S′) and (C) imply
`LambdaAdicWeilSheafStatement`; (S) follows from (S′) by `closedPointStalkFrobenius`. -/
def LambdaAdicWeilSheafReduction : Prop :=
  FibreLatticeStatement.{u} → WeilSheafDataOfLatticeStatement.{u, wX, wY, wR} →
    StalkFrobeniusStatement.{u, wX, wY, wR} → CohomologyFrobeniusStatement.{u, wX, wY, wR} →
      LambdaAdicWeilSheafStatement.{u, wX, wY, wR}

/-- Proof of the reduction: the lattice step gives a lisse sheaf `F₀` and an isomorphism of the
realization with `F₀` in degree zero; the second statement turns them into Weil sheaf data `W`;
(S′) and (C) hold for `W` by the third and fourth statements, and (S) by
`closedPointStalkFrobenius`. -/
theorem lambdaAdicWeilSheafReduction : LambdaAdicWeilSheafReduction.{u, wX, wY, wR} := by
  intro hLat hWeil hS' hC k _ _ X₀ _ _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ hℓ _ _ _ P D L
  obtain ⟨F₀, hF₀, hc, ⟨e⟩⟩ := hLat k X₀ 𝒪 K ℓ hℓ P D.realization L
  obtain ⟨W⟩ := hWeil k X₀ ℓ 𝒪 K P D L F₀ hF₀ hc e
  exact ⟨W, hS' k X₀ ℓ 𝒪 K P D L W,
    closedPointStalkFrobenius.{u, wX, wY, wR} k X₀ ℓ 𝒪 K P D L W (hS' k X₀ ℓ 𝒪 K P D L W),
    fun {_} {_} {_} => hC k X₀ ℓ 𝒪 K P D L W⟩

end Langlands.Geometry.LambdaAdicWeilSheaf
