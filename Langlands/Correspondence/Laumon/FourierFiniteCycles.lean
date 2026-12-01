import Langlands.Correspondence.Laumon.KernelAcyclicity
import Langlands.Correspondence.Laumon.IsolatedNearbyCycles
import Langlands.Correspondence.Laumon.NearbyCycleContinuity
import Langlands.Correspondence.Laumon.FourierRanks

/-!
# Vanishing cycles of the Fourier transform at a finite target point

The finite chart `(D × A') ×_{A'} S_a → S_a` of Laumon (2.3.2.1) maps to the identity chart of
the henselian target trait `S_a`. The source point at infinity gives a rational point of its
special fibre. The vanishing cycles of the transform on the identity chart are compared with
the stalk at `(∞, s̄)` of the vanishing cycles of the shifted extended kernel. This comparison
uses the trait restriction of the transform, the proper exchange of vanishing cycles and the
restriction of the special-fibre direct image to a point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Geometry

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

/-- The section `∞ × A'` of the proper projection `D × A' → A'`: the point at infinity of the
relative projective line `ℙ¹_{A'}`. -/
def finiteFourierInfinity : (fourierLine k).left ⟶ (fourierProjectionCompactification k).Z :=
  ProjectiveLine.infinity (affineLine k)

theorem finiteFourierInfinity_comp :
    finiteFourierInfinity k ≫ finiteFourierProjection k = 𝟙 (fourierLine k).left :=
  ProjectiveLine.infinity_over (S := affineLine k)

/-- The section `∞` of the arithmetic finite chart `(D × A') ×_{A'} S_a → S_a`, given by the
point at infinity of the source projective line `D`. -/
def finiteFourierInfinitySection :
    Spec (.of (endRing κ)) ⟶
      pullback (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) :=
  pullback.lift (finiteFourierTargetTrait k κ a ≫ finiteFourierInfinity k) (𝟙 _)
    (by rw [Category.assoc, finiteFourierInfinity_comp, Category.comp_id, Category.id_comp])

/-- The rational point `(∞, a)` of the arithmetic finite chart over the closed point of `S_a`. -/
def finiteFourierInfinityPoint :
    Spec (.of κ) ⟶ pullback (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) :=
  Spec.map (CommRingCat.ofHom (endResidue κ)) ≫ finiteFourierInfinitySection k a

theorem finiteFourierInfinityPoint_comp :
    finiteFourierInfinityPoint k a ≫
        fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) =
      Spec.map (CommRingCat.ofHom (endResidue κ)) := by
  simp [finiteFourierInfinityPoint, finiteFourierInfinitySection, fourierTraitProjection]

/-- The geometric point `(∞, s̄)` of the special fibre `D × s̄` of the strict finite chart. -/
abbrev finiteFourierInfinityStrictPoint :
    Spec (.of (strictResidueRing κ)) ⟶
      fourierChartSpecial (finiteFourierProjection k) (finiteFourierTargetTrait k κ a) :=
  rationalStrictChartPoint (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a)

variable (κ) in
/-- The geometric special point `s̄` of the identity chart of the henselian trait. -/
abbrev finiteFourierTargetPoint :
    Spec (.of (strictResidueRing κ)) ⟶
      strictChartSpecial (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))) :=
  rationalStrictChartPoint (f := 𝟙 (Spec (.of (endRing κ))))
    (Spec.map (CommRingCat.ofHom (endResidue κ))) (Category.comp_id _)

/-- The map of strict charts induced by the projection `(D × A') ×_{A'} S_a → S_a`, from the
finite chart to the identity chart of the trait. -/
abbrev finiteFourierChartMap :=
  strictChartMap (endStrictRingHom κ) (f₂ := 𝟙 (Spec (.of (endRing κ))))
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (Category.comp_id _)

/-- The map of special fibres `D × s̄ → s̄` induced by the projection. -/
abbrev finiteFourierChartSpecialMap :=
  strictChartSpecialMap (endStrictRingHom κ) (f₂ := 𝟙 (Spec (.of (endRing κ))))
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (Category.comp_id _)

/-- The morphism of nearby-cycles models induced by the projection. -/
abbrev finiteFourierChartModelMap :=
  traitNearbyModelMap (endStrictRingHom κ) (f₂ := 𝟙 (Spec (.of (endRing κ))))
    (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (Category.comp_id _)

/-- The geometric point `(∞, s̄)` lies over the geometric special point of the trait. -/
theorem finiteFourierInfinityStrictPoint_comp :
    finiteFourierInfinityStrictPoint k a ≫ finiteFourierChartSpecialMap k a =
      finiteFourierTargetPoint κ := by
  apply pullback.hom_ext
  · simp only [finiteFourierInfinityStrictPoint, finiteFourierChartSpecialMap,
      finiteFourierTargetPoint, rationalStrictChartPoint, strictChartSpecialMap, strictChartMap,
      pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        finiteFourierInfinityPoint, finiteFourierInfinitySection, fourierTraitProjection,
        pullback.lift_snd, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [finiteFourierInfinityStrictPoint, finiteFourierChartSpecialMap,
      finiteFourierTargetPoint, rationalStrictChartPoint, strictChartSpecialMap, pullback.map,
      Category.assoc, pullback.lift_snd, Category.comp_id]

/-- On the identity chart of the trait, the restriction to `A'` factors through the strict
target. -/
theorem finiteFourierTargetChart_comp :
    strictChartStructure (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))) ≫
        fourierStrictTargetMap (finiteFourierTargetTrait k κ a) =
      strictChartProjection (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))) ≫
        finiteFourierTargetTrait k κ a := by
  rw [fourierStrictTargetMap, ← Category.assoc, ← pullback.condition, Category.comp_id]

end Geometry

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The pullback `K'|_{S_a}` of the arithmetic Fourier transform `K'` to the henselian trait. -/
abbrev finiteFourierTargetComplex (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  L((finiteFourierTargetTrait k κ a)^*⟦Λ⟧).obj ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj

/-- Laumon's `RΦ_{η̄}(K')`: the vanishing cycles of the transform on the identity chart of the
henselian trait at a finite target point. -/
abbrev finiteFourierTargetVanishingCycles (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  vanishingCycles Λ (ι := endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
    (finiteFourierTargetComplex ℓ ψ a K)

/-- The map of trait restrictions of the transform induced by a morphism of inputs. -/
abbrev finiteFourierTargetComplexMap (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧}
    (g : K ⟶ K') : finiteFourierTargetComplex ℓ ψ a K ⟶ finiteFourierTargetComplex ℓ ψ a K' :=
  L((finiteFourierTargetTrait k κ a)^*⟦Λ⟧).map
    ((boundedConstructible _).ι.map ((boundedConstructibleArithmeticFourier k ℓ ψ).map g))

/-- The map `B_K[1] ⟶ B_{K'}[1]` of shifted extended kernels induced by a morphism of inputs. -/
abbrev finiteFourierShiftedKernelMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    finiteFourierShiftedKernel ℓ ψ K ⟶ finiteFourierShiftedKernel ℓ ψ K' :=
  (shiftFunctor _ (1 : ℤ)).map ((boundedConstructible _).ι.map ((fourierKernelZeroExtension k ℓ ψ).map g))

/-- The map of chart kernels induced by a morphism of inputs. -/
abbrev finiteFourierChartKernelMap (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧}
    (g : K ⟶ K') : finiteFourierChartKernel ℓ ψ a K ⟶ finiteFourierChartKernel ℓ ψ a K' :=
  L((pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))^*⟦Λ⟧).map
    (finiteFourierShiftedKernelMap ℓ ψ g)

/-- The comparison on the identity chart of the trait, from the pullback of the transform to
the direct image of the pulled-back kernel along the strict finite chart. It is the trait
restriction map `finiteFourierTraitRestrictionMap`, transported along the isomorphism
`strictChart (𝟙) ≅ S^nr` with the counit of that structure map. -/
def finiteFourierTargetComparison (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    strictChartPullback Λ (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
        (finiteFourierTargetComplex ℓ ψ a K) ⟶
      R((finiteFourierChartMap k a)_*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom κ)
          (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
          (finiteFourierChartKernel ℓ ψ a K)) :=
  let p := finiteFourierProjection k
  let b := finiteFourierTargetTrait k κ a
  let e := strictChartStructure (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
  let c := finiteFourierChartMap k a
  let Y := L((fourierStrictSourceMap p b)^*⟦Λ⟧).obj (finiteFourierShiftedKernel ℓ ψ K)
  have hc : fourierStrictProjection p b = c ≫ e :=
    (strictChartMap_structure (endStrictRingHom κ) (f₂ := 𝟙 (Spec (.of (endRing κ))))
      (fourierTraitProjection p b) (Category.comp_id _)).symm
  (leftDerivedUpperStarComp Λ (strictChartProjection (endStrictRingHom κ)
      (𝟙 (Spec (.of (endRing κ))))) b).inv.app _ ≫
    (leftDerivedUpperStarCompOfEq Λ (finiteFourierTargetChart_comp k a)).hom.app _ ≫
    L((e)^*⟦Λ⟧).map (finiteFourierTraitRestrictionMap ℓ ψ κ a K) ≫
    L((e)^*⟦Λ⟧).map (eqToHom (congrArg (fun h => (R((h)_*⟦Λ⟧)).obj Y) hc)) ≫
    L((e)^*⟦Λ⟧).map ((rightDerivedLowerStarComp Λ c e).inv.app Y) ≫
    (derivedUpperStarLowerStarAdjunction Λ e).counit.app _ ≫
    R((c)_*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ
      (strictChartProjection (endStrictRingHom κ) (fourierTraitProjection p b))
      (pullback.fst p b)).hom.app (finiteFourierShiftedKernel ℓ ψ K))

/-- The type of the third component `Φ(Rc_* B) ⟶ Rc_{s*} Φ(B)` of an exchange of
vanishing-cycles triangles along the map `c` of strict charts from the finite chart to the
identity chart of the trait, at the strict chart pullback `B` of the chart kernel. -/
abbrev FiniteFourierExchangeThird (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  chartVanishingCycles Λ (𝟙 (Spec (.of (endRing κ))))
      (R((finiteFourierChartMap k a)_*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom κ)
          (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
          (finiteFourierChartKernel ℓ ψ a K))) ⟶
    R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj (finiteFourierChartVanishingCycles ℓ ψ a K)

/-- The restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` at the geometric special point. It is
`Φ` of `finiteFourierTargetComparison`, followed by a map `t` (in the statement, the third
component of an exchange of vanishing-cycles triangles along the strict finite chart), and the
restriction of the stalk at
`s̄` of the special-fibre direct image to the stalk at `(∞, s̄)`. -/
def finiteFourierStalkRestriction
    {κ : Type u} [Field κ] [Algebra k κ]
    (T : VanishingCyclesMaps (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))))
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (t : FiniteFourierExchangeThird ℓ ψ a K) :
    L((finiteFourierTargetPoint κ)^*⟦Λ⟧).obj (finiteFourierTargetVanishingCycles ℓ ψ a K) ⟶
      L((finiteFourierInfinityStrictPoint k a)^*⟦Λ⟧).obj
        (finiteFourierChartVanishingCycles ℓ ψ a K) :=
  L((finiteFourierTargetPoint κ)^*⟦Λ⟧).map
      (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫ t) ≫
    (leftDerivedUpperStarCompOfEq Λ (finiteFourierInfinityStrictPoint_comp k a)).hom.app _ ≫
    L((finiteFourierInfinityStrictPoint k a)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ (finiteFourierChartSpecialMap k a)).counit.app
        (finiteFourierChartVanishingCycles ℓ ψ a K))

end Comparison

/-- The map of stalk coefficient complexes induced by a map of complexes on a point. -/
abbrev pointComplexMap (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {F : Type u} [CommRing F]
    {C₁ C₂ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (h : C₁ ⟶ C₂) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).map h)

section Conditions

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The map `t : Φ(Rc_* B) ⟶ Rc_{s*} Φ(B)` is the third component of an exchange of
vanishing-cycles triangles along the map `c` from the strict finite chart to the identity chart of
the trait, at the strict chart pullback `B` of the chart kernel of `K`, whose first component is
the base change of the restriction to the special fibre and whose second component is the
exchange of nearby cycles of the morphism of models (SGA 7 XIII (2.1.7.1)). -/
def IsFiniteFourierExchangeThird (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (t : FiniteFourierExchangeThird ℓ ψ a K) : Prop :=
  ∃ θ, IsVanishingCyclesProperExchange Λ (finiteFourierChartModelMap k a)
    (finiteFourierChartModelMap k a).commSq_i
    (strictChartPullback Λ (endStrictRingHom κ)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
      (finiteFourierChartKernel ℓ ψ a K)) θ ∧ θ.hom₃ = t

/-- The conditions at one input `K` of the comparison of vanishing cycles at a finite target point,
for chosen vanishing-cycles maps `S` on the finite chart and `T` on the identity chart of the
trait and a family `t` of third components: the vanishing cycles `RΦ(B_K[1])` vanish on the open
`A × s̄` of the special fibre; `t K` is the third component of an exchange of vanishing-cycles
triangles (`IsFiniteFourierExchangeThird`); the restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}`
built from `t K` is an isomorphism; it intertwines the actions of the arithmetic Galois group of
the trait on the two stalks; and it is natural in `K`. -/
def IsFiniteFourierStalkComparison (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ)
    (S : VanishingCyclesMaps (endStrictRingHom κ)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)))
    (T : VanishingCyclesMaps (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ)))))
    (t : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, FiniteFourierExchangeThird ℓ ψ a K)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) : Prop :=
  IsZero (L(((finiteFourierAffineSpecialOpen k a).ι)^*⟦Λ⟧).obj
      (finiteFourierChartVanishingCycles ℓ ψ a K)) ∧
    IsFiniteFourierExchangeThird ℓ ψ a K (t K) ∧
    IsIso (finiteFourierStalkRestriction ℓ T ψ a K (t K)) ∧
    (∀ σ : Gal(endGenericClosure κ/endField κ),
      pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K (t K)) ≫
          rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
            (S.act Λ (finiteFourierChartKernel ℓ ψ a K))
            (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ =
        rationalPointStalkAction Λ (finiteFourierTargetVanishingCycles ℓ ψ a K)
            (T.act Λ (finiteFourierTargetComplex ℓ ψ a K))
            (Spec.map (CommRingCat.ofHom (endResidue κ))) (Category.comp_id _) σ ≫
          pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K (t K))) ∧
    ∀ (K' : Dᵇc((fourierLine k).left)⟦Λ⟧) (g : K ⟶ K'),
      finiteFourierStalkRestriction ℓ T ψ a K (t K) ≫
          L((finiteFourierInfinityStrictPoint k a)^*⟦Λ⟧).map
            (S.map Λ (L((strictChartProjection (endStrictRingHom κ)
              (fourierTraitProjection (finiteFourierProjection k)
                (finiteFourierTargetTrait k κ a)))^*⟦Λ⟧).map
              (finiteFourierChartKernelMap ℓ ψ a g))) =
        L((finiteFourierTargetPoint κ)^*⟦Λ⟧).map
            (T.map Λ (L((strictChartProjection (endStrictRingHom κ)
              (𝟙 (Spec (.of (endRing κ)))))^*⟦Λ⟧).map
              (finiteFourierTargetComplexMap ℓ ψ a g))) ≫
          finiteFourierStalkRestriction ℓ T ψ a K' (t K')

end Conditions

/-- **Vanishing cycles of the transform at a finite target point** (Laumon, Proposition
(2.3.2.1) and the exact sequence of (2.3.2), pp. 159–160). Let `K` be a bounded constructible
complex on `A`, `K'` its transform, `a` a point of `A'` with values in a finite extension `κ`,
and `B = B_K[1]` the shifted extended kernel on the strict finite chart. For perverse `K`, the
stalk of `RΦ(B)` at `(∞, s̄)` and `RΦ_{η̄}(K')` have cohomology only in degree `−1`. There are
compatible systems of maps on the chosen vanishing cycles of the two charts and a family of maps
`t_K : Φ(Rc_* B) ⟶ Rc_{s*} Φ(B)` such that, for every `K`: `RΦ(B)` is zero on `A × s̄`; `t_K` is
the third component of an exchange of vanishing-cycles triangles along the strict finite chart
whose first two components are the base change and the proper exchange of nearby cycles; the
restriction `RΦ_{η̄}(K') ⟶ RΦ(B)_{(∞, s̄)}` built from `t_K` is an isomorphism, compatible with
the actions of the arithmetic Galois group of the trait and natural in `K`. -/
def FourierFiniteVanishingCyclesStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (a : κ),
    (∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
        WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
      (∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
        (finiteFourierChartVanishingCycles ℓ ψ a K) (finiteFourierInfinityStrictPoint k a) n)) ∧
      ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (𝟙 (Spec (.of (endRing κ)))) (finiteFourierTargetVanishingCycles ℓ ψ a K)
        (finiteFourierTargetPoint κ) n)) ∧
    ∃ (S : VanishingCyclesMaps (endStrictRingHom κ)
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)))
      (T : VanishingCyclesMaps (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))),
      S.IsSystem ∧ T.IsSystem ∧
      ∃ t : ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
          FiniteFourierExchangeThird ℓ ψ a K,
        ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
          IsFiniteFourierStalkComparison ℓ ψ a S T t K

/-- **The rank of the vanishing cycles at a finite target point** (Laumon, (2.3.2) and Corollaire
(2.3.2.3), p. 160). Let `ψ ≠ 1`, `K` a complex on `A` whose Weil realization is perverse,
`K' = FTψ(K)`, and `a` a point of `A'` with values in a finite extension `κ` of `k`, lying over
the closed point `z`. The spaces `R⁻¹Φ_{η̄}(K')` and `R⁻¹Φ(B_K[1])_{(∞, s̄)}` are
finite-dimensional, and their dimensions agree. They equal the signed stalk rank of `K'` at `z` minus its signed generic rank. With the signed slope
invariants of the local monodromy `V` of `K` at `∞`, this is `r(V_1) - s(V_1 ⊗ Lψ∘Tr(a x))` for
`a ≠ 0` and `r(V_{[0,1[}) - s(V_{[0,1[})` for `a = 0`. -/
def FourierFiniteCycleRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
    (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
    ∀ (κ : Type u) [Field κ] [Fintype κ] [Algebra k κ] [Fact (ringChar κ ≠ ℓ)] (a : κ)
      (z : (fourierLine k).left.finitePoints), z.1 = fourierBaseChangePoint k κ a →
      let Λ := Profinite.padicAlgClRingObj ℓ
      let K' := (boundedConstructibleArithmeticFourier k ℓ ψ).obj K
      let r := Module.finrank (MonObj.Γ Λ)
        (pointStalkCohomology Λ (𝟙 (Spec (.of (endRing κ))))
          (finiteFourierTargetVanishingCycles ℓ ψ a K) (finiteFourierTargetPoint κ) (-1))
      Module.Finite (MonObj.Γ Λ)
          (pointStalkCohomology Λ (𝟙 (Spec (.of (endRing κ))))
            (finiteFourierTargetVanishingCycles ℓ ψ a K) (finiteFourierTargetPoint κ) (-1)) ∧
        Module.Finite (MonObj.Γ Λ)
          (pointStalkCohomology Λ
            (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
            (finiteFourierChartVanishingCycles ℓ ψ a K) (finiteFourierInfinityStrictPoint k a)
            (-1)) ∧
        Module.finrank (MonObj.Γ Λ)
          (pointStalkCohomology Λ
            (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
            (finiteFourierChartVanishingCycles ℓ ψ a K) (finiteFourierInfinityStrictPoint k a)
            (-1)) = r ∧
        (r : ℤ) = stalkRank k ℓ (fourierLine k) K' z - genericRank ℓ (fourierLine k).left K' ∧
        (a ≠ 0 → (r : ℝ) = -infinitySlopeRank k ℓ K {1} +
          slopeOneTwistedSwan κ ℓ (fourierBaseChange k ℓ κ K) (traceCharacter k ψ κ) a) ∧
        (a = 0 → (r : ℝ) = -infinitySlopeRank k ℓ K (Set.Ico 0 1) +
          infinitySlopeSwan k ℓ K (Set.Ico 0 1))

end Langlands.Henniart.Laumon
