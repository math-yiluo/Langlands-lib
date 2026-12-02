import Langlands.Correspondence.Laumon.LocalFourier

/-!
# The arithmetic specialization triangle on an end trait

The structural map of a henselian trait with rational closed point gives a restriction from
its derived direct image to its closed stalk. The adjoint of the inverse is the first arrow
of the specialization triangle. The third term is the generic extension by zero of the
arithmetic identity vanishing cycles. See SGA 7 XIII (1.4.2)–(1.4.2.2), (2.1.1)–(2.1.2)
and Fu (2014), Lemma 4.1, pp. 112–113.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k

section Constructions

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The pullback `Lb^* Li^* K` of the arithmetic closed fibre to the end trait. -/
abbrev traitClosedPullback (K : DΛ[Λ, T₀]) : DΛ[Λ, T₀] :=
  L((b₀)^*⟦Λ⟧).obj (L((i₀)^*⟦Λ⟧).obj K)

/-- The identification `L(i ≫ b)^* ≅ Li^* Lb^*` with `L(i ≫ b)^* ≅ 𝟭`. -/
def traitClosedPullbackIso (C : DΛ[Λ, Spec (.of k)]) :
    L((i₀)^*⟦Λ⟧).obj (L((b₀)^*⟦Λ⟧).obj C) ≅ C :=
  (leftDerivedUpperStarCompOfEq Λ (endClosedPoint_base k)).symm.app C ≪≫
    (leftDerivedUpperStarId Λ (Spec (.of k))).app C

/-- The restriction `Rb_* K ⟶ Li^* K`, induced by the counit of `Lb^* ⊣ Rb_*` and the
identity `i ≫ b = 𝟙`. -/
def traitSectionsRestriction (K : DΛ[Λ, T₀]) :
    R((b₀)_*⟦Λ⟧).obj K ⟶ L((i₀)^*⟦Λ⟧).obj K :=
  (traitClosedPullbackIso Λ (R((b₀)_*⟦Λ⟧).obj K)).inv ≫
    L((i₀)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ b₀).counit.app K)

/-- The specialization arrow on the arithmetic trait, adjoint to the inverse restriction. -/
def traitSpecializationMap (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K)) :
    traitClosedPullback Λ K ⟶ K :=
  ((derivedUpperStarLowerStarAdjunction Λ b₀).homEquiv _ _).symm
    (inv (traitSectionsRestriction Λ K))

/-- The distinguished triangle on the specialization arrow of the arithmetic trait. -/
def traitSpecializationCone (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K)) :
    Triangle DΛ[Λ, T₀] :=
  chosenCoconeTriangle (traitSpecializationMap Λ K h)

/-- The generic restriction of the specialization cone, on the arithmetic generic point. -/
abbrev traitSpecializationGenericCone (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K)) :
    DΛ[Λ, η₀] :=
  L((j₀)^*⟦Λ⟧).obj (traitSpecializationCone Λ K h).obj₃

/-- The canonical extension-by-zero map to the specialization cone. -/
def traitSpecializationExtension (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K)) :
    D((j₀)_!open⟦Λ⟧).obj (traitSpecializationGenericCone Λ K h) ⟶
      (traitSpecializationCone Λ K h).obj₃ :=
  D((j₀)_!open⟦Λ⟧).map
    ((leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j₀).hom.app _) ≫
    (derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀).counit.app _

/-- The second arrow of the specialization triangle, using the generic extension by zero. -/
def traitSpecializationQuotient (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K))
    (h₀ : IsIso (traitSpecializationExtension Λ K h)) :
    K ⟶ D((j₀)_!open⟦Λ⟧).obj (traitSpecializationGenericCone Λ K h) :=
  (traitSpecializationCone Λ K h).mor₂ ≫ inv (traitSpecializationExtension Λ K h)

/-- The specialization triangle with its third vertex written as a generic extension by zero. -/
def traitSpecializationTriangle (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K))
    (h₀ : IsIso (traitSpecializationExtension Λ K h)) : Triangle DΛ[Λ, T₀] :=
  Triangle.mk (traitSpecializationMap Λ K h) (traitSpecializationQuotient Λ K h h₀)
    (traitSpecializationExtension Λ K h ≫ (traitSpecializationCone Λ K h).mor₃)

end Constructions

section GenericFibre

variable (k) in
/-- The map of the geometric generic fibre of the identity chart of the origin trait to the
arithmetic generic point `η`, through `Spec Ω → Spec (endField k)` for the separable generic
closure `Ω = endGenericClosure k`. -/
def traitGeometricGenericPoint : traitNearbyGeneric ι₀ f₀ ⟶ η₀ :=
  pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))

/-- Composition along two commutative squares, in an arbitrary category. -/
private theorem comp_eq_of_squares {C : Type*} [Category C] {P Q R T W U V : C} {tf : P ⟶ Q}
    {sf : Q ⟶ R} {cf : R ⟶ T} {cs : R ⟶ W} {ι' : W ⟶ T} {sg : Q ⟶ U} {stgp : U ⟶ W}
    {tsnd : P ⟶ V} {alg : V ⟶ U} (h₁ : cf = cs ≫ ι') (hc : sf ≫ cs = sg ≫ stgp)
    (hg : tf ≫ sg = tsnd ≫ alg) : (tf ≫ sf) ≫ cf = tsnd ≫ alg ≫ stgp ≫ ι' := by
  rw [h₁, Category.assoc, reassoc_of% hc, reassoc_of% hg]

/-- On the identity chart of a trait, the geometric generic fibre maps to the trait through the
generic point of the strict trait. -/
theorem traitNearbyModel_ε_projection_id {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) :
    (traitNearbyModel ι (𝟙 (Spec (.of A)))).ε ≫ strictChartProjection ι (𝟙 (Spec (.of A))) =
      pullback.snd (strictChartGenericPoint ι (𝟙 (Spec (.of A))))
          (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))) ≫
        strictTraitGenericPoint k ≫ Spec.map (CommRingCat.ofHom ι) := by
  have h₁ : pullback.fst (𝟙 (Spec (.of A))) (Spec.map (CommRingCat.ofHom ι)) =
      pullback.snd (𝟙 (Spec (.of A))) (Spec.map (CommRingCat.ofHom ι)) ≫
        Spec.map (CommRingCat.ofHom ι) :=
    (Category.comp_id _).symm.trans pullback.condition
  change (pullback.fst (strictChartGenericPoint ι (𝟙 (Spec (.of A))))
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
      pullback.fst (strictChartStructure ι (𝟙 (Spec (.of A)))) (strictTraitGenericPoint k)) ≫
      pullback.fst (𝟙 (Spec (.of A))) (Spec.map (CommRingCat.ofHom ι)) = _
  exact comp_eq_of_squares h₁ pullback.condition pullback.condition

/-- The geometric generic point lies over the generic immersion and the chart projection. -/
theorem traitGeometricGenericPoint_comp :
    traitGeometricGenericPoint k ≫ j₀ =
      (traitNearbyModel ι₀ f₀).ε ≫ strictChartProjection ι₀ f₀ := by
  have hring : Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (endGenericClosure k))) ≫
      strictTraitGenericPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) =
      Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k))) ≫ j₀ := by
    simp only [strictTraitGenericPoint, puncturedEndToTrait, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  have h : traitGeometricGenericPoint k ≫ j₀ =
      pullback.snd (strictChartGenericPoint ι₀ f₀)
          (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))) ≫
        strictTraitGenericPoint k ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom k)) :=
    (Category.assoc _ _ _).trans (congrArg (fun m => pullback.snd (strictChartGenericPoint ι₀ f₀)
      (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫ m)
      hring.symm)
  exact h.trans (traitNearbyModel_ε_projection_id (endStrictRingHom k)).symm

/-- The arithmetic automorphisms of the geometric generic fibre lie over `η`. -/
theorem traitNearbyGenericGalois_geometricGenericPoint (σ : Gal(endGenericClosure k/endField k)) :
    traitNearbyGenericGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ) ≫
        traitGeometricGenericPoint k = traitGeometricGenericPoint k := by
  rw [traitGeometricGenericPoint, ← Category.assoc, traitNearbyGenericGalois, pullback.lift_snd,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  exact RingHom.ext fun a => σ.commutes a

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The coefficient complex `RΓ(η̄, D)` of the geometric generic fibre of a complex `D` on `η`:
derived sections of its pullback to the geometric generic fibre of the identity chart. -/
abbrev traitGenericFibreComplex (D : DΛ[Λ, η₀]) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
    (R((toSpecZ (traitNearbyGeneric ι₀ f₀))_*⟦Λ⟧).obj
      (L((traitGeometricGenericPoint k)^*⟦Λ⟧).obj D))

/-- The action of `σ` on the geometric generic fibre: pullback along the automorphism
`traitNearbyGenericGalois` of the geometric generic fibre, which lies over `η`. It is formed as
`pointStalkAction` is. -/
def traitGenericFibreAction (D : DΛ[Λ, η₀]) (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreComplex Λ D ⟶ traitGenericFibreComplex Λ D :=
  let g := traitNearbyGenericGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)
  let Y := L((traitGeometricGenericPoint k)^*⟦Λ⟧).obj D
  let adj := derivedUpperStarLowerStarAdjunction Λ (toSpecZ (traitNearbyGeneric ι₀ f₀))
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    (adj.homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g)).hom.app
          (R((toSpecZ (traitNearbyGeneric ι₀ f₀))_*⟦Λ⟧).obj Y) ≫
        L((g)^*⟦Λ⟧).map (adj.counit.app Y) ≫
        (leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)).inv.app
          D))

/-- The map `Lγ^* D ⟶ Lε^* (Dj_! D)^nr` of complexes on the geometric generic fibre: the unit
`D ⟶ Lj^* Dj_! D` pulled back along `γ`, followed by `γ ≫ j = ε ≫ p`. -/
def traitGenericFibreUnit (D : DΛ[Λ, η₀]) :
    L((traitGeometricGenericPoint k)^*⟦Λ⟧).obj D ⟶
      L(((traitNearbyModel ι₀ f₀).ε)^*⟦Λ⟧).obj
        (strictChartPullback Λ ι₀ f₀ (D((j₀)_!open⟦Λ⟧).obj D)) :=
  L((traitGeometricGenericPoint k)^*⟦Λ⟧).map
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction Λ j₀).unit.app D ≫
        (leftDerivedUpperStarIsoMapDerivedCategory_of_isOpenImmersion Λ j₀).inv.app _) ≫
    (leftDerivedUpperStarCompOfEq Λ (traitGeometricGenericPoint_comp (k := k))).inv.app _ ≫
    (leftDerivedUpperStarComp Λ (traitNearbyModel ι₀ f₀).ε (strictChartProjection ι₀ f₀)).hom.app _

/-- The rational closed point of the identity chart, in its strict special fibre. -/
abbrev traitStrictClosedPoint :=
  rationalStrictChartPoint (f := f₀) i₀ (Category.comp_id _)

/-- The restriction from derived sections on the geometric generic fibre to the stalk of the
nearby cycles at the closed point: sections of `Rj_* P` over the strict trait, restricted to
its closed point. -/
def traitNearbySectionsRestriction (B : DΛ[Λ, T₀]) :
    R((toSpecZ (traitNearbyGeneric ι₀ f₀))_*⟦Λ⟧).obj
        (L(((traitNearbyModel ι₀ f₀).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ B)) ⟶
      arithmeticNearbyStalkSections Λ B (traitStrictClosedPoint (k := k)) :=
  let M := traitNearbyModel ι₀ f₀
  let x := traitStrictClosedPoint (k := k)
  let P := L((M.ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ B)
  let F := R((M.j)_*⟦Λ⟧).obj P
  eqToHom (congrArg (fun h => (R((h)_*⟦Λ⟧)).obj P) (comp_toSpecZ M.j).symm) ≫
    (rightDerivedLowerStarComp Λ M.j (toSpecZ M.total)).inv.app P ≫
    R((toSpecZ M.total)_*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ (x ≫ M.i)).unit.app F) ≫
    (rightDerivedLowerStarComp Λ (x ≫ M.i) (toSpecZ M.total)).hom.app _ ≫
    eqToHom (congrArg (fun h => (R((h)_*⟦Λ⟧)).obj (L((x ≫ M.i)^*⟦Λ⟧).obj F))
      (comp_toSpecZ (x ≫ M.i))) ≫
    R((toSpecZ _)_*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ x M.i).hom.app F)

/-- The comparison from the geometric generic fibre of `D` to the stalk of the identity-chart
nearby cycles of `Dj_! D` at the rational closed point. -/
def traitGenericFibreComparison (D : DΛ[Λ, η₀]) :
    traitGenericFibreComplex Λ D ⟶
      arithmeticNearbyStalkComplex Λ (D((j₀)_!open⟦Λ⟧).obj D) (traitStrictClosedPoint (k := k)) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    (R((toSpecZ (traitNearbyGeneric ι₀ f₀))_*⟦Λ⟧).map (traitGenericFibreUnit Λ D) ≫
      traitNearbySectionsRestriction Λ (D((j₀)_!open⟦Λ⟧).obj D))

/-- The geometric generic fibre comparison is invertible and intertwines the action of the
arithmetic Galois group on the geometric generic fibre with its action on the nearby stalk. -/
def IsTraitGenericFibreComparison (D : DΛ[Λ, η₀]) : Prop :=
  IsIso (traitGenericFibreComparison Λ D) ∧
    ∀ σ : Gal(endGenericClosure k/endField k),
      traitGenericFibreAction Λ D σ ≫ traitGenericFibreComparison Λ D =
        traitGenericFibreComparison Λ D ≫
          rationalNearbyStalkAction (f := f₀) Λ (D((j₀)_!open⟦Λ⟧).obj D) i₀
            (Category.comp_id _) σ

end GenericFibre

section Statement

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The closed-fibre and vanishing-cycles identifications for the arithmetic specialization
triangle. The quotient map induces the isomorphism on vanishing cycles, and the vanishing
triangle for the zero extension identifies its vanishing cycles with its nearby cycles. -/
def IsTraitSpecializationTriangle (S : VanishingCyclesMaps ι₀ f₀)
    (K : DΛ[Λ, T₀]) (h : IsIso (traitSectionsRestriction Λ K))
    (h₀ : IsIso (traitSpecializationExtension Λ K h)) : Prop :=
  traitSpecializationTriangle Λ K h h₀ ∈ distTriang _ ∧
  L((i₀)^*⟦Λ⟧).map (traitSpecializationMap Λ K h) =
    (traitClosedPullbackIso Λ (L((i₀)^*⟦Λ⟧).obj K)).hom ∧
  boundedConstructible (condensedRingObj Λ η₀) (traitSpecializationGenericCone Λ K h) ∧
  IsIso (nearbySpecialization Λ (ι := ι₀) f₀ (traitClosedPullback Λ K)) ∧
  IsIso (S.map Λ (L((strictChartProjection ι₀ f₀)^*⟦Λ⟧).map
    (traitSpecializationQuotient Λ K h h₀))) ∧
  IsIso (chartVanishingTriangle Λ (ι := ι₀) f₀
    (strictChartPullback Λ ι₀ f₀ (D((j₀)_!open⟦Λ⟧).obj
      (traitSpecializationGenericCone Λ K h)))).mor₂

/-- A map of input complexes induces a map of specialization triangles over the pullback of its
closed restriction and the map itself. -/
def IsTraitSpecializationNatural (K K' : DΛ[Λ, T₀]) (g : K ⟶ K')
    (h : IsIso (traitSectionsRestriction Λ K)) (h' : IsIso (traitSectionsRestriction Λ K'))
    (h₀ : IsIso (traitSpecializationExtension Λ K h))
    (h₀' : IsIso (traitSpecializationExtension Λ K' h')) : Prop :=
  ∃ θ : traitSpecializationTriangle Λ K h h₀ ⟶ traitSpecializationTriangle Λ K' h' h₀',
    θ.hom₁ = L((b₀)^*⟦Λ⟧).map (L((i₀)^*⟦Λ⟧).map g) ∧ θ.hom₂ = g

/-- SGA 7 XIII (1.4.2.2) and Fu's Lemma 4.1. For a bounded constructible complex on an
arithmetic henselian end trait, the specialization triangle is `Lb^* Li^* K ⟶ K ⟶ Dj_! C ⟶`,
where `C` is the arithmetic generic cone of specialization. Its quotient map compares the
vanishing cycles of `K` with the nearby cycles of `Dj_! C` on the identity chart. -/
def TraitSpecializationTriangleStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    let Λ := Profinite.padicAlgClRingObj ℓ
    ∃ S : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (endTrait k .zero)),
      S.IsSystem ∧
      (∀ D : DΛ[Λ, puncturedEnd k .zero], boundedConstructible (condensedRingObj Λ _) D →
        IsTraitGenericFibreComparison Λ D) ∧
      (∀ K : DΛ[Λ, endTrait k .zero], boundedConstructible (condensedRingObj Λ _) K →
        ∃ (h : IsIso (traitSectionsRestriction Λ K))
          (h₀ : IsIso (traitSpecializationExtension Λ K h)),
          IsTraitSpecializationTriangle Λ S K h h₀) ∧
      ∀ (K K' : DΛ[Λ, endTrait k .zero]) (g : K ⟶ K')
        (h : IsIso (traitSectionsRestriction Λ K)) (h' : IsIso (traitSectionsRestriction Λ K'))
        (h₀ : IsIso (traitSpecializationExtension Λ K h))
        (h₀' : IsIso (traitSpecializationExtension Λ K' h')),
        IsTraitSpecializationNatural Λ K K' g h h' h₀ h₀'

end Statement

end Langlands.Henniart.Laumon
