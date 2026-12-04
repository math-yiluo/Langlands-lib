import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructiblePullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresented.Sections

/-!
# Pullback of endomorphisms of the constant complex

For an irreducible scheme, the values of an endomorphism of the constant sheaf
are constant. Pullback to any nonempty scheme therefore detects endomorphisms
of the constant sheaf and of the constant complex in degree zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

universe u

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "M[" W "]" =>
  Mod (Sheaf (Scheme.ProEt.topology (Over.left W)) Ab)
    (condensedRingObj Λ (Over.left W))
local notation "L[" g "]" => boundedConstructibleUpperStar Λ ℓ g

omit [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
private lemma restrictEnd_injective_of_preirreducible
    (f : X ⟶ Y) [Nonempty X.left] [PreirreducibleSpace Y.left] :
    Function.Injective (restrictEnd Λ f.left) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  let x : X.left := Classical.choice inferInstance
  have constant (t : End (Mod.regular (condensedRingObj Λ Y.left))) (y : Y.left) :
      endValue ℓ t y = endValue ℓ t (f.left x) :=
    ((PreirreducibleSpace.isPreirreducible_univ (X := Y.left)).image _
      (continuous_endValue t).continuousOn).subsingleton
      ⟨y, Set.mem_univ _, rfl⟩ ⟨f.left x, Set.mem_univ _, rfl⟩
  intro a b h
  have hx := congrArg (fun t ↦ endValue ℓ t x) h
  simp only [endValue_restrictEnd] at hx
  exact endValue_injective fun y ↦ by rw [constant a y, constant b y, hx]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a map from a nonempty scheme into a preirreducible scheme is
injective on endomorphisms of the constant complex. -/
theorem upperStar_map_injective_on_unit_of_preirreducible
    (f : X ⟶ Y) [Nonempty X.left] [PreirreducibleSpace Y.left] :
    Function.Injective (fun a : (𝟙_ D[Y]) ⟶ (𝟙_ D[Y]) ↦ L[f].map a) := by
  let SX := DerivedCategory.singleFunctor M[X] 0
  let SY := DerivedCategory.singleFunctor M[Y] 0
  let eY : SY.obj (𝟙_ M[Y]) ≅ (𝟙_ D[Y]).obj := DerivedCategory.singleFunctorObjUnitIso _
  let J := (Functor.isoWhiskerLeft SY
      (leftDerivedUpperStarIsoMapDerivedCategory Λ f.left)) ≪≫
    ((f.left)^*⟦Λ⟧).mapDerivedCategorySingleFunctor 0
  let FF := Functor.FullyFaithful.ofFullyFaithful SY
  intro a b h
  let ta := FF.preimage (eY.hom ≫ a.hom ≫ eY.inv)
  let tb := FF.preimage (eY.hom ≫ b.hom ≫ eY.inv)
  have ha : SY.map ta = eY.hom ≫ a.hom ≫ eY.inv := FF.map_preimage _
  have hb : SY.map tb = eY.hom ≫ b.hom ≫ eY.inv := FF.map_preimage _
  have hmap := congrArg (fun z ↦ z.hom) h
  simp only [boundedConstructibleUpperStar_map_hom] at hmap
  have hderived : L((f.left)^*⟦Λ⟧).map (SY.map ta) =
      L((f.left)^*⟦Λ⟧).map (SY.map tb) := by
    simp only [ha, hb, Functor.map_comp, hmap]
  have hn (t : (𝟙_ M[Y]) ⟶ (𝟙_ M[Y])) :
      L((f.left)^*⟦Λ⟧).map (SY.map t) ≫ J.hom.app (𝟙_ M[Y]) =
        J.hom.app (𝟙_ M[Y]) ≫ SX.map (((f.left)^*⟦Λ⟧).map t) :=
    J.hom.naturality t
  have hmod : ((f.left)^*⟦Λ⟧).map ta = ((f.left)^*⟦Λ⟧).map tb := by
    apply SX.map_injective
    rw [← cancel_epi (J.hom.app (𝟙_ M[Y])), ← hn ta, ← hn tb, hderived]
  have ht := restrictEnd_injective_of_preirreducible ℓ f
    (show restrictEnd Λ f.left (End.of ta) = restrictEnd Λ f.left (End.of tb) by
      simp only [restrictEnd_apply, hmod])
  have ht' : ta = tb := congrArg End.asHom ht
  apply ObjectProperty.hom_ext
  rw [← cancel_epi eY.hom, ← cancel_mono eY.inv, Category.assoc, Category.assoc, ← ha, ← hb, ht']

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.upperStar_map_injective_on_unit_of_preirreducible
