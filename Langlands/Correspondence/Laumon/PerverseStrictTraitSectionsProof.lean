import Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsStatement
import Langlands.Correspondence.Laumon.FourierStrictTargetLocalization
import Langlands.Correspondence.Laumon.PunctualFreeDirectImage
import Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing
import Langlands.AlgebraicGeometry.StrictLocalizationWeaklyEtale
import WeilConjectures.TraceFormula.OpenCover
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.WeaklyEtale
import WeilConjectures.CategoryTheory.Adjunction.ExchangeTransport
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.StalkUpperStar
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.WeaklyEtaleBaseChange
import WeilConjectures.SixFunctors.ProEtale.Adic.ClosedImmersion
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp
import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.FourierFiniteSpecialPoint
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.EndRingSimplePoints
import Langlands.Correspondence.Laumon.StrictTargetTraitRange
import Langlands.Tactic.ExactModProofs

/-!
# Sections of `𝓗⁻¹` of a perverse complex over the strict trait at a finite point: proof

This file proves `PerverseStrictTraitSectionsInjectiveStatement`. Let `F` be a complex on the
affine line `A` with curve-perverse Weil realization, `G = 𝓗⁻¹F`, `π : S ⟶ A` the strict trait
`S = Spec (endStrictRing κ)` at the closed point `x` under `a`, and `g : η̄ ⟶ S` its geometric
generic point. Coefficient sections are morphisms out of the unit object, so it suffices that
the unit `π^* G ⟶ g_* g^* π^* G` is a monomorphism. This follows in four steps.

1. With `j : U ⟶ A` the complement of `x`, the unit `G ⟶ j_* j^* G` is a monomorphism, because
   `𝓗⁻¹` of a perverse complex has no nonzero subsheaf with finite support (BBD (4.0.1)–(4.0.2);
   `mono_upperStarLowerStarAdjunction_unit_app` for Weil sheaves), and monomorphy of the unit
   descends from Weil sheaves through `ℓ`-adic sheaves on the geometric fibre to module objects.
2. `π` is weakly étale, being a strict localization; weakly étale base change gives that the unit
   along the preimage `j' : V ⟶ S` of `U` is a monomorphism at `π^* G`.
3. `V` consists of the image of the geometric generic point alone, and `g = h ≫ j'` with `h`
   surjective; the kernel `K` of the unit along `g` has `g^* K = 0`, hence `j'^* K = 0`, so `K`
   vanishes since it embeds in `π^* G`.
4. The monomorphism gives injectivity on coefficient sections.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

local notation "Λ[" ℓ "]" => Profinite.padicAlgClRingObj ℓ

section Adjunction

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
  {L : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞} (adj : L ⊣ R)

/-- The kernel of the unit `G ⟶ R L G` of an adjunction `L ⊣ R` is killed by `L` when `L`
preserves monomorphisms: `L` of the unit is a split monomorphism (the triangle identity). -/
theorem isZero_map_kernel_unit_app [L.PreservesMonomorphisms] [L.PreservesZeroMorphisms]
    (G : 𝒞) [HasKernel (adj.unit.app G)] : IsZero (L.obj (kernel (adj.unit.app G))) := by
  have hs : IsSplitMono (L.map (adj.unit.app G)) := isSplitMono_map_unit_app adj G
  have hκ : L.map (kernel.ι (adj.unit.app G)) = 0 := by
    rw [← cancel_mono (L.map (adj.unit.app G)), ← Functor.map_comp, kernel.condition,
      Functor.map_zero, zero_comp]
  exact IsZero.of_mono_eq_zero _ hκ

/-- An object with a monomorphism `ι : K ⟶ H` into an object at which the unit of `L ⊣ R` is a
monomorphism vanishes as soon as `L K` does: by naturality `ι` followed by the unit factors
through `R L K = 0`. -/
theorem isZero_of_mono_unit_app [hR : R.PreservesZeroMorphisms] {K H : 𝒞} (ι : K ⟶ H) [Mono ι]
    [Mono (adj.unit.app H)] (hK : IsZero (L.obj K)) : IsZero K := by
  refine IsZero.of_mono_eq_zero ι ?_
  rw [← cancel_mono (adj.unit.app H), zero_comp]
  have := adj.unit.naturality ι
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at this
  rw [this, ((R.map_isZero hK).eq_of_tgt (adj.unit.app K) 0), zero_comp]

/-- A unit is a monomorphism as soon as its kernel, which `L` kills, is also killed by the left
adjoint `L'` of a second adjunction whose unit at the same object is a monomorphism. -/
theorem mono_unit_of_mono_unit_of_isZero {𝒟' : Type*} [Category 𝒟'] [Preadditive 𝒟']
    {L' : 𝒞 ⥤ 𝒟'} {R' : 𝒟' ⥤ 𝒞} (adj' : L' ⊣ R') [L.PreservesMonomorphisms]
    [L.PreservesZeroMorphisms] [R'.PreservesZeroMorphisms] (G : 𝒞) [HasKernel (adj.unit.app G)]
    [hG : Mono (adj'.unit.app G)]
    (h : IsZero (L.obj (kernel (adj.unit.app G))) → IsZero (L'.obj (kernel (adj.unit.app G)))) :
    Mono (adj.unit.app G) :=
  Preadditive.mono_of_isZero_kernel _ (isZero_of_mono_unit_app adj' (H := G) (kernel.ι _)
    (h (isZero_map_kernel_unit_app adj G)))

/-- A monomorphic unit is transported along an exchange morphism that is invertible at the
relevant object: `G` of the unit of `adj` at `M`, followed by the exchange morphism, is the unit of
`adj'` at `G M` followed by a map. -/
theorem mono_unit_of_isIso_exchangeRight_app {ℬ 𝒜 ℬ' 𝒜' : Type*} [Category ℬ] [Category 𝒜]
    [Category ℬ'] [Category 𝒜'] {Lf : ℬ ⥤ 𝒜} {Rf : 𝒜 ⥤ ℬ} {Lf' : ℬ' ⥤ 𝒜'} {Rf' : 𝒜' ⥤ ℬ'}
    {G : ℬ ⥤ ℬ'} {G' : 𝒜 ⥤ 𝒜'} (adj : Lf ⊣ Rf) (adj' : Lf' ⊣ Rf') (θ : G ⋙ Lf' ≅ Lf ⋙ G')
    (M : ℬ) [G.PreservesMonomorphisms] [Mono (adj.unit.app M)]
    [hiso : IsIso ((Adjunction.exchangeRight adj adj' θ).app (Lf.obj M))] :
    Mono (adj'.unit.app (G.obj M)) := by
  have h := Adjunction.map_unit_comp_exchangeRight_app adj adj' θ M
  have : Mono (adj'.unit.app (G.obj M) ≫ Rf'.map (θ.hom.app M)) := by
    rw [← h]
    exact mono_comp _ _
  exact mono_of_mono _ (Rf'.map (θ.hom.app M))

end Adjunction

section WeilUnit

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {C : Scheme.{u}} [C.Over (Spec (.of k₀))] [LocallyOfFiniteType (C ↘ Spec (.of k₀))]

variable {U : Scheme.{u}} [U.Over (Spec (.of k₀))] (j : U ⟶ C) [IsOpenImmersion j]
  [QuasiCompact j] [j.IsOver (Spec (.of k₀))]

/-- A monomorphic unit of Weil sheaves along `j` has a monomorphic underlying unit of `ℓ`-adic
sheaves along the base change `j̄` of `j` to the geometric fibres. -/
theorem mono_adicUnit_of_mono_weilUnit (H : AlgebraicGeometry.WeilSheaf k₀ l C)
    [hH : Mono ((WeilSheaf.upperStarLowerStarAdjunction j).unit.app H)] :
    Mono ((adicUpperStarLowerStarAdjunction l
      (Scheme.Hom.geometricFiberMap j (comp_over j _))).unit.app H.obj.carrier) := by
  have h := (WeilSheaf.carrierFunctor k₀ l C).map_mono
    ((WeilSheaf.upperStarLowerStarAdjunction j).unit.app H)
  rw [← WeilSheaf.upperStarLowerStarAdjunction_unit_app_hom_hom_f]
  exact h

end WeilUnit

section CoverTransfer

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- In a commutative square `jbar ≫ p = pU ≫ j`, a module object whose pullback along `j`
vanishes has vanishing pullback along `p` followed by `jbar`. -/
theorem isZero_upperStar_upperStar_of_comp_eq {X Y Z W : Scheme.{u}} {p : Y ⟶ X} {j : Z ⟶ X}
    {jbar : W ⟶ Y} {pU : W ⟶ Z} (hsq : jbar ≫ p = pU ≫ j)
    {K : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (hK : IsZero ((j)^*⟦Λ⟧.obj K)) : IsZero ((jbar)^*⟦Λ⟧.obj ((p)^*⟦Λ⟧.obj K)) := by
  have h : IsZero ((jbar ≫ p)^*⟦Λ⟧.obj K) := by
    rw [hsq]
    exact ((pU)^*⟦Λ⟧.map_isZero hK).of_iso ((upperStarComp Λ pU j).app K)
  exact h.of_iso ((upperStarComp Λ jbar p).app K).symm

end CoverTransfer

section AdicTransfer

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The `ℓ`-adic sheaf of a module object over `Λ_Y` has vanishing pullback along `f` when the
module object does. -/
theorem isZero_adicUpperStar_inverse_of_isZero {Y W : Scheme.{u}} (f : W ⟶ Y)
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ[ℓ] Y))
    (hM : IsZero ((f)^*⟦Λ[ℓ]⟧.obj M)) :
    IsZero ((f)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ Y).inverse.obj M)) :=
  IsZero.of_iso ((adicSheafEquivCondensedMod ℓ W).inverse.map_isZero hM)
    ((upperStarCondensedModInverseIso ℓ f).app M).symm

/-- A module object over `Λ_Y` vanishes when its `ℓ`-adic sheaf does. -/
theorem isZero_of_isZero_adicSheafEquivCondensedMod_inverse {Y : Scheme.{u}}
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ[ℓ] Y))
    (h : IsZero ((adicSheafEquivCondensedMod ℓ Y).inverse.obj M)) : IsZero M :=
  IsZero.of_iso ((adicSheafEquivCondensedMod ℓ Y).functor.map_isZero h)
    ((adicSheafEquivCondensedMod ℓ Y).counitIso.app M).symm

/-- A subobject `K` of an `ℓ`-adic sheaf `H` at which the unit of `f^* ⊣ f_*` is a
monomorphism vanishes when `f^* K` does. -/
theorem isZero_of_mono_adicUnit {Y W : Scheme.{u}} (f : W ⟶ Y) {K H : AdicSheaf ℓ Y}
    (ι : K ⟶ H) [Mono ι] [Mono ((adicUpperStarLowerStarAdjunction ℓ f).unit.app H)]
    (hK : IsZero ((f)^*ᵃ[ℓ].obj K)) : IsZero K :=
  isZero_of_mono_unit_app (adicUpperStarLowerStarAdjunction ℓ f) ι hK

end AdicTransfer

section KernelTransfer

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {U : Scheme.{u}} [U.Over (Spec (.of k))] (j : U ⟶ Y) [j.IsOver (Spec (.of k))]

/-- The unit `M ⟶ j_* j^* M` of module objects over `Λ` is a monomorphism as soon as the
`ℓ`-adic sheaf of the pullback of its kernel to the geometric fibre embeds into an `ℓ`-adic
sheaf `H` at which the unit along the geometric fibre map of `j` is a monomorphism. -/
theorem mono_unit_of_mono_adicUnit
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ[ℓ] Y))
    {H : AdicSheaf ℓ (Y ↘ Spec (.of k)).geometricFiber}
    [Mono ((adicUpperStarLowerStarAdjunction ℓ
      (Scheme.Hom.geometricFiberMap j (comp_over j (Spec (.of k))))).unit.app H)]
    (ι : (adicSheafEquivCondensedMod ℓ (Y ↘ Spec (.of k)).geometricFiber).inverse.obj
        (((Y ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ[ℓ]⟧.obj
          (kernel ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j).unit.app M))) ⟶ H)
    [Mono ι] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j).unit.app M) := by
  refine Preadditive.mono_of_isZero_kernel _ ?_
  have hU := isZero_map_kernel_unit_app (CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j) M
  refine isZero_of_isZero_adicSheafEquivCondensedMod_inverse ℓ _ ?_
  rw [← isZero_adicUpperStar_geometricFiberProj_iff (Y ↘ Spec (.of k))]
  refine IsZero.of_iso ?_ ((upperStarCondensedModInverseIso ℓ
    (Y ↘ Spec (.of k)).geometricFiberProj).app _).symm
  exact isZero_of_mono_adicUnit ℓ _ ι (isZero_adicUpperStar_inverse_of_isZero ℓ
    (Scheme.Hom.geometricFiberMap j (comp_over j (Spec (.of k)))) _
    (isZero_upperStar_upperStar_of_comp_eq Λ[ℓ]
      (Scheme.Hom.geometricFiberMap_comp_geometricFiberProj j _) hU))

end KernelTransfer

section DirectImageUnit

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

-- `letI` rather than `let`: with `let` the kernel check of this proof does not finish.
set_option linter.style.haveILetI false in
/-- The pullback to the geometric fibre of a subobject of `𝓗⁻¹F` is, as an `ℓ`-adic sheaf, a
subobject of the underlying sheaf of `𝓗⁻¹` of the Weil realization of `F`. -/
theorem exists_mono_inverse_upperStar_homologySheaf (F : Dᵇc(X.left)⟦Λ[ℓ]⟧)
    {K : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1}) (condensedRingObj Λ[ℓ] X.left)}
    (ι : K ⟶ (DerivedCategory.homologyFunctor _ (-1)).obj F.obj) [Mono ι] :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    ∃ ι' : (adicSheafEquivCondensedMod ℓ (X.left ↘ Spec (.of k)).geometricFiber).inverse.obj
        (((X.left ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ[ℓ]⟧.obj K) ⟶
      ((WeilComplex.homologySheaf (-1)).obj ((weilRealization k ℓ X).obj F)).obj.carrier,
      Mono ι' := by
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have h1 : Mono (((X.left ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ[ℓ]⟧.map ι) :=
    Functor.map_mono _ ι
  have h2 : Mono ((adicSheafEquivCondensedMod ℓ (X.left ↘ Spec (.of k)).geometricFiber).inverse.map
      (((X.left ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ[ℓ]⟧.map ι)) :=
    Functor.map_mono _ _
  let e := (upperStarCondensedModInverseIso ℓ (X.left ↘ Spec (.of k)).geometricFiberProj).app
    ((DerivedCategory.homologyFunctor _ (-1)).obj F.obj) ≪≫
      (weilRealizationHomologySheafCarrierIso k ℓ X F (-1)).symm
  exact ⟨(adicSheafEquivCondensedMod ℓ (X.left ↘ Spec (.of k)).geometricFiber).inverse.map
      (((X.left ↘ Spec (.of k)).geometricFiberProj)^*⟦Λ[ℓ]⟧.map ι) ≫ e.hom, mono_comp _ _⟩

set_option maxHeartbeats 1000000 in
/-- **The unit `𝓗⁻¹F ⟶ j_* j^* 𝓗⁻¹F` is a monomorphism** for a curve-perverse `F` and a
quasi-compact open immersion `j` missing only finitely many closed points. -/
theorem mono_unit_homologySheaf_of_isCurvePerverse (F : Dᵇc(X.left)⟦Λ[ℓ]⟧)
    (hF : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj F))
    {U : Scheme.{u}} (j : U ⟶ X.left) [IsOpenImmersion j] [QuasiCompact j]
    (hfin : letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      {y : X.left.finitePoints | y.1 ∉ Set.range j.base}.Finite) :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j).unit.app
      ((DerivedCategory.homologyFunctor _ (-1)).obj F.obj)) := by
  let _ : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let _ : U.Over (Spec (.of k)) := ⟨j ≫ X.hom⟩
  have : j.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  have hW := mono_upperStarLowerStarAdjunction_unit_app j hF.2.2 hfin
  have hA := mono_adicUnit_of_mono_weilUnit j _ (hH := hW)
  obtain ⟨ι, hι⟩ := exists_mono_inverse_upperStar_homologySheaf k ℓ X F
    (kernel.ι ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j).unit.app
      ((DerivedCategory.homologyFunctor _ (-1)).obj F.obj)))
  exact mono_unit_of_mono_adicUnit ℓ j _ ι

end DirectImageUnit

section UnitTransfer

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Coefficient sections are morphisms out of the unit object, so a monomorphism of module
objects induces an injective map on coefficient sections. -/
theorem injective_coefficientSections_map_of_mono {X : Scheme.{u}}
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (f : M ⟶ N) [hf : Mono f] :
    Function.Injective ((condensedRingCoefficientSections Λ X).map f).hom :=
  fun _ _ h ↦ (cancel_mono f).1 h

/-- Transport of a monomorphic unit along an equality of target schemes. The kernel compares
units of adjunctions only through this lemma's statement, so that the same morphism `g`
regarded with two definitionally equal targets needs no unfolding of the adjunction. -/
theorem mono_unit_app_of_heq {W Y Y' : Scheme.{u}} (hY : Y = Y') (g : W ⟶ Y) (g' : W ⟶ Y')
    (hg : HEq g g') (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    (M' : Mod (Sheaf (Scheme.ProEt.topology Y') Ab.{u + 1}) (condensedRingObj Λ Y'))
    (hM : HEq M M') [hU : Mono ((CondensedRing.upperStarLowerStarAdjunction Λ g).unit.app M)] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ g').unit.app M') := by
  subst hY
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hM
  exact hU

/-- **Weakly étale base change of a monomorphic unit.** For a cartesian square
`g' ≫ f = f' ≫ g` with `g` and `g'` weakly étale, if the unit `M ⟶ f_* f^* M` is a monomorphism
then so is the unit `g^* M ⟶ f'_* f'^* g^* M`. -/
theorem mono_unit_of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (hsq : IsPullback g' f' f g) [WeaklyEtale g] [WeaklyEtale g']
    (M : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))
    [hM : Mono ((CondensedRing.upperStarLowerStarAdjunction Λ f).unit.app M)] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ f').unit.app ((g)^*⟦Λ⟧.obj M)) := by
  have hiso : IsIso (lowerStarBaseChange Λ hsq.toCommSq) :=
    isIso_lowerStarBaseChange_of_isPullback Λ hsq
  rw [lowerStarBaseChange_eq] at hiso
  exact mono_unit_of_isIso_exchangeRight_app (CondensedRing.upperStarLowerStarAdjunction Λ f)
    (CondensedRing.upperStarLowerStarAdjunction Λ f') (upperStarSquareComparison Λ hsq.toCommSq) M
    (hiso := NatIso.isIso_app_of_isIso _ _)

end UnitTransfer

section SurjectiveTransfer

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A module object whose pullback along `h ≫ j'` vanishes has vanishing pullback along `j'`
when `h` is quasi-compact and surjective; the vanishing is detected on `ℓ`-adic sheaves by
`isZero_of_forall_isZero_adicUpperStar`. -/
theorem isZero_upperStar_of_isZero_upperStar_comp {S V W : Scheme.{u}} (j' : V ⟶ S) (h : W ⟶ V)
    [QuasiCompact h] (hsurj : Function.Surjective h.base)
    (K : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ[ℓ] S))
    (hK : IsZero ((h ≫ j')^*⟦Λ[ℓ]⟧.obj K)) : IsZero ((j')^*⟦Λ[ℓ]⟧.obj K) := by
  have hK' : IsZero ((h)^*⟦Λ[ℓ]⟧.obj ((j')^*⟦Λ[ℓ]⟧.obj K)) :=
    hK.of_iso ((upperStarComp Λ[ℓ] h j').app K).symm
  have h₁ : IsZero ((h)^*ᵃ[ℓ].obj
      ((adicSheafEquivCondensedMod ℓ V).inverse.obj ((j')^*⟦Λ[ℓ]⟧.obj K))) :=
    ((adicSheafEquivCondensedMod ℓ W).inverse.map_isZero hK').of_iso
      ((upperStarCondensedModInverseIso ℓ h).app _).symm
  have h₂ := isZero_of_forall_isZero_adicUpperStar (κ := PUnit.{1}) (fun _ ↦ h)
    (fun x ↦ ⟨PUnit.unit, hsurj x⟩) _ fun _ ↦ h₁
  exact ((adicSheafEquivCondensedMod ℓ V).functor.map_isZero h₂).of_iso
    ((adicSheafEquivCondensedMod ℓ V).counitIso.app _).symm

/-- **Transfer of a monomorphic unit along a surjection.** Let `g = h ≫ j'` with `h`
quasi-compact and surjective. If the unit of `j'^* ⊣ j'_*` at `M` is a monomorphism, so is the
unit of `g^* ⊣ g_*` at `M`: the kernel `K` of the latter has `g^* K = 0`, hence `j'^* K = 0`
since `h` is surjective, and `K` embeds in `M`. -/
theorem mono_unit_of_comp_eq_of_surjective {S V W : Scheme.{u}} (j' : V ⟶ S) (h : W ⟶ V)
    (g : W ⟶ S) (hg : h ≫ j' = g) [QuasiCompact h] (hsurj : Function.Surjective h.base)
    (M : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ[ℓ] S))
    [hM : Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j').unit.app M)] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] g).unit.app M) := by
  subst hg
  exact mono_unit_of_mono_unit_of_isZero
    (CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] (h ≫ j'))
    (CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] j') M (hG := hM)
    (isZero_upperStar_of_isZero_upperStar_comp ℓ j' h hsurj _)

end SurjectiveTransfer

section OpenLift

/-- A lift of `g : Y ⟶ X` through an open subscheme `U` is surjective on points when every point
of `U` is the image of a single point of `Y`. -/
theorem surjective_lift_base_of_forall_mem {X Y : Scheme.{u}} (U : X.Opens) (g : Y ⟶ X)
    (hg : Set.range g ⊆ Set.range U.ι) (y : Y) (h : ∀ x ∈ U, x = g.base y) :
    Function.Surjective (IsOpenImmersion.lift U.ι g hg).base := by
  intro v
  refine ⟨y, U.ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
  exact (h _ v.2).symm

end OpenLift

section StrictTraitPoints

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

/-- The structure map of the strict trait sends the closed point to the point of the affine
line under the rational point `a` of `A_κ`. -/
theorem fourierStrictTargetMap_base_closedPoint :
    (fourierStrictTargetMap (finiteFourierTargetTrait k κ a)).base
      (IsLocalRing.closedPoint (endStrictRing κ)) = fourierBaseChangePoint k κ a := by
  have : IsLocalHom (endResidue κ) :=
    ⟨fun x hx ↦ (isUnit_iff_endResidue_ne_zero κ x).2 hx.ne_zero⟩
  have h1 : (Spec.map (CommRingCat.ofHom (endStrictRingHom κ))).base
      (IsLocalRing.closedPoint (endStrictRing κ)) = IsLocalRing.closedPoint (endRing κ) :=
    IsLocalRing.comap_closedPoint (endStrictRingHom κ)
  have h2 : (Spec.map (CommRingCat.ofHom (endResidue κ))).base (IsLocalRing.closedPoint κ) =
      IsLocalRing.closedPoint (endRing κ) :=
    IsLocalRing.comap_closedPoint (endResidue κ)
  change (finiteFourierTargetTrait k κ a).base
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ))).base _) = _
  rw [h1, ← h2]
  change (Spec.map (CommRingCat.ofHom (endResidue κ)) ≫ finiteFourierTargetTrait k κ a).base _ = _
  rw [finiteFourierTargetTrait_residue]
  rfl

/-- The same statement, for the structure map written as a composite. -/
theorem specMap_comp_finiteFourierTargetTrait_base_closedPoint :
    (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a).base
      (IsLocalRing.closedPoint (endStrictRing κ)) = fourierBaseChangePoint k κ a :=
  fourierStrictTargetMap_base_closedPoint k a

/-- In a local ring satisfying `Ring.DimensionLEOne` (every nonzero prime ideal is maximal), a
point corresponding to a nonzero prime is the closed point. -/
theorem eq_closedPoint_of_asIdeal_ne_bot {R : CommRingCat.{u}} [IsLocalRing R]
    [Ring.DimensionLEOne R] (v : Spec R) (hv : v.asIdeal ≠ ⊥) : v = IsLocalRing.closedPoint R :=
  PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal hv))

/-- An injective ring map sends the zero prime to the zero prime. -/
theorem asIdeal_spec_map_base_eq_bot {A B : CommRingCat.{u}} (f : A ⟶ B)
    (hf : Function.Injective f.hom) (x : Spec B) (hx : x.asIdeal = ⊥) :
    ((Spec.map f).base x).asIdeal = ⊥ := by
  rw [Spec.map_apply]
  change Ideal.comap f.hom x.asIdeal = ⊥
  rw [hx]
  exact Ideal.comap_bot_of_injective _ hf

variable (κ) in
/-- The strict trait has two points: its closed point and the image of its geometric generic
point. -/
theorem eq_closedPoint_or_eq_strictGenericPoint (v : Spec (.of (endStrictRing κ))) :
    v = IsLocalRing.closedPoint (endStrictRing κ) ∨
      v = (fourierStrictGenericPoint κ).base (IsLocalRing.closedPoint (endGenericClosure κ)) := by
  by_cases hv : v.asIdeal = ⊥
  · right
    exact PrimeSpectrum.ext (hv.trans (asIdeal_spec_map_base_eq_bot
      (CommRingCat.ofHom (strictGenericHom κ)) (strictGenericHom_injective (k := κ)) _
      (Ideal.eq_bot_of_prime _)).symm)
  · exact Or.inl (eq_closedPoint_of_asIdeal_ne_bot v hv)

end StrictTraitPoints

section StrictTraitComplement

variable (k : Type u) [Field k] [Finite k] {κ : Type u} [Field κ] [Algebra k κ] [Finite κ]
  (a : κ)

/-- The closed point of the affine line under the rational point `a` of `A_κ`, as a point with
finite residue field. -/
def strictTraitClosedPoint : (fourierLine k).left.finitePoints :=
  ⟨fourierBaseChangePoint k κ a,
    Scheme.Hom.map_mem_finitePoints _ (fourierPoint_mem_finitePoints κ a)⟩

/-- The open complement in the affine line of the closed point under `a`. -/
def strictTraitComplement : (fourierLine k).left.Opens :=
  finitePointsComplement (fourierLine k) (Set.finite_singleton (strictTraitClosedPoint k a))

theorem fourierBaseChangePoint_notMem_strictTraitComplement :
    fourierBaseChangePoint k κ a ∉ strictTraitComplement k a := by
  intro h
  exact h ⟨strictTraitClosedPoint k a, rfl, rfl⟩

theorem genericPoint_mem_strictTraitComplement :
    genericPoint (fourierLine k).left ∈ strictTraitComplement k a :=
  genericPoint_notMem_image_finitePoints (fourierLine k) _

/-- Only the closed point under `a` lies outside the complement. -/
theorem finite_finitePoints_notMem_range_strictTraitComplement :
    {y : (fourierLine k).left.finitePoints |
      y.1 ∉ Set.range (strictTraitComplement k a).ι.base}.Finite := by
  refine (Set.finite_singleton (strictTraitClosedPoint k a)).subset fun y hy ↦ ?_
  by_contra hne
  exact hy ⟨⟨y.1, (mem_finitePointsComplement (fourierLine k) _ y).2 hne⟩, rfl⟩

instance quasiCompact_strictTraitComplement_ι : QuasiCompact (strictTraitComplement k a).ι := by
  have : IsNoetherian (fourierLine k).left := isNoetherian_left (fourierLine k)
  exact ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩

/-- The structure map of the strict trait is weakly étale: it is a strict localization. -/
instance weaklyEtale_fourierStrictTargetMap_finiteFourierTargetTrait :
    WeaklyEtale (fourierStrictTargetMap (finiteFourierTargetTrait k κ a)) := by
  obtain ⟨e, he, -⟩ := isPointedFourierStrictTarget_finiteFourierTargetTrait (k := k) a
  have := isAlgClosed_endConstants κ
  rw [← he]
  infer_instance

/-- The structure map of the strict trait, written as a composite, is weakly étale. -/
instance weaklyEtale_specMap_comp_finiteFourierTargetTrait :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
      finiteFourierTargetTrait k κ a) :=
  weaklyEtale_fourierStrictTargetMap_finiteFourierTargetTrait k a

theorem range_fourierStrictGenericPoint_subset :
    Set.range (fourierStrictGenericPoint κ) ⊆ Set.range
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a).ι := by
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hy : y = IsLocalRing.closedPoint (endGenericClosure κ) := Subsingleton.elim _ _
  subst hy
  have h := genericPoint_mem_strictTraitComplement k a
  rw [← finiteFourierTargetGenericPoint_base k a] at h
  exact h

/-- The geometric generic point of the strict trait, through the preimage of the complement. -/
def strictGenericLift : Spec (.of (endGenericClosure κ)) ⟶
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
      strictTraitComplement k a).toScheme :=
  IsOpenImmersion.lift _ _ (range_fourierStrictGenericPoint_subset k a)

theorem strictGenericLift_fac :
    strictGenericLift k a ≫
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a).ι = fourierStrictGenericPoint κ :=
  IsOpenImmersion.lift_fac _ _ _

instance quasiCompact_strictGenericLift : QuasiCompact (strictGenericLift k a) := by
  have : QuasiCompact (strictGenericLift k a ≫
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a).ι) := by
    rw [strictGenericLift_fac]
    exact quasiCompact_of_compactSpace _
  exact QuasiCompact.of_comp (strictGenericLift k a)
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
      strictTraitComplement k a).ι

/-- The closed point of the strict trait does not lie in the preimage of the complement. -/
theorem closedPoint_notMem_strictTraitPreimage :
    IsLocalRing.closedPoint (endStrictRing κ) ∉
      (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a := by
  intro hv
  have hv' : (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
      finiteFourierTargetTrait k κ a).base (IsLocalRing.closedPoint (endStrictRing κ)) ∈
        strictTraitComplement k a := hv
  rw [specMap_comp_finiteFourierTargetTrait_base_closedPoint] at hv'
  exact fourierBaseChangePoint_notMem_strictTraitComplement k a hv'

/-- Every point of the preimage of the complement is the image of the geometric generic point. -/
theorem eq_strictGenericPoint_of_mem_strictTraitPreimage (x : Spec (.of (endStrictRing κ)))
    (hx : x ∈ (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
      finiteFourierTargetTrait k κ a) ⁻¹ᵁ strictTraitComplement k a) :
    x = (fourierStrictGenericPoint κ).base (IsLocalRing.closedPoint (endGenericClosure κ)) := by
  rcases eq_closedPoint_or_eq_strictGenericPoint κ x with h | h
  · subst h
    exact absurd hx (closedPoint_notMem_strictTraitPreimage k a)
  · exact h

/-- The preimage of the complement is the generic point of the strict trait. -/
theorem strictGenericLift_surjective : Function.Surjective (strictGenericLift k a).base :=
  surjective_lift_base_of_forall_mem _ _ _ (IsLocalRing.closedPoint (endGenericClosure κ))
    (eq_strictGenericPoint_of_mem_strictTraitPreimage k a)

end StrictTraitComplement

section StrictTraitUnit

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] {κ : Type u} [Field κ]
  [Algebra k κ] [Finite κ] (a : κ)
  (G : Mod (Sheaf (Scheme.ProEt.topology (fourierLine k).left) Ab.{u + 1})
    (condensedRingObj Λ[ℓ] (fourierLine k).left))

/-- Pulling back to the strict trait: the unit along the preimage of the complement of the closed
point is a monomorphism at the pullback of `G` when it is one at `G` along the complement. -/
theorem mono_unit_strictTraitPreimage
    [hU : Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ]
      (strictTraitComplement k a).ι).unit.app G)] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ]
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a).ι).unit.app
        ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
          finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G)) :=
  mono_unit_of_isPullback Λ[ℓ]
    (isPullback_morphismRestrict
      (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a)
      (strictTraitComplement k a)) _ (hM := hU)

/-- The unit along the geometric generic point of the strict trait, regarded as a morphism to
`Spec (endStrictRing κ)`, is a monomorphism at the pullback of `G` when the unit along the
preimage of the complement is one. -/
theorem mono_unit_strictGenericPoint_spec
    [hV : Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ]
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a).ι).unit.app
        ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
          finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G))] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] (Y := Spec (.of (endStrictRing κ)))
      (fourierStrictGenericPoint κ)).unit.app
        ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
          finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G)) :=
  mono_unit_of_comp_eq_of_surjective ℓ
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
      strictTraitComplement k a).ι
    (strictGenericLift k a) (fourierStrictGenericPoint κ)
    (strictGenericLift_fac k a) (strictGenericLift_surjective k a)
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
      finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G) (hM := hV)

/-- The unit along the geometric generic point of the strict trait is a monomorphism at the
pullback of `G` when the unit along the preimage of the complement is one. -/
theorem mono_unit_strictGenericPoint
    [hV : Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ]
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫ finiteFourierTargetTrait k κ a) ⁻¹ᵁ
        strictTraitComplement k a).ι).unit.app
        ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
          finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G))] :
    Mono ((CondensedRing.upperStarLowerStarAdjunction Λ[ℓ] (fourierStrictGenericPoint κ)).unit.app
      ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
        finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G)) :=
  mono_unit_app_of_heq Λ[ℓ] (Y := Spec (.of (endStrictRing κ))) (Y' := endStrictTrait κ) rfl
    (fourierStrictGenericPoint κ) (fourierStrictGenericPoint κ) HEq.rfl
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
      finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G)
    ((Spec.map (CommRingCat.ofHom (endStrictRingHom κ)) ≫
      finiteFourierTargetTrait k κ a)^*⟦Λ[ℓ]⟧.obj G) HEq.rfl
    (hU := mono_unit_strictGenericPoint_spec k ℓ a G (hV := hV))

omit [Finite κ] in
/-- Coefficient sections over `Spec (endStrictRing κ)` of a monomorphic unit along a morphism to
the strict trait are injective. The sections functor is taken at `Spec (endStrictRing κ)` and the
adjunction at `endStrictTrait κ`, written exactly as in
`PerverseStrictTraitSectionsInjectiveStatement`. -/
theorem injective_coefficientSections_strictTrait_unit_app {W : Scheme.{u}}
    (g : W ⟶ endStrictTrait κ)
    (M : Mod (Sheaf (Scheme.ProEt.topology (Spec (.of (endStrictRing κ)))) Ab.{u + 1})
      (condensedRingObj Λ[ℓ] (Spec (.of (endStrictRing κ)))))
    [hU : Mono ((upperStarLowerStarAdjunction Λ[ℓ] g).unit.app M)] :
    Function.Injective ((condensedRingCoefficientSections Λ[ℓ] (Spec (.of (endStrictRing κ)))).map
      ((upperStarLowerStarAdjunction Λ[ℓ] g).unit.app M)).hom :=
  injective_coefficientSections_map_of_mono Λ[ℓ] _ (hf := hU)

end StrictTraitUnit

/-- **Restriction of sections of `𝓗⁻¹` of a perverse complex from the strict trait at a finite
point to its geometric generic point is injective.** -/
theorem perverseStrictTraitSectionsInjective :
    PerverseStrictTraitSectionsInjectiveStatement.{u} := by
  intro k _ _ ℓ _ _ κ _ _ _ a F hF
  have hU := mono_unit_homologySheaf_of_isCurvePerverse k ℓ (fourierLine k) F hF
    (strictTraitComplement k a).ι (finite_finitePoints_notMem_range_strictTraitComplement k a)
  have hV := mono_unit_strictTraitPreimage k ℓ a _ (hU := hU)
  have hW := mono_unit_strictGenericPoint k ℓ a _ (hV := hV)
  -- The goal and the lemma's conclusion differ only in proofs nested in instance terms
  -- (auxiliary `_proof_` constants of the statement against the proofs found here).
  exact_mod_proofs (injective_coefficientSections_strictTrait_unit_app ℓ
    (fourierStrictGenericPoint κ) _ (hU := hW))

end Langlands.Henniart.Laumon
