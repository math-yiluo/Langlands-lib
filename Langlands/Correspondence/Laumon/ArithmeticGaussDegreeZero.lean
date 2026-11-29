import Langlands.Correspondence.Laumon.ArithmeticFourierTwistedCompact
import Langlands.Correspondence.Laumon.ArithmeticGaussLine
import Langlands.Correspondence.Laumon.GeometricPuncturedLine
import Langlands.Correspondence.Laumon.CondensedLisseVanishing
import WeilConjectures.WeilSheaf.CondensedModelBaseChange
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.LeftTExact

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The pullback of the regular module in degree zero is the regular module in degree
zero. -/
def singleRegularPullbackIso {W Y : Scheme.{u}} (g : W ⟶ Y) :
    (CondensedRing.upperStar Λ g).mapDerivedCategory.obj ((DerivedCategory.singleFunctor _ 0).obj
        (CategoryTheory.Mod.regular (condensedRingObj Λ Y))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (CategoryTheory.Mod.regular (condensedRingObj Λ W)) :=
  ((CondensedRing.upperStar Λ g).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (CondensedRing.upperStarObjRegularIso Λ g)

variable {l : ℕ} [Fact l.Prime]

local notation "𝐐" => Profinite.padicAlgClRingObj l

/-- If the compact pushforward of a locally free module in degree zero, shifted by one, is a
positive shift of the regular module, then the regular module in degree zero is zero. The
hypothesis on points is the one of
`eq_zero_of_single_regular_hom_rightDerivedLowerShriek`. -/
theorem isZero_single_regular_of_shift_iso {U S : Scheme.{u}} {f : U ⟶ S}
    (c : Compactification f)
    {N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj 𝐐 U)}
    (hN : IsLocallyFree (condensedRingObj 𝐐 U) N)
    (hU : ∀ y : U, ∃ y' : U, y' ⤳ y ∧ ∃ x : c.Z, x ∉ Set.range c.i ∧ c.i y' ⤳ x)
    (m : ℤ) (hm : 0 < m)
    (E : (shiftFunctor _ (1 : ℤ)).obj ((CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐 c).obj
        ((DerivedCategory.singleFunctor _ 0).obj N)) ≅
      (shiftFunctor _ m).obj ((DerivedCategory.singleFunctor _ 0).obj
        (CategoryTheory.Mod.regular (condensedRingObj 𝐐 S)))) :
    IsZero ((DerivedCategory.singleFunctor _ 0).obj
      (CategoryTheory.Mod.regular (condensedRingObj 𝐐 S))) := by
  let X := (DerivedCategory.singleFunctor _ 0).obj
    (CategoryTheory.Mod.regular (condensedRingObj 𝐐 S))
  let Y := (CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐 c).obj
    ((DerivedCategory.singleFunctor _ 0).obj N)
  have hinv : E.inv = 0 := by
    rcases (by lia : m = 1 ∨ 1 < m) with rfl | h2
    · obtain ⟨φ, hφ⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective E.inv
      rw [← hφ, eq_zero_of_single_regular_hom_rightDerivedLowerShriek c hN hU φ,
        Functor.map_zero]
    · let e1 : (DerivedCategory.singleFunctor _ 0).obj
            ((CondensedRing.openImmersionLowerShriek 𝐐 c.i).obj N) ≅
          (CondensedRing.openImmersionLowerShriek 𝐐 c.i).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor _ 0).obj N) :=
        (((CondensedRing.openImmersionLowerShriek 𝐐 c.i).mapDerivedCategorySingleFunctor 0).app
          N).symm
      have h1 : ((CondensedRing.openImmersionLowerShriek 𝐐 c.i).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 :=
        DerivedCategory.TStructure.t.isGE_of_iso e1 0
      have h2' : Y.IsGE 0 := (CondensedRing.lowerStar 𝐐 c.g).isGE_rightDerivedFunctor_obj _ 0
      have h3 : DerivedCategory.TStructure.t.IsGE ((shiftFunctor _ (1 : ℤ)).obj Y) (-1) :=
        DerivedCategory.TStructure.t.isGE_shift Y 0 1 (-1)
      have h4 : DerivedCategory.TStructure.t.IsLE ((shiftFunctor _ m).obj X) (-m) :=
        DerivedCategory.TStructure.t.isLE_shift X 0 m (-m)
      exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE E.inv (-m) (-1) (by lia) h4 h3
  have hz : IsZero ((shiftFunctor _ m).obj X) :=
    (IsZero.iff_id_eq_zero _).2 (by rw [← E.inv_hom_id, hinv, zero_comp])
  exact ((shiftFunctor _ (-m)).map_isZero hz).of_iso (shiftShiftNeg X m).symm

end AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "Specₖ" => Spec (CommRingCat.of k)
local notation "s" => Comma.hom (fourierPuncturedLine k)
local notation "π" => (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :
  Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of k))

/-- The tensor product of the Kummer line and the Artin–Schreier line on the punctured line is
locally free. -/
theorem isLocallyFree_gaussIntegrand (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsLocallyFree (condensedRingObj 𝐐[ℓ] (fourierPuncturedLine k).left)
      (kummerLine k ℓ n hζ₀ χ ⊗ puncturedArtinSchreierLine k ℓ ψ) := by
  have hK := isLocallyFree_kummerLine k ℓ n hζ₀ χ
  have hχ := condensedFourierCharacter_ne_one k ℓ ψ hψ
  have hL : IsLocallyFree (condensedRingObj 𝐐[ℓ] (fourierPuncturedLine k).left)
      (puncturedArtinSchreierLine k ℓ ψ) :=
    ((condensedArtinSchreierSheafOf_lisse_local_model k ℓ (fourierPuncturedLine k).left
      (condensedFourierCharacter k ℓ ψ) hχ (puncturedCoordinate k)).1).isLocallyFree
  exact isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ
    (fourierPuncturedLine k).left
    (hK.isLocallyFinitelyPresented_tensorObj hL.isLocallyFinitelyPresented)

set_option maxHeartbeats 800000 in
/-- If the pullback of the Gauss line to the algebraic closure is the regular module shifted
by `m`, and the regular module over the algebraic closure is nonzero, then `m ≤ 0`. -/
theorem gaussLine_geometric_shift_le (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (m : ℤ)
    (e : (CondensedRing.upperStar 𝐐[ℓ] π).leftDerivedFunctor.obj (gaussLine k ℓ n hζ₀ χ ψ) ≅
      (shiftFunctor _ m).obj ((DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular
        (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k)))))))
    (h0 : ¬ IsZero ((DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular
        (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k))))))) :
    m ≤ 0 := by
  by_contra hm
  have hm : 0 < m := by lia
  let c := puncturedLineCompactification k
  let cb := c.geometricFiber (t := 𝟙 Specₖ) (Category.comp_id s)
  let pS := Scheme.Hom.geometricFiberProj (𝟙 Specₖ)
  let pU := Scheme.Hom.geometricFiberProj s
  let q := Scheme.Hom.geometricFiberToAlgebraicClosure (𝟙 Specₖ)
  let M := kummerLine k ℓ n hζ₀ χ ⊗ puncturedArtinSchreierLine k ℓ ψ
  have hM : IsLocallyFree _ M := isLocallyFree_gaussIntegrand k ℓ n hζ₀ χ ψ hψ
  let N := (CondensedRing.upperStar 𝐐[ℓ] pU).obj M
  have hN : IsLocallyFree _ N := hM.upperStar 𝐐[ℓ] pU
  let G := gaussLine k ℓ n hζ₀ χ ψ
  let X := (DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular
    (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k)))))
  have hq : q ≫ π = pS :=
    (Scheme.Hom.geometricFiber_condition (𝟙 Specₖ)).symm.trans (Category.comp_id _)
  -- the hypothesis, pulled back to the geometric fibre of the base
  let a : (CondensedRing.upperStar 𝐐[ℓ] pS).mapDerivedCategory.obj G ≅
      (shiftFunctor _ m).obj ((DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular
        (condensedRingObj 𝐐[ℓ] (Scheme.Hom.geometricFiber (𝟙 Specₖ))))) :=
    (leftDerivedUpperStarIsoMapDerivedCategory 𝐐[ℓ] pS).symm.app G ≪≫
      eqToIso (congrArg (fun f ↦ (CondensedRing.upperStar 𝐐[ℓ] f).leftDerivedFunctor.obj G) hq.symm) ≪≫
      (leftDerivedUpperStarComp 𝐐[ℓ] q π).app G ≪≫
      (CondensedRing.upperStar 𝐐[ℓ] q).leftDerivedFunctor.mapIso e ≪≫
      (leftDerivedUpperStarIsoMapDerivedCategory 𝐐[ℓ] q).app _ ≪≫
      ((CondensedRing.upperStar 𝐐[ℓ] q).mapDerivedCategory.commShiftIso m).app X ≪≫
      (shiftFunctor _ m).mapIso (AlgebraicGeometry.ProEtale.singleRegularPullbackIso 𝐐[ℓ] q)
  -- the Gauss line as a shifted compact pushforward of a module in degree zero
  let eG : G ≅ (shiftFunctor _ (1 : ℤ)).obj
      ((CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐[ℓ] c).obj
        ((DerivedCategory.singleFunctor _ 0).obj M)) :=
    (shiftFunctor _ (1 : ℤ)).mapIso
      ((CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐[ℓ] c).mapIso
        ((isLocallyFree_kummerLine k ℓ n hζ₀ χ).singleFunctorTensorObjIso
          (puncturedArtinSchreierLine k ℓ ψ) 0))
  let b : (CondensedRing.upperStar 𝐐[ℓ] pS).mapDerivedCategory.obj G ≅
      (shiftFunctor _ (1 : ℤ)).obj
        ((CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐[ℓ] cb).obj
          ((DerivedCategory.singleFunctor _ 0).obj N)) :=
    (CondensedRing.upperStar 𝐐[ℓ] pS).mapDerivedCategory.mapIso eG ≪≫
      ((CondensedRing.upperStar 𝐐[ℓ] pS).mapDerivedCategory.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso
        ((rightDerivedLowerShriekGeometricFiberIso 𝐐[ℓ] c (t := 𝟙 Specₖ)
            (Category.comp_id s)).app _ ≪≫
          (CondensedRing.rightDerivedLowerShriekOfCompactification 𝐐[ℓ] cb).mapIso
            (((CondensedRing.upperStar 𝐐[ℓ] pU).mapDerivedCategorySingleFunctor 0).app M))
  have hz := AlgebraicGeometry.ProEtale.isZero_single_regular_of_shift_iso cb hN
    (puncturedLine_geometricFiber_specializes k) m hm (b.symm ≪≫ a)
  have : IsIso q := (inferInstance : IsIso (pullback.snd (𝟙 Specₖ) π))
  exact h0 (((CondensedRing.upperStar 𝐐[ℓ] (inv q)).mapDerivedCategory.map_isZero hz).of_iso
    (AlgebraicGeometry.ProEtale.singleRegularPullbackIso 𝐐[ℓ] (inv q)).symm)

end Langlands.Henniart.Laumon
