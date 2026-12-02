import Langlands.Cohomology.EtaleSmoothProperInertia.SpecializationExt
import Langlands.Cohomology.EtaleSmoothProperInertia.RingChangeExt
import WeilConjectures.AlgebraicGeometry.KilledSheafModuleLift
import WeilConjectures.ConstructibleSheaf.OfForget
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.SetLocallyConstant
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Coproducts

/-!
# The specialization isomorphism on `Ext` groups for torsion coefficients over any commutative ring
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
open Langlands.CategoryTheory.ExtMapTransfer

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

/-- The free sheaf on the terminal object is the constant sheaf `Λ_X`: weil-conjectures'
isomorphism `Etale.constantSheafIsoFreeSheafFinalObject` with the free sheaf on the final object,
followed by the free sheaf functor applied to the unique isomorphism of the final object with the
terminal object. -/
def constantRingIsoFreeSheafTerminal (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u}) :
    Sheaf.constantRing X.smallEtaleTopology Λ ≅ (Etale.freeSheaf Λ X).obj (⊤_ X.Etale) :=
  Etale.constantSheafIsoFreeSheafFinalObject Λ X ≪≫
    (Etale.freeSheaf Λ X).mapIso ((Etale.isTerminalFinalObject X).uniqueUpToIso terminalIsTerminal)

/-- **The specialization isomorphism on `Ext` groups for torsion coefficients.** Let `R` be a
strictly henselian local ring, `π : X ⟶ Spec R` smooth and proper, `t : Spec Ω ⟶ Spec R` a
geometric point with base change `h : X_t ⟶ X`, and `N ≠ 0` an integer invertible in `R`. Let `F`
be a sheaf of modules over any commutative ring `Λ` whose underlying abelian sheaf is killed by
`N` and whose underlying sheaf of sets is finite locally constant. Then inverse image along `h`
is bijective on every `Ext^n(Λ_X, F)`. -/
theorem bijective_mapExactFunctor_upperStar_of_smooth_of_isProper_of_torsion
    (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of R)} {X Xt : Scheme.{u}}
    (π : X ⟶ Spec (.of R)) [Smooth π] [IsProper π] {πt : Xt ⟶ Spec (.of Ω)} {h : Xt ⟶ X}
    (sq : IsPullback πt h t π) (N : ℕ) (hN₀ : N ≠ 0)
    (hNR : IsUnit (N : Γ(Spec (.of R), ⊤))) (Λ : Type (u + 1)) [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (hF : N • 𝟙 ((Etale.sheafForget₂ Λ X).obj F) = 0) (hlc : Scheme.IsSetFLC F) (n : ℕ) :
    Function.Bijective (fun e : Ext (Sheaf.constantRing X.smallEtaleTopology Λ) F n =>
      e.mapExactFunctor ((h)^*[ModuleCat.{u + 1} Λ])) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  have : IsProper πt :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq.flip
      ‹IsProper π›
  have : CompactSpace Xt := QuasiCompact.compactSpace_of_compactSpace πt
  have : QuasiSeparatedSpace Xt := quasiSeparatedSpace_of_quasiSeparated πt
  have : NeZero N := ⟨hN₀⟩
  obtain ⟨F', ⟨e⟩⟩ := exists_module_sheaf_of_nsmul_id_eq_zero X N
    ((Etale.sheafForget₂ Λ X).obj F) hF
  have hF'set : Scheme.IsSetFLC F' :=
    Scheme.IsFiniteLocallyConstantSheafOfTypes.of_iso
      ((sheafCompose X.smallEtaleTopology (CategoryTheory.forget AddCommGrpCat.{u + 1})).mapIso
        e.symm) hlc
  have hF'lc := Scheme.IsFiniteLocallyConstantSheaf.of_forget F' hF'set
  have h₂ := bijective_mapExactFunctor_upperStar_of_smooth_of_isProper R π sq N hN₀
    (by simp) hNR F' n
  rw [bijective_mapExactFunctor_iff_of_iso_left _ (constantRingIsoFreeSheafTerminal _ X),
    bijective_mapExactFunctor_upperStar_iff_forget₂] at h₂
  rw [bijective_mapExactFunctor_upperStar_iff_forget₂]
  exact (bijective_mapExactFunctor_iff_of_iso_right _ _ e n).1 h₂

end Langlands.Cohomology.EtaleSmoothProperInertia
