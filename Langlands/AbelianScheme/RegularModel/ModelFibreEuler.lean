import Langlands.AbelianScheme.RegularModel.PicardTorsionSpecializationStatement
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.BaseChange
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.GlobalSectionsProper
import WeilConjectures.AlgebraicGeometry.SteinFactorizationAffine
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # The Euler characteristic of the special fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry IsLocalRing
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- The Euler characteristic of the structure sheaf in dimension at most one
is the dimension of global functions minus the first cohomology dimension. -/
theorem eulerChar_unit_eq_finrankΓ_sub_arithmeticGenus_of_dim_le_one
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (hdim : topologicalKrullDim Y ≤ 1) :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    (𝟙_ Y.Modules).eulerChar k = (p.finrankΓ : ℤ) - (Scheme.arithmeticGenus k Y : ℤ) := by
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : IsNoetherian Y := Scheme.Modules.isNoetherian_of_isProper k (X := Y)
  let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  have hvan (q : ℕ) (hq : 1 < q) : Subsingleton (F.H q) := by
    apply Scheme.Modules.subsingleton_H_of_topologicalKrullDim_lt F
    exact lt_of_le_of_lt hdim (by exact_mod_cast hq)
  change F.eulerChar k = (p.finrankΓ : ℤ) - (Scheme.arithmeticGenus k Y : ℤ)
  rw [Scheme.Modules.eulerChar_eq_sum_range_of_subsingleton k F (D := 1) hvan,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_mul, pow_one, neg_one_mul, sub_eq_add_neg]
  have h0 : F.finrankH k 0 = p.finrankΓ := Scheme.Modules.finrankH_unit_zero_eq_finrankΓ
  exact congrArg₂ (fun a b : ℕ ↦ (a : ℤ) + -(b : ℤ)) h0 rfl

/-- A proper reduced connected scheme with a rational point has only constant
global functions. -/
theorem finrankΓ_eq_one_of_reduced_connected_of_point
    {k : Type u} [Field k] {Y : Scheme.{u}} [IsReduced Y] [ConnectedSpace Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (r : Spec (.of k) ⟶ Y)
    (hr : r ≫ p = 𝟙 _) : p.finrankΓ = 1 := by
  let B := Γ(Y, ⊤)
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  let : Algebra k B := p.ΓAlgebra
  let : Module.Finite k B := Scheme.finite_globalSectionsRingHom_of_isProper
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  let : GeometricallyConnected Y.toSpecΓ := p.steinFactorization_affine.2.2.1
  let : Surjective Y.toSpecΓ := inferInstance
  let : ConnectedSpace (PrimeSpectrum B) :=
    Y.toSpecΓ.surjective.connectedSpace Y.toSpecΓ.continuous
  let : Subsingleton (PrimeSpectrum B) := ⟨fun a b ↦ by
    have hc : IsClopen ({a} : Set (PrimeSpectrum B)) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have he := hc.eq_univ (Set.singleton_nonempty a)
    have hb : b ∈ ({a} : Set (PrimeSpectrum B)) := he.symm ▸ Set.mem_univ b
    exact (Set.mem_singleton_iff.mp hb).symm⟩
  let : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  let : Field B := ((PrimeSpectrum.subsingleton_iff_isField_of_isReduced (R := B)).mp inferInstance).toField
  let β := r.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom
  have hβ : ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) ≫ β = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, hr,
      Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  let g : B →ₐ[k] k :=
    ⟨β.hom, fun a ↦ congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of k ↦ h a) hβ⟩
  have hsurj : Function.Surjective g := fun a ↦ ⟨algebraMap k B a, g.commutes a⟩
  let e := AlgEquiv.ofBijective g ⟨g.injective, hsurj⟩
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self k)

private theorem eulerChar_unit_eq_eulerCharFiber_of_isPullback
    {k : Type u} [Field k] {Y X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    (j : Y ⟶ X) (p : Y ⟶ Spec (.of k)) (b : Spec (.of k) ⟶ T)
    (hp : IsPullback j p f b) :
    let : Y.Over (Spec (.of k)) := ⟨p⟩
    (𝟙_ Y.Modules).eulerChar k = (𝟙_ X.Modules).eulerCharFiber f (b (closedPoint k)) := by
  let M := SheafOfModules.unit X.ringCatSheaf
  let : M.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree M
  let : M.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation M
  have : (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_unit
  have h := Scheme.Modules.eulerCharFiber_pullback_of_isPullback f M b j p hp (closedPoint k)
  rw [Scheme.Modules.eulerCharFiber_congr (Scheme.Modules.pullbackObjUnitIso j) p] at h
  exact (Scheme.Modules.eulerCharFiber_eq_eulerChar p (SheafOfModules.unit Y.ringCatSheaf)
    (closedPoint k)).symm.trans h

/-- In a regular proper model of a smooth proper geometrically connected curve,
the closed fibre has structure-sheaf Euler characteristic `1 - g`. -/
theorem modelClosedFibre_eulerChar_unit
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C X : Scheme.{u}} (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i) :
    let k := ResidueField R
    let : (modelClosedFibre x).Over (Spec (.of k)) := ⟨modelClosedFibreHom x⟩
    (𝟙_ (modelClosedFibre x).Modules).eulerChar k = 1 - (c.genus : ℤ) := by
  let k := ResidueField R
  let Y := modelClosedFibre x
  let : Y.Over (Spec (.of k)) := ⟨modelClosedFibreHom x⟩
  let : C.Over (Spec (.of K)) := ⟨c⟩
  let : IsProper x := hmodel.2.1
  let : Flat x := hmodel.2.2.1
  let : IsProper c := hc.2.1
  let : SmoothOfRelativeDimension 1 c := hc.1
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyReduced c := Smooth.geometricallyReduced c
  let : GeometricallyConnected c := hc.2.2
  let : LocallyOfFinitePresentation x :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing x
  let : IsGrothendieckAbelian.{u} X.Modules := Scheme.Modules.isGrothendieckAbelian X
  let M := SheafOfModules.unit X.ringCatSheaf
  let : M.IsFiniteLocallyFree := SheafOfModules.IsInvertible.isFiniteLocallyFree M
  let : M.IsFinitePresentation := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation M
  have hloc := Scheme.Modules.isLocallyConstant_eulerCharFiber x M
    (Scheme.Modules.isFlatOver_of_isInvertible x M)
  let bk := Spec.algebraMap R k
  let bK := Spec.algebraMap R K
  have hY := eulerChar_unit_eq_eulerCharFiber_of_isPullback x (modelClosedFibreι x)
    (modelClosedFibreHom x) bk (IsPullback.of_hasPullback x bk)
  have hC := eulerChar_unit_eq_eulerCharFiber_of_isPullback x i c bK hmodel.2.2.2
  have hgen : (𝟙_ C.Modules).eulerChar K = 1 - (c.genus : ℤ) := by
    let : GeometricallyReduced (C ↘ Spec (.of K)) := inferInstanceAs (GeometricallyReduced c)
    let : GeometricallyConnected (C ↘ Spec (.of K)) := inferInstanceAs (GeometricallyConnected c)
    let : SmoothOfRelativeDimension 1 (C ↘ Spec (.of K)) := inferInstanceAs (SmoothOfRelativeDimension 1 c)
    let : IsProper (C ↘ Spec (.of K)) := inferInstanceAs (IsProper c)
    change Scheme.Modules.eulerChar K (SheafOfModules.unit C.ringCatSheaf) = 1 - (c.genus : ℤ)
    rw [Scheme.eulerChar_unit_eq, ← Scheme.genus_eq_arithmeticGenus]
    rfl
  exact hY.trans ((hloc.apply_eq_of_preconnectedSpace (bk (closedPoint k)) (bK (closedPoint K))).trans
    (hC.symm.trans hgen))

end Langlands.AbelianScheme
