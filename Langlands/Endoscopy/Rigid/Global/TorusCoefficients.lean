import Langlands.Endoscopy.Rigid.Global.CocharacterMap
import Langlands.Endoscopy.Rigid.Global.CocharacterExactStatement
import Langlands.Endoscopy.Rigid.TorusObjectMultiple

/-! # Cocharacters of a quotient of tori

The lattice pair of Kaletha, *Global rigid inner forms*, §3.7, with the
Galois action on geometric cocharacters. A finite splitting index exists
whenever the target of the quotient map is a torus.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois CocharacterData
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {S T Sbar Tbar : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Geometric cocharacters of the target with the image of the source
cocharacters as the inner subgroup. -/
def torusCoefficients (q : S ⟶ Sbar) : CocharacterData Gal(K/F) (Ylat F K Sbar) where
  act := LocalDuality.torusAction F K Sbar
  inner := LinearMap.range (latticeMap (K := K) q)
  stable σ y hy := by
    obtain ⟨z, rfl⟩ := hy
    exact ⟨LocalDuality.torusAction F K S σ z, (torusAction_latticeMap q σ z).symm⟩

/-- A commuting square induces the map of coefficient pairs on the target
cocharacters. -/
def torusCoefficientMap {q : S ⟶ Sbar} {p : T ⟶ Tbar} (a : S ⟶ T) (b : Sbar ⟶ Tbar)
    (h : a ≫ p = q ≫ b) : (torusCoefficients K q).Hom (torusCoefficients K p) where
  lin := latticeMap b
  comm σ y := (torusAction_latticeMap b σ y).symm
  inner y hy := by
    obtain ⟨z, rfl⟩ := hy
    exact ⟨latticeMap a z, by rw [← latticeMap_comp_apply, h, latticeMap_comp_apply]⟩

theorem torusCoefficients_full (q : S ⟶ Sbar) :
    (torusCoefficients K q).fullAugmentation = augmentationImage (K := K) q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, _, ⟨y, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨σ, y, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, rfl⟩
    exact Submodule.subset_span ⟨σ, _, ⟨y, rfl⟩, rfl⟩

/-- Passing to torsion in a linear equivalence. -/
def torsionEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃ₗ[ℤ] B) :
    ↥(Submodule.torsion ℤ A) ≃ₗ[ℤ] ↥(Submodule.torsion ℤ B) :=
  { onTorsion e.toLinearMap with
    invFun := onTorsion e.symm.toLinearMap
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }

/-- Identification of the obstruction group with the torsion quotient by
augmentation in the torus lattice convention. -/
def torusObstructionEquiv (q : S ⟶ Sbar) :
    (torusCoefficients K q).Obstruction ≃ₗ[ℤ] YbarPlusTor (K := K) q :=
  torsionEquiv (Submodule.quotEquivOfEq _ _ (torusCoefficients_full K q))

variable [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))

/-- The rigid cocharacter group of a global torus quotient. -/
abbrev TorusPlusTor (q : S ⟶ Sbar) := GlobalPlusTor ιF (torusCoefficients (AlgebraicClosure F) q)

/-- The map on global rigid cocharacter groups for a commuting square. -/
def torusPlusMap {q : S ⟶ Sbar} {p : T ⟶ Tbar} (a : S ⟶ T) (b : Sbar ⟶ Tbar)
    (h : a ≫ p = q ≫ b) : TorusPlusTor ιF q →ₗ[ℤ] TorusPlusTor ιF p :=
  (torusCoefficientMap (AlgebraicClosure F) a b h).mapTor (absoluteSystem ιF).chosen

theorem exists_splitting_index (q : S ⟶ Sbar) (hbar : IsTorus Sbar.toGrp) :
    ∃ i : Index F, i.Splits (torusCoefficients (AlgebraicClosure F) q) := by
  obtain ⟨L, hL⟩ := LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq
    F (AlgebraicClosure F) Sbar hbar
  let N : OpenNormalSubgroup Gal(AlgebraicClosure F/F) :=
    { toOpenSubgroup := ⟨L.toIntermediateField.fixingSubgroup,
        L.toIntermediateField.fixingSubgroup_isOpen⟩
      isNormal' := (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance }
  refine ⟨⟨⟨N, 1⟩, ∅⟩, fun σ τ he => ?_⟩
  have hm : σ⁻¹ * τ ∈ L.toIntermediateField.fixingSubgroup :=
    (QuotientGroup.eq (s := (N : Subgroup Gal(AlgebraicClosure F/F)))).mp he
  apply LinearMap.ext
  intro y
  let ρ := LocalDuality.torusAction F (AlgebraicClosure F) Sbar
  change ρ σ y = ρ τ y
  calc
    _ = ρ σ (ρ (σ⁻¹ * τ) y) := congrArg (ρ σ) (hL _ hm y).symm
    _ = ρ (σ * (σ⁻¹ * τ)) y := by rw [map_mul ρ σ (σ⁻¹ * τ)]; rfl
    _ = _ := by rw [mul_inv_cancel_left]

theorem torus_localizations_iff (hexact : CocharacterExactStatement.{u, u})
    (q : S ⟶ Sbar) (hbar : IsTorus Sbar.toGrp)
    (x : (absoluteSystem ιF).LocalFamily (torusCoefficients (AlgebraicClosure F) q)) :
    (absoluteSystem ιF).sumMap (torusCoefficients (AlgebraicClosure F) q) x = 0 ↔
      ∃ y : TorusPlusTor ιF q,
        (absoluteSystem ιF).localizations (torusCoefficients (AlgebraicClosure F) q) y = x := by
  obtain ⟨i, hi⟩ := exists_splitting_index q hbar
  exact hexact F ιF _ _ i hi x

end Langlands.Endoscopy.Rigid.Global
