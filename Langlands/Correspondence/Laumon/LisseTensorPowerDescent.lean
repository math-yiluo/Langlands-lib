import Langlands.Sheaf.LisseTensorMonodromy
import Langlands.Correspondence.Laumon.WeilRealizationEulerCharacteristic
import Langlands.Correspondence.Laumon.WeilRealizationTensor
import Langlands.Correspondence.Laumon.NativeCondensedWeilTensorCanonical
import Langlands.Correspondence.Laumon.GeometricFiberWeilTensor
import WeilConjectures.WeilSheaf.SmoothPurityDescentUnit
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationSections
import WeilConjectures.WeilSheaf.TensorPower

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ProEtale MonoidalCategory
open CategoryTheory.Endofunctor
open scoped TensorProduct AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.ProEtale

variable {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}}

/-- The arithmetic tensor powers of a lisse sheaf, with the unit in power zero. -/
def lisseTensorPower (L : LisseSheaf ℓ Y) : ℕ → LisseSheaf ℓ Y
  | 0 => LisseSheaf.unit ℓ
  | n + 1 => lisseTensor (lisseTensorPower L n) L

variable {Ω : Type u} [Field Ω] (s : Spec (.of (AlgebraicClosure Ω)) ⟶ Y)

/-- At a point where `L` is a line, every arithmetic tensor power is a line. -/
def lisseTensorPowerStalkEquiv (L : LisseSheaf ℓ Y)
    (e : LisseMonodromy.StalkSpace s L ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ) :
    ∀ n : ℕ, LisseMonodromy.StalkSpace s (lisseTensorPower L n) ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ
  | 0 => (Module.nonempty_linearEquiv_of_finrank_eq_one
      (finrank_globalSections_upperStar_adicConstantSheaf (l := ℓ) s)).some.symm
  | n + 1 => (lisseTensorStalkEquiv s (lisseTensorPower L n) L).symm.trans
      ((TensorProduct.congr (lisseTensorPowerStalkEquiv L e n) e).trans
        (TensorProduct.lid (PadicAlgCl ℓ) (PadicAlgCl ℓ)))

/-- If `g` acts by the scalar `a`, it acts by `a ^ n` on the `n`th tensor power. -/
theorem lisseTensorPower_rep_scalar (M : LisseMonodromy ℓ Y Ω) (L : LisseSheaf ℓ Y)
    (g : Aut (Scheme.FiniteEtale.fiber s)) (a : PadicAlgCl ℓ)
    (ha : ∀ v, M.rep s L g v = a • v) : ∀ (n : ℕ) v,
      M.rep s (lisseTensorPower L n) g v = a ^ n • v := by
  intro n
  induction n with
  | zero =>
    intro v
    rw [pow_zero, one_smul]
    exact M.rep_unit s g v
  | succ n ih =>
    intro v
    obtain ⟨z, rfl⟩ := (lisseTensorStalkMap_bijective s (lisseTensorPower L n) L).surjective v
    change M.rep s (lisseTensor (lisseTensorPower L n) L) g _ = _
    rw [lisseTensorStalkMap_rep]
    refine Eq.trans ?_ ((lisseTensorStalkMap s (lisseTensorPower L n) L).map_smul (a ^ (n + 1)) z)
    apply congrArg (lisseTensorStalkMap s (lisseTensorPower L n) L)
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [Representation.tprod_apply, TensorProduct.map_tmul, ih, ha,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, pow_succ']
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- A power whose scalar character is trivial is isomorphic to the unit when monodromy
at the chosen point is an equivalence. -/
theorem lisseTensorPower_iso_unit_of_scalar (M : LisseMonodromy ℓ Y Ω) (hM : M.IsEquivalenceAt s)
    (L : LisseSheaf ℓ Y) (e : LisseMonodromy.StalkSpace s L ≃ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ)
    (a : Aut (Scheme.FiniteEtale.fiber s) → PadicAlgCl ℓ) (ha : ∀ g v, M.rep s L g v = a g • v)
    (n : ℕ) (hn : ∀ g, a g ^ n = 1) : Nonempty (lisseTensorPower L n ≅ LisseSheaf.unit ℓ) := by
  apply hM.nonempty_iso_of_stalkEquiv ((lisseTensorPowerStalkEquiv s L e n).trans
    (lisseTensorPowerStalkEquiv s L e 0).symm)
  intro g v
  rw [lisseTensorPower_rep_scalar s M L g (a g) (ha g), hn, one_smul]
  exact (M.rep_unit s g _).symm

end AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "π" => (Y ↘ Spec (CommRingCat.of k))
local notation "Ψ" => ProEtaleWeilSheaf.toCondensed k ℓ Y
local notation "D" => CondensedRing.geometricFiberWeilLowerStar Λ π
local notation "Φ" => Equivalence.functor (adicSheafEquivCondensedMod ℓ Y)
local notation "Q" => CondensedRing.lowerStar Λ (Iso.inv (Aut.asIso (Scheme.Hom.geometricGaloisFrobenius π)))

/-- Weil realization of an arithmetic lisse sheaf on the finite-field model. -/
abbrev lisseWeilSheaf (L : LisseSheaf ℓ Y) : WeilSheaf k ℓ Y :=
  WeilSheaf.geometricFiberPullback L.property

/-- Descent of the arithmetic tensor product agrees with the tensor product of its Weil
sheaves, including their Frobenius structures. -/
def lisseWeilSheafTensorIso (G L : LisseSheaf ℓ Y) :
    lisseWeilSheaf (k := k) (lisseTensor G L) ≅
      (lisseWeilSheaf L).tensorObj (lisseWeilSheaf G) (WeilSheaf.isLisse_geometricFiberPullback _) := by
  letI := CondensedRing.geometricGaloisFrobeniusLowerStarMonoidal Λ π
  let cmp := ProEtaleWeilSheaf.geometricFiberPullbackCompToCondensedIso k ℓ Y
  let T := IsoAlgebra.tensorWith Q ((Ψ).obj (lisseWeilSheaf (k := k) L).obj).str
  apply ObjectProperty.isoMk _
  refine (Ψ).preimageIso ?_ ≪≫ (ProEtaleWeilSheaf.tensorIhomDualFunctorIso
    (lisseWeilSheaf L) (WeilSheaf.isLisse_geometricFiberPullback _)).app (lisseWeilSheaf G).obj
  exact cmp.app _ ≪≫ (D).mapIso ((Φ).mapIso ((Mod.relativeTensorRightIso L.obj).app G.obj) ≪≫
      (adicSheafEquivCondensedModTensorIso ℓ Y G.obj L.obj).symm) ≪≫
    (CondensedRing.tensorRightCompGeometricFiberWeilLowerStarIso Λ π ((Φ).obj L.obj)).app
      ((Φ).obj G.obj) ≪≫
    (IsoAlgebra.tensorWithIsoOfIso Q (cmp.app L.obj).symm).app ((D).obj ((Φ).obj G.obj)) ≪≫
    T.mapIso (cmp.app G.obj).symm ≪≫
    ((ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso k ℓ Y (lisseWeilSheaf L).obj).app
      (lisseWeilSheaf G).obj).symm

/-- The arithmetic tensor powers descend to the Weil tensor powers. -/
def lisseWeilSheafTensorPowerIso (L : LisseSheaf ℓ Y) : ∀ n : ℕ,
    lisseWeilSheaf (k := k) (lisseTensorPower L n) ≅ (lisseWeilSheaf L).tensorPow
      (WeilSheaf.isLisse_geometricFiberPullback _) n
  | 0 => ObjectProperty.isoMk _ (ProEtaleWeilSheaf.geometricFiberPullbackUnitIso k ℓ Y)
  | n + 1 => lisseWeilSheafTensorIso (lisseTensorPower L n) L ≪≫
      ObjectProperty.isoMk _ ((ProEtaleWeilSheaf.ihomFunctor k ℓ Y
        ((lisseWeilSheaf L).dual (WeilSheaf.isLisse_geometricFiberPullback _)).obj).mapIso
          ((WeilSheaf.objectProperty k ℓ Y).ι.mapIso (lisseWeilSheafTensorPowerIso L n)))

/-- Isomorphic arithmetic lisse sheaves give isomorphic Weil sheaves. -/
def lisseWeilSheafIsoOfIso {G L : LisseSheaf ℓ Y} (e : G ≅ L) :
    lisseWeilSheaf (k := k) G ≅ lisseWeilSheaf L :=
  ObjectProperty.isoMk _ ((ProEtaleWeilSheaf.geometricFiberPullback k ℓ Y).mapIso
    ((ObjectProperty.ι _).mapIso e))

variable (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] [CompactSpace Z.left] [QuasiSeparatedSpace Z.left]

/-- The native descent of a lisse sheaf in degree zero agrees with its geometric-fibre
Weil sheaf in degree zero. -/
def lisseWeilSheafComplexIso [Fintype k] (L : LisseSheaf ℓ Z.left) :
    (weilRealization k ℓ Z).obj (lisseComplex ℓ Z.left L) ≅
      WeilSheaf.toComplex.obj (lisseWeilSheaf (k := k) L) := by
  letI : IsSeparated (Z.left ↘ Spec (.of k)) := ‹IsSeparated Z.hom›
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Z.hom›
  letI : QuasiCompact (Z.left ↘ Spec (.of k)) := ‹QuasiCompact Z.hom›
  exact WeilComplex.finiteBaseNativeDescentShiftedSheafIso (lisseComplex ℓ Z.left L)
      (lisseWeilSheaf L) _ ((ProEtaleWeilSheaf.geometricFiberPullbackCompToCondensedIso k ℓ
        Z.left).app L.obj) 0 ((shiftFunctorZero _ ℤ).app _).symm ≪≫
    (shiftFunctorZero _ ℤ).app _

end Langlands.Henniart.Laumon
