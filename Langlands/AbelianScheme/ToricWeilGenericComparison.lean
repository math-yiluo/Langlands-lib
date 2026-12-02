import Langlands.AbelianScheme.FiniteWeilPointComparison
import Langlands.AbelianScheme.PoincareMultiplicationComparison
import Langlands.AbelianScheme.Tate.WeilIntegral
import Langlands.GroupScheme.Torus.ToricPairingSpecialization

/-! # The self-product comparison and the finite Weil pairing -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.GroupScheme.ToricPairing

namespace Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback

variable {S : Scheme.{u}}

/-- The torsion equation expressed by multiplication on the scheme. -/
lemma levelPoint_comp_multiplication {G : GroupScheme S} [IsCommMonObj G.X]
    {T : Over S} {n : ℕ} (x : GroupScheme.Tate.Level G T n) :
    x.toMul.val ≫ (GroupScheme.multiplication G (n : ℤ)).hom.hom = 1 := by
  rw [GroupScheme.points_multiplication, zpow_natCast]
  exact (GroupScheme.Tate.mem_levelGroup G T n x.toMul.val).mp x.toMul.property

variable [QuasiSeparatedSpace S] {A : AbelianScheme S}
variable (P : PolarizedFiniteLevel.Prerequisites.{u}) (D : PolarizedFiniteLevel.DualWitness A)
  (lam : A ⟶ D.dual P)

local notation "L" => (dualPointFamily A D.hasDual (groupHom lam).hom.hom).obj.carrier
local notation "T" => Over.mk (𝟙 S)
local notation "f" n:arg => multiplication A (n : ℤ)
local notation "m" n:arg => (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom
local notation "β" => finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability D.hasDual D.inverseBundle D.evaluation

/-- In a frame on the parameter-unit axis, the self-product comparison for a
Poincaré line bundle gives the unit of the finite Weil pairing along the homomorphism. -/
theorem pairingAut_scalar_eq_finiteWeilLevel (n : ℕ) {B : (square A.X).Modules} (i : B ≅ L)
    (F : (pb (unitFirst A.toGrp)).obj B ≅ structureModule A.X.left)
    (C : (pb (mapSecond (m n))).obj B ≅ (pb (mapFirst (m n))).obj B)
    (x y : GroupScheme.Tate.Level A.toGrp T n) :
    structureAutScalar (pairingAut (MonObj.one_comp (m n)) F C y.toMul.val x.toMul.val
      (levelPoint_comp_multiplication y) (levelPoint_comp_multiplication x)) =
      (β n T x (GroupScheme.Tate.levelMap T (groupHom lam) n y)).toMul.val := by
  let v := y.toMul.val
  let w := GroupScheme.Tate.levelMap T (groupHom lam) n y
  let x₀ := GroupScheme.Tate.kernelLift A.toGrp T n x
  let w₀ := GroupScheme.Tate.kernelLift (D.dual P).toGrp T n w
  let p := (homFamilySpaceMap (f n)).app T
  let r := pullback.snd (T : Over S).hom A.X.hom
  let s := (relativeSpace A.X.hom).map v
  have hrs : r ≫ slice v = s := by
    dsimp only [r, s]
    apply pullback.hom_ext
    · rw [Category.assoc, slice, pullback.lift_fst, relativeSpace_map_fst]
      rw [← Category.assoc, ← pullback.condition]
      exact congrArg (fun a => a ≫ v.left) (Category.comp_id (pullback.fst (𝟙 S) A.X.hom))
    · simp [slice, Category.assoc]
  have hsquare : p ≫ r = r ≫ (m n).left := homFamilySpaceMap_snd (f n) T
  let M := (pb (slice v)).obj B
  let wι := w₀ ≫ (torsionι (D.dual P).toGrp (n : ℤ)).hom.hom
  have hw : wι = v ≫ (groupHom lam).hom.hom := GroupScheme.Tate.kernelLift_ι (D.dual P).toGrp T n w
  let e : (pb r).obj M ≅ (dualPointFamily A D.hasDual wι).obj.carrier :=
    compIso r (slice v) s hrs B ≪≫ (pb s).mapIso i ≪≫
      (LineBundle.forget _).mapIso ((RigidifiedLineBundle.forget _).mapIso
        (dualPointFamilyPullbackIso A D.hasDual v (groupHom lam).hom.hom)) ≪≫
      eqToIso (congrArg (fun q => (dualPointFamily A D.hasDual q).obj.carrier) hw.symm)
  let frame := sliceFrame F C v (levelPoint_comp_multiplication y)
  let α₀ := squarePullbackIso (m n).left p r r hsquare M ≪≫ (pb r).mapIso frame ≪≫ pullbackUnitIso r
  let α := (pb p).mapIso e.symm ≪≫ α₀
  let a := familyPoint (𝟙 T) (1 : T ⟶ A.X)
  let b := familyPoint (𝟙 T) (x₀ ≫ (GroupScheme.kernelι (groupHom (f n))).hom.hom)
  have ha : a ≫ r = (ToricPairing.unitPoint A.toGrp).left := pullback.lift_snd _ _ _
  have hb : b ≫ r = x.toMul.val.left := by
    exact (pullback.lift_snd _ _ _).trans
      (congrArg Over.Hom.left (GroupScheme.Tate.kernelLift_ι A.toGrp T n x))
  have h₀ : a ≫ p = b ≫ p := familyPoint_kernel_homFamilySpaceMap (f n) (𝟙 T) x₀
  have h₁ : (a ≫ r) ≫ (m n).left = (b ≫ r) ≫ (m n).left := by
    rw [ha, hb]
    exact congrArg Over.Hom.left ((MonObj.one_comp (m n)).trans (levelPoint_comp_multiplication x).symm)
  rw [finiteWeilLevelBilinearMap_apply, finiteWeilPairing_points]
  change _ = Gm.pointsEquiv S T (finiteWeilValue P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability D.hasDual D.inverseBundle D.evaluation
    n x₀ w₀ ≫ (mu.incl S n).toMul.hom.hom)
  rw [finiteWeilValue_unit_eq_pointComparison P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability A D.hasDual D.inverseBundle D.evaluation
    n x₀ w₀ α, pairingAut_eq_equalComposite_section]
  congr 1
  change _ = equalCompositeUnitAut p a b h₀ ((pb p).mapIso e.symm ≪≫ α₀)
  rw [equalCompositeUnitAut_of_iso, equalCompositeUnitAut_square]
  congr 1
  · exact ha.symm
  · exact hb.symm
  · exact h₁

end Langlands.AbelianScheme
