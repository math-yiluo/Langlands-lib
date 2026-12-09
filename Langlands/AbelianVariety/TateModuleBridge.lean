import Langlands.AbelianScheme.Tate.PrimeMonodromy
import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AbelianVariety.FiniteField.TateTheoremStatement
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof

/-! # Comparison of the two geometric Tate modules -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsAbelianVariety
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]
variable (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B]
  [IsAbelianVariety A] [IsAbelianVariety B]

/-- Regard an abelian variety as an abelian scheme with its given group law. -/
abbrev toAbelianScheme : AbelianScheme (Spec (.of k)) where
  toCommGroupScheme := commGroupScheme A
  smooth := inferInstance
  proper := inferInstance
  geometricallyConnected := inferInstance

/-- The two Hom groups use the same group-scheme morphisms and addition. -/
def homAbelianSchemeEquiv : Hom A B ≃ₗ[ℤ] (toAbelianScheme A ⟶ toAbelianScheme B) :=
  LinearEquiv.refl ℤ (Hom A B)

variable (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev torsionSection (n : ℕ) :=
  GroupScheme.Tate.toSection (toAbelianScheme A).toGrp (Scheme.specAlgebraicClosure k) n

/-- The Library's torsion-level limit and the package's compatible geometric
points give the same integral Tate module. -/
def tateModuleEquiv :
    AbelianScheme.Tate.PrimeAdic.Integral (toAbelianScheme A) (Scheme.specAlgebraicClosure k) ℓ
      ≃ₗ[ℤ_[ℓ]] tateModule ℓ A where
  toFun x := ⟨fun n => torsionSection A (ℓ ^ n) (x.val n), by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · change (ℓ : ℤ) ^ n • torsionSection A (ℓ ^ n) (x.val n) = 0
      rw [← Nat.cast_pow, natCast_zsmul, ← map_nsmul,
        GroupScheme.Tate.level_nsmul_eq_zero, map_zero]
    · change (ℓ : ℤ) • torsionSection A (ℓ ^ (n + 1)) (x.val (n + 1)) =
        torsionSection A (ℓ ^ n) (x.val n)
      rw [natCast_zsmul, ← GroupScheme.Tate.PrimeAdic.toSection_transition_succ, x.property n]⟩
  invFun x := ⟨fun n => Additive.ofMul
    ⟨(x.val n).toMul, (GroupScheme.Tate.mem_levelGroup _ _ _ _).mpr (by
      have h := x.property.1 n
      rw [← Nat.cast_pow, natCast_zsmul] at h
      simpa only [toMul_nsmul, toMul_zero] using congrArg Additive.toMul h)⟩, by
    intro n
    apply GroupScheme.Tate.toSection_injective
    rw [GroupScheme.Tate.PrimeAdic.toSection_transition_succ]
    change ℓ • x.val (n + 1) = x.val n
    simpa only [natCast_zsmul] using x.property.2 n⟩
  left_inv x := Subtype.ext (funext fun n => GroupScheme.Tate.toSection_injective _ _ _ rfl)
  right_inv x := Subtype.ext (funext fun _ => rfl)
  map_add' x y := Subtype.ext <| funext fun n =>
    map_add (torsionSection A (ℓ ^ n)) (x.val n) (y.val n)
  map_smul' a x := Subtype.ext <| funext fun n => by
    let := GroupScheme.Tate.levelZModModule (toAbelianScheme A).toGrp
      (Scheme.specAlgebraicClosure k) (ℓ ^ n)
    change torsionSection A (ℓ ^ n) (PadicInt.toZModPow n a • x.val n) =
      (a.appr n : ℤ) • torsionSection A (ℓ ^ n) (x.val n)
    rw [← AddCommGroup.tateModule.natCast_appr a n, Nat.cast_smul_eq_nsmul, map_nsmul,
      natCast_zsmul]

/-- The equivalence regards each torsion coordinate as a geometric point of the
abelian variety. -/
theorem tateModuleEquiv_coordinate
    (x : AbelianScheme.Tate.PrimeAdic.Integral (toAbelianScheme A)
      (Scheme.specAlgebraicClosure k) ℓ) (n : ℕ) :
    (tateModuleEquiv A ℓ x).val n =
      GroupScheme.Tate.toSection (toAbelianScheme A).toGrp (Scheme.specAlgebraicClosure k)
        (ℓ ^ n) (AbelianScheme.Tate.PrimeAdic.evaluation _ _ ℓ n x) :=
  rfl

variable {A B}

/-- Maps induced by homomorphisms agree under the Tate-module equivalence. -/
theorem tateModuleEquiv_map (f : Hom A B)
    (x : AbelianScheme.Tate.PrimeAdic.Integral (toAbelianScheme A)
      (Scheme.specAlgebraicClosure k) ℓ) :
    tateModuleEquiv B ℓ
        (AbelianScheme.Tate.PrimeAdic.map (Scheme.specAlgebraicClosure k) ℓ
          (homAbelianSchemeEquiv A B f) x) =
      tateModuleMap (ℓ := ℓ) f.overHom (tateModuleEquiv A ℓ x) := by
  apply Subtype.ext
  funext n
  rfl

/-- The Tate map of a base-field morphism commutes with the Galois action. -/
theorem tateModuleMap_mem_homGal (f : Hom A B) :
    tateModuleMap (ℓ := ℓ) f.overHom ∈ tateModuleHomGal ℓ A B := by
  intro σ x
  apply Subtype.ext
  funext n
  simp only [coe_tateModuleMap_apply, coe_galoisRepresentation_apply,
    geometricPointsAddEquiv_apply, toMul_ofMul, Category.assoc]

section Galois

open Langlands.AlgebraicGeometry.FiniteEtale
open AbelianScheme.Tate.PrimeAdic

local notation "sₖ" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

private def fiberPrecomposition (e : Scheme.specAlgebraicClosure k ⟶
    Scheme.specAlgebraicClosure k) :
    fiberFunctor sₖ (geometricFiberFinite sₖ) ⟶ fiberFunctor sₖ (geometricFiberFinite sₖ) where
  app Y := FintypeCat.homMk (fun x : Fiber sₖ Y => e ≫ x)
  naturality {Y Z} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (Category.assoc e x f.hom).symm

/-- A field automorphism acts on every finite étale fibre by precomposition
with its spectrum map. -/
def galoisToFundamentalGroup :
    Gal(AlgebraicClosure k/k) →* FundamentalGroup sₖ (geometricFiberFinite sₖ) where
  toFun σ := Aut.of
    { hom := fiberPrecomposition (Scheme.specAlgebraicClosureMap σ.toAlgHom)
      inv := fiberPrecomposition (Scheme.specAlgebraicClosureMap σ.symm.toAlgHom)
      hom_inv_id := by
        ext Y x
        change Scheme.specAlgebraicClosure k ⟶ Y.obj at x
        change Scheme.specAlgebraicClosureMap σ.symm.toAlgHom ≫
          Scheme.specAlgebraicClosureMap σ.toAlgHom ≫ x = x
        rw [← Category.assoc, Scheme.specAlgebraicClosureMap_symm_comp_self, Category.id_comp]
      inv_hom_id := by
        ext Y x
        change Scheme.specAlgebraicClosure k ⟶ Y.obj at x
        change Scheme.specAlgebraicClosureMap σ.toAlgHom ≫
          Scheme.specAlgebraicClosureMap σ.symm.toAlgHom ≫ x = x
        rw [← Category.assoc, Scheme.specAlgebraicClosureMap_comp_symm, Category.id_comp] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    ext Y x
    change Scheme.specAlgebraicClosure k ⟶ Y.obj at x
    change Scheme.specAlgebraicClosureMap (AlgHom.id k _) ≫ x = x
    rw [Scheme.specAlgebraicClosureMap_id, Category.id_comp]
  map_mul' σ τ := by
    apply Aut.ext
    apply Iso.ext
    ext Y x
    change Scheme.specAlgebraicClosure k ⟶ Y.obj at x
    change Scheme.specAlgebraicClosureMap (σ.toAlgHom.comp τ.toAlgHom) ≫ x =
      Scheme.specAlgebraicClosureMap σ.toAlgHom ≫ Scheme.specAlgebraicClosureMap τ.toAlgHom ≫ x
    rw [Scheme.specAlgebraicClosureMap_comp, Category.assoc]

/-- The component of the natural automorphism on an actual geometric fibre. -/
theorem galoisToFundamentalGroup_apply (σ : Gal(AlgebraicClosure k/k))
    (Y : Cover (Spec (.of k))) (x : Fiber sₖ Y) :
    (galoisToFundamentalGroup σ).asIso.hom.app Y x =
      Scheme.specAlgebraicClosureMap σ.toAlgHom ≫ x :=
  rfl

variable (A)

/-- The Library's geometric monodromy restricted along the field Galois action. -/
def abelianSchemeGaloisRepresentation (hℓ : (ℓ : k) ≠ 0) :
    Gal(AlgebraicClosure k/k) →*
      (IntegralAt (toAbelianScheme A) ℓ sₖ ≃ₗ[ℤ_[ℓ]] IntegralAt (toAbelianScheme A) ℓ sₖ) :=
  (monodromyRepresentation sₖ (geometricFiberFinite sₖ) AbelianScheme.torsionFiniteEtale
    (toAbelianScheme A) ℓ (primePower_isUnit ℓ (by
      simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (.of k)).inv.hom))).comp
        galoisToFundamentalGroup

set_option backward.isDefEq.respectTransparency false in
/-- The Tate-module equivalence intertwines Library monodromy and the package
Galois representation. -/
theorem tateModuleEquiv_galois (hℓ : (ℓ : k) ≠ 0) (σ : Gal(AlgebraicClosure k/k))
    (x : IntegralAt (toAbelianScheme A) ℓ sₖ) :
    tateModuleEquiv A ℓ (abelianSchemeGaloisRepresentation A ℓ hℓ σ x) =
      galoisRepresentation ℓ A σ (tateModuleEquiv A ℓ x) := by
  apply Subtype.ext
  funext n
  rw [coe_galoisRepresentation_apply, geometricPointsAddEquiv_apply,
    tateModuleEquiv_coordinate, tateModuleEquiv_coordinate]
  let sec := GroupScheme.Tate.toSection (toAbelianScheme A).toGrp (Over.mk sₖ) (ℓ ^ n)
  change sec (evaluation _ (Over.mk sₖ) ℓ n
    (monodromy _ _ _ _ _ _ (galoisToFundamentalGroup σ) x)) =
      Additive.ofMul (Scheme.specAlgebraicClosureMap σ.toAlgHom ≫
        (sec (evaluation _ (Over.mk sₖ) ℓ n x)).toMul)
  rw [monodromy_apply, evaluation_monodromyMap]
  generalize evaluation (toAbelianScheme A) (Over.mk sₖ) ℓ n x = z
  obtain ⟨y, rfl⟩ :=
    (AbelianScheme.Tate.kernelLevelEquiv (toAbelianScheme A) (Over.mk sₖ) (ℓ ^ n)).surjective z
  rw [AbelianScheme.Tate.levelMonodromy_kernel, galoisToFundamentalGroup_apply]
  let i := (GroupScheme.kernelι
    (GroupScheme.multiplication (toAbelianScheme A).toGrp (ℓ ^ n))).hom.hom
  let g := Scheme.specAlgebraicClosureMap σ.toAlgHom
  change Additive.ofMul ((g ≫ y.toMul) ≫ i) =
    Additive.ofMul (g ≫ y.toMul ≫ i)
  exact congrArg Additive.ofMul (Category.assoc g y.toMul i)

end Galois

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.tateModuleEquiv_coordinate
#print axioms Langlands.AbelianVariety.tateModuleEquiv_map
#print axioms Langlands.AbelianVariety.tateModuleMap_mem_homGal
#print axioms Langlands.AbelianVariety.galoisToFundamentalGroup_apply
#print axioms Langlands.AbelianVariety.tateModuleEquiv_galois
