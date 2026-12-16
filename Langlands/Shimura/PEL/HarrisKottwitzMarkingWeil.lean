import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

/-! # Naturality of the frame pairing between distinct virtual objects -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.GroupScheme Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open Opposite

open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount

section
variable {O : Type} [CommRing O] [IsDomain O] (L : Type) [Field L] [Algebra O L]
    {V V' N N' : Type} [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V]
    [AddCommGroup V'] [Module O V'] [Module.Free O V'] [Module.Finite O V']
    [AddCommGroup N] [Module O N] [AddCommGroup N'] [Module O N']

/-- Naturality of two integral comparisons persists over the fraction field. -/
theorem extendDualLift_natural [IsFractionRing O L] (e : Module.Dual O V ≃ₗ[O] N)
    (e' : Module.Dual O V' ≃ₗ[O] N') (u : V' →ₗ[O] V) (w : N →ₗ[O] N')
    (h : ∀ l, e' (l.comp u) = w (e l)) (φ : Module.Dual L (L ⊗[O] V)) :
    extendDualLift L e' (φ.comp (u.baseChange L)) = (w.baseChange L) (extendDualLift L e φ) := by
  obtain ⟨a, l, ha⟩ := exists_scaled_dual L φ
  apply (smul_right_injective _ a.ne_zero)
  dsimp only
  rw [← map_smul, ← map_smul, ← map_smul, ← LinearMap.smul_comp, ← ha]
  have hc : (Module.Dual.baseChange L l).comp (u.baseChange L) =
      Module.Dual.baseChange L (l.comp u) := by
    apply (TensorProduct.isBaseChange O V' L).algHom_ext
    intro x
    rfl
  rw [hc, extendDualLift_baseChange, extendDualLift_baseChange, h]
  rfl

end
namespace VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "R" => CommRingCat.of k
local notation "F" => pDivisibleGroupFunctor R p
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "M" => Δ.realization.obj G
local notation "QW" => FractionRing W
variable {B' : AbelianScheme (Spec (CommRingCat.of k))} {Y' : DualWitness B'}
local notation "G'" => B'.pDivisibleGroup p
local notation "Gd'" => (Y'.dual P).pDivisibleGroup p

private theorem torsionMap_eq_kernel {A A' : AbelianScheme (Spec R)} (f : A ⟶ A') (n : ℕ) :
    (torsionMap (groupHom f) (n : ℤ)).hom.hom = Tate.kernelLevelMap (groupHom f) n := by
  apply (cancel_mono (torsionι A'.toGrp (n : ℤ)).hom.hom).mp
  exact (congrArg (fun u => u.hom.hom) (torsionMap_ι (groupHom f) (n : ℤ))).trans
    (Tate.kernelLevelMap_ι (groupHom f) n).symm

private theorem level_eq_kernel (f : B ⟶ B') (m : ℕ) :
    ((F).map f).app m = multiplicationKernelMap f (p ^ m) := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  have h := comp_multiplicationKernelMap f (p ^ m) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  exact (torsionMap_eq_kernel f _).trans h.symm

attribute [local instance] levelFinite levelFlat levelFP
variable (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (i' : (Y'.dual P).pDivisibleGroup p ≅ (B'.pDivisibleGroup p).dual Δ.exactness)

/-- On the towers a morphism of abelian schemes and its dual induce Cartier dual maps. -/
theorem IsWeilDual.natural (hi : IsWeilDual (P := P) B Y Δ i)
    (hi' : IsWeilDual (P := P) B' Y' Δ i') (f : B ⟶ B') :
    (F).map (Y.map P Y' f) ≫ i.hom = i'.hom ≫ PDivisibleGroup.Hom.dual ((F).map f) Δ.exactness := by
  apply PDivisibleGroup.Hom.ext
  intro m
  rw [PDivisibleGroup.Hom.comp_app, PDivisibleGroup.Hom.comp_app, PDivisibleGroup.Hom.dual_app]
  apply Additive.toMul.injective
  apply Grp.hom_ext
  let T := ((Gd').inclusions.obj m).X
  let χ := schemeDualCharacters ((G).inclusions.obj m)
  apply Additive.ofMul.injective
  apply (χ.app (op T)).addCommGroupIsoToAddEquiv.injective
  change χ.hom.app (op T) (Additive.ofMul
      ((((F).map (Y.map P Y' f)).app m).toMul.hom.hom ≫ (i.hom.app m).toMul.hom.hom)) =
    χ.hom.app (op T) (Additive.ofMul
      ((i'.hom.app m).toMul.hom.hom ≫ (schemeDualMap (((F).map f).app m)).toMul.hom.hom))
  have he := hi' m T (𝟙 _)
  rw [Category.id_comp] at he
  have hf := dualTorsionCharacter_dualMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability Y.hasDual Y'.hasDual
    Y.inverseBundle Y.evaluation Y'.inverseBundle Y'.evaluation f (p ^ m) (𝟙 _)
  rw [Category.id_comp] at hf
  dsimp only [χ]
  refine Eq.trans ?_ (schemeDualCharacters_precompose («G» := (G).inclusions.obj m)
    (H := (G').inclusions.obj m) (((F).map f).app m) T (i'.hom.app m).toMul.hom.hom).symm
  rw [hi, he]
  erw [pDivisibleGroupFunctor_map_app_toMul, torsionMap_eq_kernel, level_eq_kernel]
  exact hf

/-- Integral functionals lift naturally to the Dieudonné module of the dual. -/
theorem weilDualLift_natural (hi : IsWeilDual (P := P) B Y Δ i)
    (hi' : IsWeilDual (P := P) B' Y' Δ i') (f : B ⟶ B') :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ l : Module.Dual W (M).X,
      weilDualLift (P := P) (B := B') (Y := Y') (Δ := Δ) i' (l.comp (Δ.realization.mapHom G G' ((F).map f)).val) =
        (Δ.realization.mapHom Gd' Gd ((F).map (Y.map P Y' f))).val (weilDualLift i l) := by
  let := Δ.charP
  let := Δ.perfect
  intro l
  have h := congrArg (fun u => (Δ.realization.mapHom Gd' ((G).dual Δ.exactness) u).val)
    (IsWeilDual.natural i i' hi hi' f)
  erw [Δ.realization.map_comp, Δ.realization.map_comp] at h
  have hn := Δ.natural G G' ((F).map f) ((Δ.dual G).symm l)
  rw [LinearEquiv.apply_symm_apply] at hn
  have he := (Δ.dual G').symm_apply_eq.mpr hn.symm
  exact (congrArg (Δ.realization.mapHom Gd' ((G').dual Δ.exactness) i'.hom).val he).trans <|
    DFunLike.congr_fun h.symm ((Δ.dual G).symm l)


/-- Naturality of the rational Weil lift for an arbitrary rational morphism. -/
theorem weilDualLift_rational_natural (hi : IsWeilDual (P := P) B Y Δ i)
    (hi' : IsWeilDual (P := P) B' Y' Δ i') (f : Hom0 B B') :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW (M).RationalSpace,
      extendDualLift QW (weilDualLift (P := P) (B := B') (Y := Y') (Δ := Δ) i') (φ.comp (Δ.pull p k B B' f)) =
        Δ.pull p k (Y'.dual P) (Y.dual P) (Y.rationalMap P Y' f)
          (extendDualLift QW (weilDualLift i) φ) := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [Δ.pull_add, map_add, Δ.pull_add, LinearMap.comp_add, map_add, hx, hy,
      LinearMap.add_apply]
  | tmul q f =>
    have hq : q ⊗ₜ[ℤ] f = q • homToHom0 f := by
      rw [homToHom0_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, Δ.pull_smul, Δ.pull_smul, LinearMap.comp_smul, map_smul,
      LinearMap.smul_apply, DualWitness.rationalMap_ofHom, Δ.pull_ofHom, Δ.pull_ofHom]
    exact congrArg (fun z => (q : QW) • z) (extendDualLift_natural QW (weilDualLift i) (weilDualLift (P := P) (B := B') (Y := Y') (Δ := Δ) i')
      (Δ.realization.mapHom G G' ((F).map f)).val
      (Δ.realization.mapHom Gd' Gd ((F).map (Y.map P Y' f))).val
      (weilDualLift_natural i i' hi hi' f) φ)

/-- The frame pairing for a pullback is obtained by applying the induced
map on the dual isocrystal in both arguments. -/
theorem frameOperator_pullback (hi : IsWeilDual (P := P) B Y Δ i)
    (hi' : IsWeilDual (P := P) B' Y' Δ i') (f : Hom0 B B') (μ : Hom0 B' (Y'.dual P)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW (M).RationalSpace,
      frameOperator i (Y.rationalPullback P Y' f μ) φ =
        Δ.pull p k B B' f (frameOperator (P := P) (B := B') (Y := Y') (Δ := Δ) i' μ (φ.comp (Δ.pull p k B B' f))) := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  unfold frameOperator DualWitness.rationalPullback
  rw [Δ.pull_comp, Δ.pull_comp]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, weilDualLift_rational_natural i i' hi hi']

/-- Contravariant isomorphism on rational Dieudonné spaces, with inverse
given by the pullback along the inverse rational morphism. -/
def pullEquiv (Δ : VirtualDieudonne p k) (e : Rationalization.of B ≅ Rationalization.of B') :=
  letI := Δ.charP
  letI := Δ.perfect
  (Δ.realization.rationalIso («G» := B.pDivisibleGroup p) (H := B'.pDivisibleGroup p)
    ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).mapIso e)).toLinearEquiv

/-- After moving a functional back by the inverse isomorphism the pairing
operator of a pulled-back form is the pullback of the old operator. -/
theorem pullEquiv_frameOperator (hi : IsWeilDual (P := P) B Y Δ i)
    (hi' : IsWeilDual (P := P) B' Y' Δ i') (e : Rationalization.of B ≅ Rationalization.of B')
    (μ : Hom0 B' (Y'.dual P)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW (Δ.realization.obj G').RationalSpace,
      (pullEquiv Δ e).symm (frameOperator i (Y.rationalPullback P Y' e.hom μ)
        ((pullEquiv Δ e).symm.dualMap φ)) = frameOperator i' μ φ := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  rw [frameOperator_pullback i i' hi hi']
  have h : ((pullEquiv Δ e).symm.dualMap φ).comp (Δ.pull p k B B' e.hom) = φ := by
    apply LinearMap.ext
    intro x
    change φ ((pullEquiv Δ e).symm (pullEquiv Δ e x)) = φ x
    rw [LinearEquiv.symm_apply_apply]
  rw [h]
  exact (pullEquiv Δ e).symm_apply_apply _

end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
