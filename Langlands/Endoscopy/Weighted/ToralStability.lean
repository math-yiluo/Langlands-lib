import Langlands.Endoscopy.Weighted.ToralJet
import Langlands.Endoscopy.Weighted.ToralDescent

/-! # Uniform stability of integral conjugates in a commuting linear family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open Nonstandard ValuativeRel CommutingPerturbation PrimeDescent LocalModel
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {D : BasedDatum}

local notation "Ω" => SeparableClosure F

section Auxiliary
variable {K R H : Type u} [Field K] [Field R] [Field H]
    [Algebra F K] [Algebra F R] [Algebra F H]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem commute_aux [LocallyOfFiniteType G.X.hom] (a : K →ₐ[F] H) (b : R →ₐ[F] H)
    {y y' : Additive (lieKernel G K)} {z z' : Additive (lieKernel G R)}
    (h : lieKernelMapLinear G a y = lieKernelMapLinear G b z)
    (h' : lieKernelMapLinear G a y' = lieKernelMapLinear G b z')
    (hc : ⁅z,z'⁆ = 0) : ⁅y,y'⁆ = 0 := by
  have he : lieKernelMapLinear G a ⁅y,y'⁆ = 0 := by
    rw [lieKernelMapLinear_lie, h, h', ← lieKernelMapLinear_lie, hc, map_zero]
  let c := finiteCoordinates G
  have hn : c.equiv (CommAlgCat.of F H) (lieKernelMapLinear G a ⁅y,y'⁆) =
      fun i => a (c.equiv (CommAlgCat.of F K) ⁅y,y'⁆ i) :=
    c.naturality (CommAlgCat.ofHom a) _
  rw [he, map_zero] at hn
  apply (c.equiv (CommAlgCat.of F K)).injective
  rw [map_zero]
  funext i
  exact (map_eq_zero_iff a a.injective).mp (congrFun hn.symm i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scaled_aux {V W : Type u} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (x y : V) {s : F} (hs : s ≠ 0) :
    e x + algebraMap F K s • e (algebraMap F K s⁻¹ • (y - x)) = e y := by
  rw [← LinearEquiv.map_smul, ← LinearEquiv.map_add, smul_smul, ← map_mul,
    mul_inv_cancel₀ hs, map_one, one_smul]
  congr 1
  abel

end Auxiliary

namespace PrimeDescent.UnramifiedStage

variable (P : UnramifiedStage F)
    [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]

local notation "L" => SeparableClosure P.K

/-- The vector over the finite stage and the geometric vector over the
lower closure agree in the upper closure. -/
def RealizesVector (y : Additive (lieKernel G P.K)) (z : Additive (lieKernel G Ω)) : Prop :=
  lieKernelMapLinear G (IsScalarTower.toAlgHom F P.K L) y =
    lieKernelMapLinear G P.closureEquiv.toAlgHom z

theorem realizesVector_base (x : RationalLie.Space G) :
    P.RealizesVector (lieKernelMapLinear G (Algebra.ofId F P.K) x)
      (lieKernelMapLinear G (Algebra.ofId F Ω) x) :=
  (lieKernelMapLinear_base G _ x).trans (lieKernelMapLinear_base G _ x).symm

namespace RealizesVector
variable {P} {y y' : Additive (lieKernel G P.K)} {z z' : Additive (lieKernel G (SeparableClosure F))}

theorem sub (h : P.RealizesVector y z) (h' : P.RealizesVector y' z') :
    P.RealizesVector (y - y') (z - z') := by
  unfold RealizesVector at *
  rw [map_sub, map_sub, h, h']

theorem smul (h : P.RealizesVector y z) (r : F) :
    P.RealizesVector (algebraMap F P.K r • y) (algebraMap F Ω r • z) := by
  let a := IsScalarTower.toAlgHom F P.K L
  let b := P.closureEquiv.toAlgHom
  have he : a.toRingHom (algebraMap F P.K r) = b.toRingHom (algebraMap F Ω r) :=
    (a.commutes r).trans (b.commutes r).symm
  exact (map_smulₛₗ (lieKernelMapLinear G a) _ y).trans
    ((congrArg₂ (· • ·) he h).trans (map_smulₛₗ (lieKernelMapLinear G b) _ z).symm)

theorem target (h : P.RealizesVector y z)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] (i : G ⟶ H) :
    P.RealizesVector (targetMapLinear i P.K y) (targetMapLinear i Ω z) := by
  exact (congrArg Additive.ofMul
    (lieKernelMap_target i (IsScalarTower.toAlgHom F P.K L) y.toMul)).trans
    ((congrArg (targetMapLinear i L) h).trans
      (congrArg Additive.ofMul (lieKernelMap_target i P.closureEquiv.toAlgHom z.toMul)).symm)

theorem commute [LocallyOfFiniteType G.X.hom] (h : P.RealizesVector y z)
    (h' : P.RealizesVector y' z') (hc : ⁅z,z'⁆ = 0) : ⁅y,y'⁆ = 0 :=
  commute_aux (G := G) (IsScalarTower.toAlgHom F P.K L) P.closureEquiv.toAlgHom h h' hc

end RealizesVector

variable [Algebra ↥𝒪[F] ↥𝒪[P.K]] [Algebra ↥𝒪[F] P.K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[P.K] P.K] [IsScalarTower ↥𝒪[F] F P.K]
    (B : IntegralModel ↥𝒪[F] F G) (x : RationalLie.Space G)

attribute [local instance] modelAffine
local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (Spec.algebraMap F P.K)) G
local notation "κ" => kernelBaseChangeLinearEquiv F P.K G P.K

/-- Equality of integral loci on all upper rational conjugates. -/
def SameIntegralLocus (y : Additive (lieKernel G P.K)) : Prop :=
  ∀ g : rationalPoints (GK),
    (g • rationalExtension P.K G x ∈ RationalLie.lattice (B.baseChange ↥𝒪[P.K] P.K) ↔
      g • (κ).symm y ∈ RationalLie.lattice (B.baseChange ↥𝒪[P.K] P.K))

variable [LocallyOfFiniteType G.X.hom]

theorem sameIntegralLocus_of_scaled {s : F} (hs : s ≠ 0) (h : StableLatticeAt B x P.K s)
    (y : Additive (lieKernel G P.K))
    (hc : ⁅lieKernelMapLinear G (Algebra.ofId F P.K) x,y⁆ = 0)
    (hw : (κ).symm (algebraMap F P.K s⁻¹ • (y - lieKernelMapLinear G (Algebra.ofId F P.K) x))
      ∈ RationalLie.lattice (B.baseChange ↥𝒪[P.K] P.K)) :
    P.SameIntegralLocus B x y := by
  let t := lieKernelMapLinear G (Algebra.ofId F P.K) x
  let w := (κ).symm (algebraMap F P.K s⁻¹ • (y - t))
  have hb : ⁅rationalExtension P.K G x,w⁆ = 0 := by
    apply (κ).injective
    change (κ) ⁅(κ).symm t,(κ).symm _⁆ = _
    rw [kernelBaseChangeLinearEquiv_lie, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_zero, lie_smul, lie_sub, lie_self, show ⁅t,y⁆ = 0 from hc,
      sub_zero, smul_zero]
  have he : rationalExtension P.K G x + algebraMap F P.K s • w = (κ).symm y :=
    scaled_aux (κ).symm t y hs
  intro g
  rw [← he]
  exact h w hw hb g

end PrimeDescent.UnramifiedStage

namespace LocalModel
variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

attribute [local instance] modelAffine

/-- A single precision works for all finite unramified stages and all
rational conjugators in a commuting linear family through a toral point. -/
theorem toral_stability (B : IntegralModel ↥𝒪[F] F G) (hB : B.IsSmooth)
    (x : RationalLie.Space G) (hx : ToralCentralizer G x.toMul)
    (f : ToralPoint D Ω →ₗ[Ω] Additive (lieKernel G Ω)) (X : ToralPoint D Ω)
    (hX : f X = lieKernelMapLinear G (Algebra.ofId F Ω) x)
    (hc : ∀ Z, ⁅f X,f Z⁆ = 0) :
    ∃ N : ℕ, ∀ (P : UnramifiedStage F) [Algebra F (SeparableClosure P.K)]
      [IsScalarTower F P.K (SeparableClosure P.K)]
      [Algebra ↥𝒪[F] ↥𝒪[P.K]] [Algebra ↥𝒪[F] P.K]
      [IsScalarTower ↥𝒪[F] ↥𝒪[P.K] P.K] [IsScalarTower ↥𝒪[F] F P.K],
      ∀ Z : ToralPoint D Ω, ToralJet F N (Z - X) → ∀ y : Additive (lieKernel G P.K),
        P.RealizesVector y (f Z) → P.SameIntegralLocus B x y := by
  have hπ : LocalField.uniformizer F <ᵥ 1 := by
    rw [← FML.ord_lt_ord_iff, LocalField.ord_uniformizer, FML.ord_one]
    exact zero_lt_one
  obtain ⟨n, hn⟩ := uniform_lattice_pow B x hB hx hπ
  let s := LocalField.uniformizer F ^ n
  have hs : s ≠ 0 := pow_ne_zero _ (LocalField.uniformizer_ne_zero F)
  obtain ⟨N, hN⟩ := toral_lattice_bound B hB (algebraMap F Ω s⁻¹ • f)
  refine ⟨N, ?_⟩
  intro P _ _ _ _ _ _ Z hZ y hy
  have hb : P.RealizesVector (lieKernelMapLinear G (Algebra.ofId F P.K) x) (f X) := by
    rw [hX]
    exact P.realizesVector_base x
  apply P.sameIntegralLocus_of_scaled B x hs (hn n le_rfl P.K) y (hb.commute hy (hc Z))
  apply hN P (Z - X) hZ
  rw [LinearMap.smul_apply, map_sub]
  exact (hy.sub hb).smul s⁻¹

end LocalModel
end Langlands.Endoscopy.Weighted
