import Langlands.Endoscopy.Weighted.PinningCoverExtension
import Langlands.Endoscopy.Weighted.ShiftedTwistedTorus
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapConstruction
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Mathlib.Algebra.Category.Grp.Injective

/-! # A Levi and its preimage in the ambient derived cover -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Principal GeometricIntegralForms LatticeExponential groupCohomology
open scoped _root_.CategoryTheory.MonObj
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] {M G : GroupScheme (Spec (CommRingCat.of F))}
  {a : AlgebraicFundamentalGroup.Choice F M} {b : AlgebraicFundamentalGroup.Choice F G}
  {f : M ⟶ G}

/-- Two choices of derived covers using the same maximal torus via `i`. -/
structure LeviPinningSquare (a : AlgebraicFundamentalGroup.Choice F M)
    (b : AlgebraicFundamentalGroup.Choice F G) (f : M ⟶ G) where
  i : a.torus ≅ b.torus
  agrees : a.inclusion ≫ f = CommGroupScheme.groupHom i.hom ≫ b.inclusion

namespace LeviPinningSquare
variable (R : LeviPinningSquare a b f)

/-- The lift to the preimage of the subgroup in the ambient cover. -/
def intoPreimage (a : AlgebraicFundamentalGroup.Choice F M)
    (b : AlgebraicFundamentalGroup.Choice F G) (f : M ⟶ G) :
    a.cover ⟶ subgroupIntersection (b.covering ≫ b.derivedInclusion) f :=
  Limits.pullback.lift _ _ (a.coverMap_comp_ambient b f)

theorem intoPreimage_fst : intoPreimage a b f ≫ subgroupIntersectionFst _ _ = a.coverMap b f :=
  Limits.pullback.lift_fst _ _ _

theorem intoPreimage_snd : intoPreimage a b f ≫ subgroupIntersectionSnd _ _ =
    a.covering ≫ a.derivedInclusion := Limits.pullback.lift_snd _ _ _

theorem torus_condition : (a.scInclusion ≫ a.coverMap b f) ≫ (b.covering ≫ b.derivedInclusion) =
    (CommGroupScheme.groupHom a.scToTorus ≫ CommGroupScheme.groupHom R.i.hom) ≫ b.inclusion := by
  have e : a.scInclusion ≫ (a.covering ≫ a.derivedInclusion) =
      CommGroupScheme.groupHom a.scToTorus ≫ a.inclusion := subgroupIntersection_condition _ _
  rw [Category.assoc,a.coverMap_comp_ambient,← Category.assoc,e,Category.assoc,R.agrees,Category.assoc]

def torus : a.scTorus ⟶ b.scTorus := Additive.ofMul (Limits.pullback.lift _ _ R.torus_condition)

theorem torus_fst : CommGroupScheme.groupHom R.torus ≫ b.scInclusion =
    a.scInclusion ≫ a.coverMap b f := Limits.pullback.lift_fst _ _ R.torus_condition

theorem torus_snd : R.torus ≫ b.scToTorus = a.scToTorus ≫ R.i.hom :=
  congrArg Additive.ofMul (Limits.pullback.lift_snd _ _ R.torus_condition)

variable (K : Type) [Field K] [Algebra F K]

theorem lattice_injective : Function.Injective (post F K R.torus) := by
  intro x y he
  have h := congrArg (post F K b.scToTorus) he
  rw [post_comp,post_comp,R.torus_snd] at h
  have e := congrArg (post F K R.i.inv) h
  rw [post_comp,post_comp,Category.assoc,R.i.hom_inv_id,Category.comp_id] at e
  exact a.corootMap_injective K e

private theorem restrict_surjective {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] {g : X →+ Y} (hg : Function.Injective g) : Function.Surjective (dualMap g) := by
  intro v
  obtain ⟨x,rfl⟩ := exp_surjective X v
  obtain ⟨y,hy⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom g hg x.toAdd
  refine ⟨LatticeExponential.exp Y (Multiplicative.ofAdd y),?_⟩
  rw [← exp_map]
  exact congrArg (LatticeExponential.exp X) (congrArg Multiplicative.ofAdd hy)

variable {V : CommGroupScheme (Spec (CommRingCat.of F))} (d : b.torus ⟶ V)

theorem square : (a.scToTorus ≫ R.i.hom ≫ d) ≫ 𝟙 V = R.torus ≫ (b.scToTorus ≫ d) := by
  rw [Category.comp_id,← Category.assoc R.torus,R.torus_snd,Category.assoc]

def geometric := GeometricIntegralForms.pointMap K (R.square d)

theorem geometric_same (x : Points F K V) : (R.geometric K d).f₁ x = x := by
  change x ≫ 𝟙 _ = x
  rw [Category.comp_id]

variable {W N : Type} [Group W] [TopologicalSpace W] [CommGroup N] [MulDistribMulAction W N]
  (π : W →* (K ≃ₐ[F] K))

def dual := (latticeMap π (R.square d)).dual (reg := continuousDual) (reg' := continuousDual)
  (continuousDual_map _)

theorem dual_same (x : Dual (Lattice F K V)) : (R.dual K d π).f₀ x = x := by
  apply MonoidHom.ext
  intro y
  change x (Multiplicative.ofAdd (post F K (𝟙 V) y.toAdd)) = x y
  rw [post_id]; rfl

variable [IsAlgClosure F K]

theorem dual_onto : Function.Surjective (R.dual K d π).f₁ := by
  let : Module.Free ℤ (Lattice F K a.scTorus) :=
    (splitOver K a.scPreimage_isTorus).free_finite_cocharacterLattice.1
  exact restrict_surjective (R.lattice_injective K)

theorem natural (c : Coefficients π N) (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
    (hv : IsTorus V.toGrp) : TorusComplex.Natural (R.geometric K d) (R.dual K d π)
      (pairing c phase _ a.scPreimage_isTorus hv continuousDual)
      (pairing c phase _ b.scPreimage_isTorus hv continuousDual) :=
  pairing_natural c phase a.scPreimage_isTorus hv (R.square d) b.scPreimage_isTorus hv
    (continuousDual_map _)

end LeviPinningSquare
end Langlands.Endoscopy.Weighted
