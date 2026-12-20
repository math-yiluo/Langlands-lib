import Langlands.Endoscopy.Weighted.LieAdjointTorus
import Langlands.GroupScheme.AffinePointBaseChangeSmooth

/-! # The ambient torus in an integral model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard StableOrbit Ramification.Local LieLatticePoints LieTorusTwist
open ClassFieldTheory.Local Multiplicative Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u i j

namespace LieIntegralChart

section
variable (E K : Type u) [Field E] [Field K] [Algebra E K] (N : Type u) [Finite N]

/-- Points of the split torus over the geometric field in unit coordinates. -/
def sectionOfUnits : (N → Kˣ) →*
    (splitTorus (Spec (CommRingCat.of E)) N).affinePoints (CommAlgCat.of E K) :=
  (splitTorus.pointsEquiv N (ringTest E K)).symm.toMonoidHom.comp
    (MonoidHom.compLeft (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.toMonoidHom) N)

private def toBase : ringTest E K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of E))) :=
  Over.homMk (baseMap E K) (Category.comp_id _)

private theorem sectionOfUnits_extend (t : N → Eˣ) :
    sectionOfUnits E K N (fun j => Units.map (algebraMap E K).toMonoidHom (t j)) =
      toBase E K ≫ (splitTorus.pointsEquiv N (Over.mk (𝟙 (Spec (CommRingCat.of E))))).symm
        (fun j => Units.map (Scheme.ΓSpecIso (CommRingCat.of E)).inv.hom.toMonoidHom (t j)) := by
  apply (splitTorus.pointsEquiv N (ringTest E K)).injective
  erw [sectionOfUnits, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    splitTorus.pointsEquiv_naturality, MulEquiv.apply_symm_apply]
  funext j
  apply Units.ext
  exact congrArg (fun f => f.hom (t j).val)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap E K)))

end

variable {F E K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  (O : LocalField.TopologicalData F E)
  {G : GroupScheme (Spec (CommRingCat.of F))} (H : LocalFieldIntegralModel F G)
  {N : Type u} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group)

/-- The geometric point map of the generic fibre of a split torus in the model. -/
def generic (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    (N → Kˣ) →* affinePoints G (CommAlgCat.of F K) :=
  (affinePointsBaseChangeMulEquiv F E K G).symm.toMonoidHom.comp
    (((splitTorus (Spec (CommRingCat.of E)) N).affinePointsTarget
      ((lieModelExtension O H).genericSplitTorusHom i) (CommAlgCat.of E K)).comp
        (sectionOfUnits E K N))

theorem generic_extend (t : N → Eˣ) :
    generic O H i K (fun j => Units.map (algebraMap E K).toMonoidHom (t j)) =
      GaloisPoint.relativeExtend F E K G (baseChangeCoeffEquiv F E G
        ((lieModelExtension O H).genericSplitTorusValue i t)) := by
  apply Over.OverMorphism.ext
  rw [generic, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply,
    sectionOfUnits_extend, affinePointsBaseChangeMulEquiv_symm_left]
  let y := (splitTorus.pointsEquiv N (Over.mk (𝟙 (Spec (CommRingCat.of E))))).symm
    (fun j => Units.map (Scheme.ΓSpecIso (CommRingCat.of E)).inv.hom.toMonoidHom (t j))
  let f := (lieModelExtension O H).genericSplitTorusHom i
  let p := Limits.pullback.fst G.X.hom (baseMap F E)
  change ((baseMap E K ≫ y.left) ≫ f.hom.hom.left) ≫ p =
    baseMap E K ≫ (baseChangeCoeffEquiv F E G ((lieModelExtension O H).genericSplitTorusValue i t)).left
  rw [baseChangeCoeffEquiv_left, Category.assoc]
  exact Category.assoc (baseMap E K) (y.left ≫ f.hom.hom.left) p

variable [IsGalois F E] {M : Type*} [AddCommGroup M]
  (ρ : Representation ℤ (E ≃ₐ[F] E) M) (b : Module.Basis N ℤ M)

/-- Include ambient points using the specified character basis. -/
def incl (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    LieLatticePoints (galoisMap F E K) K ρ →* affinePoints G (CommAlgCat.of F K) where
  toFun q := generic O H i K (fun n => coords _ _ ρ q (ofAdd (b n)))
  map_one' := map_one (generic O H i K)
  map_mul' q r := map_mul (generic O H i K) (fun n => coords _ _ ρ q (ofAdd (b n)))
    (fun n => coords _ _ ρ r (ofAdd (b n)))

theorem incl_evaluate (z : unitsRepresentation F E) (m : Module.Dual ℤ M) :
    incl O H i ρ b K (evaluate ρ K z m).toMul =
      GaloisPoint.relativeExtend F E K G (baseChangeCoeffEquiv F E G
        ((lieModelExtension O H).genericSplitTorusValue i
          (fun n => (Additive.toMul (show Additive Eˣ from z)) ^ m (b n)))) := by
  rw [← generic_extend]
  apply congrArg (generic O H i K)
  funext n
  exact (map_zpow (Units.map (algebraMap E K).toMonoidHom)
    (Additive.toMul (show Additive Eˣ from z)) (m (b n))).symm

variable [IsAlgClosed K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}
  {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type*} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  (C : LieMatchingChart T A d hc) (B : LieAmbientRoots A M)
  (hpin : ∀ g : inertia O F, A.pin g.val = 1)
  (hu : ∀ (g : inertia O F) m, B.action g.val m = m)

/-- A closed split torus of the integral model with equivariant generic
coordinates gives an integral pinning. -/
def integralPinning (hi : IsClosedSubgroup i)
    (he : ∀ (τ : K ≃ₐ[F] K) q,
      incl O H i B.action b K (τ • q) = GaloisPoint.conjugate F K G τ (incl O H i B.action b K q)) :
    LieIntegralPinning O T D C.tori (C.inertiaData O hpin) (Module.Dual ℤ M)
      (LieLatticePoints (galoisMap F E K) K B.action) (S ⧸ Subgroup.center S)
      (C.ambient B O hpin hu) H N where
  incl := incl O H i B.action b K
  equivariant := he
  torus := i
  closed := hi
  coords := {
    toFun := fun m n => m (b n)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  evaluation := incl_evaluate O H i B.action b

end LieIntegralChart
end Langlands.Endoscopy.Weighted
