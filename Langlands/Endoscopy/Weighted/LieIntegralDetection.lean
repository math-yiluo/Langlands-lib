import Langlands.Endoscopy.Weighted.LieIntegralCharacter
import Langlands.Endoscopy.Weighted.LieMatchingDual

/-! # Detecting ramification on the integral ambient torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard ConnectedCentreDatum StableOrbit LieOrbitFactor LieTorusTwist
open LocalDuality ClassFieldTheory.Local Multiplicative Langlands.AlgebraicGeometry.PointTopology
open Ramification.Local Langlands.Ngo
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u i j

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}
  {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type*} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  (C : LieMatchingChart T A d hc) {M : Type*} [AddCommGroup M] (B : LieAmbientRoots A M)
  [ValuativeRel F] [TopologicalSpace F] (O : LocalField.TopologicalData F E)
  (hpin : ∀ g : inertia O F, A.pin g.val = 1) (κ : fixedDual A.original)

namespace LieMatchingChart

theorem inertia_fixes (σ : inertia O F) :
    FixesDualPoint D κ.val ((C.matching O hpin).weylHom σ) := by
  intro y
  change κ.val (ofAdd (((C.matching O hpin).weylHom σ).val.coweightMap y)) = _
  rw [← (C.matching O hpin).original]
  exact κ.property σ.val⁻¹ y

/-- Based inertia on the endoscopic datum in the original cocharacter coordinates. -/
def basedInertia (r : (kappaRootDatum D κ.val).Base) :
    inertia O F →* basedAutomorphisms (kappaRootDatum D κ.val) r :=
  lieBasedAction D κ.val r (C.matching O hpin).weylHom (C.inertia_fixes O hpin κ)

end LieMatchingChart

namespace LieIntegralChart

variable [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [IsSepClosure F K]
  (hu : ∀ (g : inertia O F) m, B.action g.val m = m)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (H : LocalFieldIntegralModel F G) {N : Type u} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group)
  (b : Module.Basis N ℤ M) (hi : IsClosedSubgroup i)
  (he : ∀ (τ : K ≃ₐ[F] K) q, incl O H i B.action b K (τ • q) =
    GaloisPoint.conjugate F K G τ (incl O H i B.action b K q))
  (hT : IsTorus T.toGrp)
  (hχ : d.χ = descendedTate F K T hT (A.dualEquiv T C.split C.ident C.transport K κ))

include hu hχ in
private theorem detect (σ : inertia O F)
    (hr : (C.matching O hpin).weylHom σ ∉ dualRootWeyl D κ.val) :
    ∃ g, character C B O H i b hi he g ≠ 1 := by
  let s := A.dualEquiv T C.split C.ident C.transport K κ
  have hχ' : d.χ = lieTorusCharacter F K T hT s⁻¹ :=
    hχ.trans (lieTorusCharacter_inv T hT s).symm
  have hr' : (C.matching O hpin).weylHom σ ∉ dualRootWeyl D ((C.inertiaData O hpin).dualPoint s) := by
    unfold s
    rw [C.dualPoint O hpin κ]
    exact hr
  obtain ⟨q, hq, t, ht, hn⟩ := (C.ambient B O hpin hu).exists_nontrivial hT C.split s hχ'
    σ.val σ.property _ (DFunLike.congr_fun ((C.matching O hpin).twisted σ)) hr'
  obtain ⟨g, hg, hgq⟩ := (integralPinning O H i b C B hpin hu hi he).integral hq
  let z : integralTorus O H i B.action b K := ⟨g, hg, q, hgq.symm⟩
  have hz : coordinates O H i B.action b K hi z = q := by
    apply incl_injective O H i B.action b hi
    rw [incl_coordinates]
    exact hgq
  refine ⟨z, ?_⟩
  rw [character_eq C B O H i b hi he z t (by rw [hz]; exact ht)]
  exact hn

include hpin hu hχ in
/-- Detect a diagram inertia obstruction on an actual integral torus element. -/
theorem exists_ne_one (σ : inertia O F)
    (hr : ∀ w : D.datum.weylGroup, (∀ y, A.original σ.val⁻¹ y = w.val.coweightMap y) →
      w ∉ dualRootWeyl D κ.val) :
    ∃ g, character C B O H i b hi he g ≠ 1 := by
  apply detect C B O hpin κ hu H i b hi he hT hχ σ
  exact hr _ ((C.matching O hpin).original σ)

include hu hχ in
/-- Nontrivial based inertia forces a nontrivial character of the integral torus. -/
theorem character_ne_one (r : (kappaRootDatum D κ.val).Base)
    (hr : C.basedInertia O hpin κ r ≠ 1) : character C B O H i b hi he ≠ 1 := by
  obtain ⟨σ, hσ⟩ := (lieBasedAction_ne_one_iff D κ.val r (C.matching O hpin).weylHom
    (C.inertia_fixes O hpin κ)).mp hr
  obtain ⟨g, hg⟩ := detect C B O hpin κ hu H i b hi he hT hχ σ hσ
  exact fun h => hg (DFunLike.congr_fun h g)

end LieIntegralChart
end Langlands.Endoscopy.Weighted
