import Langlands.Stabilization.Elliptic.RegularTorusQuotient
import Langlands.Geometry.Building.Kottwitz.CocenterCocharacterExactness
import Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof

/-! # Proof of the torus quotient statement -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The trivial-fibre clause for a fixed fppf quotient by the derived subgroup. -/
def TrivialFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsConnectedReductive G → IsSimplyConnected a.derived →
    ∀ (D : CommGroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ D.toGrp),
      IsAffine D.X.left → IsTorus D.toGrp →
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range a.derivedInclusion) q →
      ∀ c : NumberFieldHasseKernel F G,
        NumberFieldHasseKernel.map q c = NumberFieldHasseKernel.trivial →
        c = NumberFieldHasseKernel.trivial

theorem regularTorusQuotient_of_trivialFibre (h : TrivialFibreStatement) :
    RegularTorusQuotientStatement := by
  intro F _ _ G a hG hsc
  obtain ⟨D, q, hDa, hq, hD, _⟩ := cocenterQuotientExistence F G a.derived
    a.derivedInclusion hG a.isCover.isDerivedSubgroup
  let c : Cocenter F G := ⟨D, q, hD, by simpa only [a.isCover.isDerivedSubgroup.2] using hq⟩
  have hsc' : HasSimplyConnectedDerivedGroup G :=
    ⟨a.derived, a.derivedInclusion, a.isCover.isDerivedSubgroup, hsc⟩
  let E := AlgebraicClosure F
  have hTE : IsSplitTorus (GaloisPointComparison.baseChanged F E a.torus.toGrp) :=
    SplittingAssembly.isSplit_of_isSepClosed_of_prerequisites
      Langlands.CoalgebraDescent.separablyClosedGroupLikeSpanning _
      (IsTorus.baseChange_of_isAlgebraic F E a.torus.toGrp a.isMaximal.1)
  let e := cocenterCocharacterEquiv a hsc' c E hTE
  refine ⟨D, q, Additive.ofMul (a.inclusion ≫ q), hD, hq, rfl, ⟨e, ?_, ?_⟩,
    h a hG hsc D q hDa hD hq⟩
  · intro σ x
    obtain ⟨ν, rfl⟩ := (a.corootImage E).mkQ_surjective x
    change e (a.projection E (cocharacterLattice.galoisRepresentation F E a.torus σ ν)) =
      cocharacterLattice.galoisRepresentation F E D σ (e (a.projection E ν))
    rw [cocenterCocharacterEquiv_projection, cocenterCocharacterEquiv_projection]
    exact (geometricCocharacterMap_galois F E _ σ ν).symm
  · intro x
    exact cocenterCocharacterEquiv_projection a hsc' c E hTE x

/-- The quotient by the simply connected derived subgroup has trivial fibre
over the trivial class on Hasse kernels. -/
theorem trivialFibre : TrivialFibreStatement := by
  intro F _ _ G a hG hsc D q hDa hD hq c hc
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : QuasiCompact q.hom.hom.left := inferInstance
  have hd := a.isCover.isDerivedSubgroup
  have hrep : (SubgroupFunctor.range a.derivedInclusion).IsRepresentedBy a.derivedInclusion :=
    hd.2 ▸ hd.isRepresentedBy
  let : Smooth q.hom.hom.left :=
    hq.smooth_of_smooth_kernel hrep hsc.isSemisimple.isConnectedReductive.smooth
  let : Surjective q.hom.hom.left := hq.2.1
  have hK : IsSimplyConnected (kernel q) :=
    IsSimplyConnected.of_iso (hq.kernelIso hrep).symm hsc
  have hsurj : Surjective (a.inclusion ≫ q).hom.hom.left :=
    hd.surjective_comp_of_surjective_product a.inclusion q
      (derivedMaximalTorusProductSurjectivity F G a.derived a.torus a.derivedInclusion
        a.inclusion hG hd a.isMaximal) hq.2.1
  obtain ⟨⟨ξ, hξ⟩, rfl⟩ := Quotient.exists_rep c
  change NumberFieldHasseKernel.mk ξ hξ = NumberFieldHasseKernel.trivial
  change NumberFieldHasseKernel.map q (NumberFieldHasseKernel.mk ξ hξ) =
    NumberFieldHasseKernel.trivial at hc
  rw [NumberFieldHasseKernel.mk_eq_trivial_iff]
  rw [NumberFieldHasseKernel.map_mk, NumberFieldHasseKernel.mk_eq_trivial_iff] at hc
  exact Cocycle.isTrivial_of_isTrivial_map_torus a.inclusion q a.isMaximal.1 hD hsurj hK
    ξ hξ hc

/-- The torus quotient by the derived subgroup, with its cocharacter
description and trivial fibre on Hasse kernels. -/
theorem regularTorusQuotient : RegularTorusQuotientStatement :=
  regularTorusQuotient_of_trivialFibre trivialFibre

end Langlands.Stabilization.Elliptic
