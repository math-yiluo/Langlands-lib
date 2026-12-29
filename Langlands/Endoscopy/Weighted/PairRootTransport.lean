import Langlands.Endoscopy.Weighted.PairDefectAction
import Langlands.Endoscopy.Weighted.UnramifiedRootLift
import Langlands.Endoscopy.Weighted.FacetHyperspecialRoots
import Langlands.Endoscopy.Weighted.FacetHyperspecialIntegralLift

/-! # Geometric root coordinates under a corrected Galois action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.LocalSplitCell GroupScheme.Lie
open GroupScheme.LinkedRootParametrization GroupScheme.GaloisPointComparison KostantGalois
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 12000

attribute [local instance] RationalPinned.gaAffine

section Split
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {i : p.rootIndex}

/-- A root map with nonvanishing derivative, indexed by its weight. -/
structure RootCoordinate (p : SplitPinning G) (i : p.rootIndex) where
  line : Ga k ⟶ G
  weight : VectorGroup.IsTorusEquivariant p.inclusion line (p.rootDatum.root i)
  nonzero : targetMapLinear line k (gaEpsilon k) ≠ 0

namespace RootCoordinate
variable (X : RootCoordinate p i)

open private PinnedOrbit.exists_smul_of_line from Langlands.Endoscopy.Weighted.FacetHyperspecialRoots

theorem scale {f : Ga k ⟶ G}
    (hf : VectorGroup.IsTorusEquivariant p.inclusion f (p.rootDatum.root i)) :
    ∃ c : k, f = scaleHom c ≫ X.line := by
  obtain ⟨c, hc⟩ := PinnedOrbit.exists_smul_of_line (PinnedOrbit.finrank_rootSpace (p := p) i)
    (LinkedRoots.tangent_mem X.weight) X.nonzero (LinkedRoots.tangent_mem hf)
  have hν : latticePairing p.torus (p.rootDatum.root i) (p.rootDatum.coroot i) = 2 := by
    rw [← p.isRootDatum.1]
    exact p.rootDatum.root_coroot_two i
  let w := p.linkedRootParametrization i
  refine ⟨c, eq_of_isTorusEquivariant' hν w.positive_represents w.positive_equivariant hf
    (isTorusEquivariant_scaleHom X.weight c) ?_⟩
  rw [targetMap_scaleHom_comp_gaEpsilon, hc]

theorem injective (z : RegularCartan p) : Function.Injective (fieldRootPoint X.line) := by
  intro s t h
  have he := KostantRootMaps.root_displacement X.weight z.tangent s
  rw [h, KostantRootMaps.root_displacement X.weight z.tangent, add_right_inj] at he
  exact mul_right_cancel₀ (z.regular i) (smul_left_injective k X.nonzero he.symm)

end RootCoordinate

namespace KostantRootMaps.RootLift
variable {U : Subgroup (rationalPoints G)} (N : RootLift p U i) (r : KostantRootMaps p (fun _ => 1))

theorem lower_ne_zero (h2 : (2 : k) ≠ 0) : N.lowerVector r ≠ 0 := by
  intro h
  have he := N.double r
  rw [h, lie_zero, zero_lie, ← two_smul k] at he
  exact (smul_ne_zero h2 (N.upper_ne_zero r)) he.symm

/-- The coordinate of the upper additive subgroup of the binary map. -/
def upperCoordinate : RootCoordinate p i := ⟨N.upperMap r, N.upper_weight r, N.upper_ne_zero r⟩

/-- The lower additive subgroup with its opposite root index. -/
def lowerCoordinate (h2 : (2 : k) ≠ 0) : RootCoordinate p (p.rootDatum.reflectionPerm i i) :=
  ⟨N.lowerMap r, by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    exact N.lower_weight r, N.lower_ne_zero r h2⟩

end KostantRootMaps.RootLift
end Split

namespace LocalLevi.DefectAction
attribute [local instance] Facet.affineBaseChange
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {Z : ToralPoint D (SeparableClosure F)}
    {m : Points (SeparableClosure F) C.M} {σ : Gal(SeparableClosure F/F)}
    (W : C.DefectAction Z m σ)
local notation "Ω" => SeparableClosure F
local notation "pin" => C.P.toSplitPinning

open private LocalLevi.ToralModel.root_transport from Langlands.Endoscopy.Weighted.UnramifiedRootLift

private theorem twist_weight {n : Points Ω C.M}
    (hn : IsNormalizingPoint (pin).inclusion (sectionOver Ω n) W.iso)
    {i j : (pin).rootIndex} (hij : C.correctedPermutation σ W.weyl i = j)
    (X : RootCoordinate (pin) i) : VectorGroup.IsTorusEquivariant (pin).inclusion
      (VectorGroup.conjugateMap (lineConjugate σ X.line) (sectionOver Ω n))
      ((pin).rootDatum.root j) := by
  rw [← hij, ← W.root_weight]
  exact (lineConjugate_equivariant σ C.P rfl X.weight).conjugateMap hn

/-- A normalizer inducing the defect action carries the Galois conjugate
of a root coordinate to a rescaling of any coordinate at the image root. -/
theorem transport {n : Points Ω C.M}
    (hn : IsNormalizingPoint (pin).inclusion (sectionOver Ω n) W.iso)
    {i j : (pin).rootIndex} (hij : C.correctedPermutation σ W.weyl i = j)
    (X : RootCoordinate (pin) i) (Y : RootCoordinate (pin) j) :
    ∃ c : Ω, ∀ s : Ω, n * (σ • overField Ω C.M (fieldRootPoint X.line s)) * n⁻¹ =
      overField Ω C.M (fieldRootPoint Y.line (c * σ s)) := by
  obtain ⟨c, hc⟩ := Y.scale (W.twist_weight hn hij X)
  refine ⟨c, fun s => ?_⟩
  rw [LocalLevi.ToralModel.root_transport (C := C), ← fieldRootPoint_scaleHom, ← hc,
    KostantRootMaps.RootLift.fieldRootPoint_conjugateMap, map_mul, map_mul, map_inv]
  have he : overField Ω C.M (sectionOver Ω n) = n := (overField Ω C.M).apply_symm_apply n
  rw [he]

theorem transport_unit {n : Points Ω C.M}
    (hn : IsNormalizingPoint (pin).inclusion (sectionOver Ω n) W.iso)
    {i j : (pin).rootIndex} (hij : C.correctedPermutation σ W.weyl i = j)
    (X : RootCoordinate (pin) i) (Y : RootCoordinate (pin) j) (z : RegularCartan (pin)) :
    ∃ c : Ωˣ, ∀ s : Ω, n * (σ • overField Ω C.M (fieldRootPoint X.line s)) * n⁻¹ =
      overField Ω C.M (fieldRootPoint Y.line (c.val * σ s)) := by
  obtain ⟨c, hc⟩ := W.transport hn hij X Y
  suffices h : c ≠ 0 from ⟨Units.mk0 c h, hc⟩
  intro h
  have h₁ := hc 1
  have h₀ := hc 0
  rw [h, zero_mul] at h₁ h₀
  have he := h₀.trans h₁.symm
  rw [mul_left_inj, mul_right_inj] at he
  exact zero_ne_one (X.injective z ((overField Ω C.M).injective
    (MulAction.injective σ he)))

end LocalLevi.DefectAction
end Langlands.Endoscopy.Weighted
