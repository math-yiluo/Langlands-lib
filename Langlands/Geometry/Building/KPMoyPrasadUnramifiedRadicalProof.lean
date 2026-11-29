import Langlands.Geometry.Building.KPMoyPrasadUnramifiedUnipotentProof
import Langlands.GroupScheme.IntegralModel.OrderedCellConnectedFibre
import Langlands.BruhatTits.IntegralModels.MinimalCongruentDepthZeroRadical
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels

/-! # KP Corollary 8.5.13 at constant depth over the maximal unramified integers

For `r > 0`, the special fibre of a smooth model `M` of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` is
connected, because every rational point lies in the special fibre of the ordered open cell,
which is connected and open; it is unipotent by KP Corollary 8.5.12(2), so it is its own
unipotent radical and every integral point reduces into the radical. At depth zero the radical
preimage is `G(K)ᵐᶜ_{x,0+}` (module `MinimalCongruentDepthZeroRadical`). The block models of
multipliable roots enter through `MultipliableRootBlockModelStatement`, proved by
`multipliableRootBlockModel`, and `unramifiedMoyPrasadRadicalPreimage` is the unconditional
form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option maxHeartbeats 1600000 in
/-- **Connected special fibres at positive depth.** Given the multipliable root blocks, for
`r > 0` the special fibre of a smooth model `M` of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` is
connected. -/
theorem connectedSpace_specialFibre_of_minimalCongruent
    (hmult : MultipliableRootBlockModelStatement.{u})
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) {r : ℝ≥0} (hr : 0 < r)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (hM : M.IsSmooth) (hpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x r) :
    ConnectedSpace M.specialFibre.X.left := by
  classical
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  have : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    (fixedFieldResidueIsAlgClosure F).isAlgClosed
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
  obtain ⟨npos, apos, haposi, hapos⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration ν
  have hcell := hA ν hν nneg npos aneg apos hanegi haneg haposi hapos
  obtain ⟨N, φ, hN, hopen⟩ := A.exists_minimalCongruentCell hT hrep hmult hN₀pts ν hν aneg apos
    haneg hapos hcell r M hM hpts
  refine IntegralModel.connectedSpace_specialFibre_of_orderedCell M hM φ hopen
    (fun j => ⟨(hN j).1, (hN j).2.1⟩) fun g => ?_
  have hg : M.integralPointMap g ∈ B.minimalCongruentMoyPrasad hT x r := by
    rw [← hpts]
    exact ⟨g, rfl⟩
  obtain ⟨p, hp, hprod⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hr ν hν
    aneg apos haneg hapos hg
  have hlift : ∀ j, ∃ z : (N j).integralSections,
      rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
        ((N j).integralPointMap z) = p j := by
    intro j
    have h1 := hp j
    rw [← (hN j).2.2.1] at h1
    obtain ⟨_, ⟨z, rfl⟩, hzp⟩ := h1
    exact ⟨z, hzp⟩
  choose z hz using hlift
  refine ⟨z, ?_⟩
  have hl : (List.ofFn fun j => rationalPoints.map
      (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
      ((N j).integralPointMap (z j))) = List.ofFn p :=
    congrArg List.ofFn (funext hz)
  rw [hl, hprod]

/-- **KP Corollary 8.5.13 at constant positive depth, given the multipliable root blocks.**
For `r > 0`, every integral point of a smooth model `M` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` reduces
into the unipotent radical of the special fibre. -/
theorem radicalPreimage_eq_minimalCongruentMoyPrasad_of_pos
    (hmult : MultipliableRootBlockModelStatement.{u})
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) {r : ℝ≥0} (hr : 0 < r)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H)
    (hM : M.IsSmooth) (hpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x r)
    {U : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField (fixedFieldIntegers F))))}
    (i : U ⟶ M.specialFibre) (hi : IsUnipotentRadical i) :
    ((rationalPoints.map i).range.comap M.reduction).map M.integralPointMap =
      B.minimalCongruentMoyPrasad hT x r := by
  have hconn := connectedSpace_specialFibre_of_minimalCongruent hmult B hT x hr M hM hpts
  have hunip : IsUnipotent M.specialFibre :=
    unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks hmult F H B hT x r M hr hM hpts
  have : Smooth M.group.X.hom := hM
  have hsm : Smooth M.specialFibre.X.hom :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.snd M.group.X.hom
      (IntegralModel.residueBaseMap (fixedFieldIntegers F))))
  have hid : IsClosedSubgroup (𝟙 M.specialFibre) := IsClosedSubgroup.of_iso (Iso.refl _)
  have hnorm : (SubgroupFunctor.range (𝟙 M.specialFibre)).IsNormal := by
    intro T g y _ _
    exact SubgroupFunctor.mem_range.mpr ⟨g * y * g⁻¹, Category.comp_id _⟩
  have hle := hi.greatest M.specialFibre (𝟙 _) hid hsm hconn hunip hnorm
  have htop : (rationalPoints.map i).range = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp
      (hle (Over.mk (𝟙 _)) (SubgroupFunctor.mem_range.mpr ⟨y, Category.comp_id _⟩))
    exact ⟨w, hw⟩
  rw [htop, Subgroup.comap_top, ← MonoidHom.range_eq_map]
  exact hpts

set_option maxHeartbeats 1600000 in
/-- **KP Corollary 8.5.13 at constant depth, given the multipliable root blocks.** -/
theorem unramifiedMoyPrasadRadicalPreimage_of_multipliableBlocks
    (hmult : MultipliableRootBlockModelStatement.{u}) :
    UnramifiedMoyPrasadRadicalPreimageStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r M hM hpts U i hi
  refine ⟨fun hr0 => ?_, fun hr => ?_⟩
  · subst hr0
    exact radicalPreimage_eq_minimalCongruentMoyPrasadPlus_zero B hT x M hM hpts i hi
  · exact radicalPreimage_eq_minimalCongruentMoyPrasad_of_pos hmult B hT x hr M hM hpts i hi

/-- **KP Corollary 8.5.13 at constant depth over the maximal unramified integers.** For a
smooth model `M` of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}`, the points of `M(𝒪)` whose reduction lies
in the unipotent radical of the special fibre form `G(K)ᵐᶜ_{x,0+}` if `r = 0` and all of
`G(K)ᵐᶜ_{x,r}` if `r > 0`. The block models of multipliable roots are
`multipliableRootBlockModel`. -/
theorem unramifiedMoyPrasadRadicalPreimage :
    UnramifiedMoyPrasadRadicalPreimageStatement.{u} :=
  unramifiedMoyPrasadRadicalPreimage_of_multipliableBlocks multipliableRootBlockModel

end Langlands.Geometry.Building
