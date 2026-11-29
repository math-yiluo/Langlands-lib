import Langlands.Geometry.Building.KPLocalMoyPrasadProductWith
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGroups
import Langlands.Geometry.Building.KPLocalCorootComponentProof
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof
import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionCell
import Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell

/-! # The positive-depth sign product for the minimal congruent Moy–Prasad groups

For the minimal congruent torus filtration `T(K)ᵐᶜ_r` of the centralizer torus, the three
properties used by `BuildingData.moyPrasadWith_eq_negative_image_positive` hold: the
filtration is decreasing, its terms have trivial character valuations, and it satisfies
the commutator clause of KP Definition 7.2.1. Hence for `r > 0` the group
`G(K)ᵐᶜ_{x,r}` is the product of its negative root part, its torus part and its positive
root part (KP Lemma 7.3.11 and Proposition 7.3.12 at a constant positive depth).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

section Induced

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F

end Induced

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- The minimal congruent torus filtration is decreasing. -/
theorem minimalCongruentTorusFiltration_antitone :
    Antitone (B.minimalCongruentTorusFiltration hT) :=
  minimalCongruentPoints_antitone F (B.centralizerTorus hT) hT

/-- The terms of the minimal congruent torus filtration have trivial character
valuations: they lie in the depth-zero term, which is the standard one. -/
theorem minimalCongruentTorusFiltration_le_characterValuationKernel (r : ℝ≥0) :
    B.minimalCongruentTorusFiltration hT r ≤
      characterValuationKernel (fixedFieldValuation F) B.centralizer.Z := by
  calc B.minimalCongruentTorusFiltration hT r
      ≤ B.minimalCongruentTorusFiltration hT 0 :=
        B.minimalCongruentTorusFiltration_antitone hT (zero_le : (0 : ℝ≥0) ≤ r)
    _ = B.centralizerTorusFiltration hT 0 := B.minimalCongruentTorusFiltration_zero hT
    _ ≤ characterValuationKernel (fixedFieldValuation F) B.centralizer.Z :=
        B.centralizerTorusFiltration_le_characterValuationKernel hT 0

/-- The minimal congruent torus filtration satisfies the commutator condition of KP
Definition 7.2.1, using the rank-one argument of the proof of KP Lemma 7.2.3. The
centralizer factor of the commutator is the image of a
point of an induced torus satisfying the character congruence of depth `r`
(`kpLocalCorootComponent`); on the induced torus that point lies in the standard, hence
the minimal congruent, filtration, and the minimal congruent filtration is functorial. -/
theorem minimalCongruentTorusFiltration_torusCommutatorFriendlyWith :
    B.TorusCommutatorFriendlyWith (B.minimalCongruentTorusFiltration hT) := by
  intro x a u u' hu hu1 hu' hu1' r hr hdepth v' v z hv' hv hcomm
  obtain ⟨Ta, _, hTa, hind, f, hf⟩ := kpLocalCorootComponent F H B hT a
  obtain ⟨c, rfl, hc⟩ := hf x u u' hu hu1 hu' hu1' r hr hdepth v' v z hv' hv hcomm
  have hcmem : c ∈ localTorusFiltration F Ta hTa r :=
    (mem_localTorusFiltration_of_induced F Ta hTa hind hr c).mpr hc
  rw [← minimalCongruentPoints_eq_localTorusFiltration_of_induced F Ta hind r] at hcmem
  exact minimalCongruentFunctoriality F Ta (B.centralizerTorus hT) hTa hT f r ⟨c, hcmem, rfl⟩

/-- **Positive-depth sign product for the minimal congruent Moy–Prasad groups.** For
`r > 0` and a generic cocharacter `mu`, `G(K)ᵐᶜ_{x,r}` is the set product of the span of
the root-depth subgroups of the `(-mu)`-positive roots, the image of `T(K)ᵐᶜ_r`, and the
span for the `mu`-positive roots. -/
theorem minimalCongruentMoyPrasad_eq_negative_image_positive
    (x : B.Apartment) (r : ℝ≥0) (hr : 0 < r)
    (mu : cocharacterLattice B.S) (hmu : IsGenericCocharacter B.i mu) :
    (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) =
      (B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r : Set (rationalPoints H)) *
        (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r :
          Set (rationalPoints H)) *
          B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r :=
  B.moyPrasadWith_eq_negative_image_positive (B.minimalCongruentTorusFiltration_antitone hT)
    (B.minimalCongruentTorusFiltration_le_characterValuationKernel hT)
    (B.minimalCongruentTorusFiltration_torusCommutatorFriendlyWith hT) x r hr mu hmu

/-- Every element of the span of the depth-`r` root subgroups of the `ν`-positive roots is an
ordered product of elements of the two-factor blocks `U_{a,x,r} U_{2a,x,r}`, for any
enumeration `a` of the indivisible `ν`-positive roots. -/
theorem exists_orderedBlocks_of_mem_rootFiltrationSpan (x : B.Apartment) (r : ℝ≥0)
    (ν : cocharacterLattice B.S) {n : ℕ} (a : Fin n → relativeRoots B.i)
    (ha : Set.range (fun j => (a j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    {g : rationalPoints H} (hg : g ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i ν) r) :
    ∃ u : Fin n → rationalPoints H,
      (∀ j, u j ∈ B.apartment.filtrationBlock x (fun _ => (r : ℝ)) (a j)) ∧
        (List.ofFn u).prod = g := by
  have h := B.apartment.range_orderedPositiveFiltrationBlockProduct_eq_iSup_of_reductive
    B.isConnectedReductive B.isMaximalSplitTorus x r r.coe_nonneg ν
    (fun j => (a j : characterLattice B.S)) ha
  rw [← depthRootSpan_eq_rootFiltrationSpan] at hg
  have hg' : g ∈ ((⨆ b : positiveRelativeRoots B.i ν, B.apartment.filtration x b r :
      Subgroup (rationalPoints H)) : Set (rationalPoints H)) := hg
  rw [← h] at hg'
  obtain ⟨u, rfl⟩ := hg'
  exact ⟨fun j => (u j : rationalPoints H), fun j => (u j).2, rfl⟩

/-- The depth-`r` factor sets of the ordered open cell: the image of `T(K)ᵐᶜ_r` for the torus
index `none`, and the block `U_{a,x,r} U_{2a,x,r}` for the root index `some a`. -/
def minimalCongruentFactorSet (x : B.Apartment) (r : ℝ≥0) :
    Option (relativeRoots B.i) → Set (rationalPoints H)
  | none => (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r : Set (rationalPoints H))
  | some a => B.apartment.filtrationBlock x (fun _ => (r : ℝ)) a

/-- **Ordered factorization of `G(K)ᵐᶜ_{x,r}` at positive depth.** For `r > 0`, a generic
cocharacter `ν` and enumerations `aneg`, `apos` of the indivisible roots negative,
respectively positive, on `ν`, every element of `G(K)ᵐᶜ_{x,r}` is an ordered product of
elements of the depth-`r` factor sets in the order of `orderedIntegralIndex aneg apos`:
the negative root blocks, the torus image, the positive root blocks. -/
theorem minimalCongruentMoyPrasad_exists_orderedFactors (x : B.Apartment) (r : ℝ≥0)
    (hr : 0 < r) (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {nneg npos : ℕ} (aneg : Fin nneg → relativeRoots B.i)
    (apos : Fin npos → relativeRoots B.i)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-ν))
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    {g : rationalPoints H} (hg : g ∈ B.minimalCongruentMoyPrasad hT x r) :
    ∃ p : Fin (nneg + (npos + 1)) → rationalPoints H,
      (∀ j, p j ∈ B.minimalCongruentFactorSet hT x r
        (BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex (C := B)
          aneg apos j)) ∧
      (List.ofFn p).prod = g := by
  have hg' : g ∈ (B.minimalCongruentMoyPrasad hT x r : Set (rationalPoints H)) := hg
  rw [B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr ν hν] at hg'
  obtain ⟨_, ⟨n, hn, z, hz, rfl⟩, q, hq, rfl⟩ := hg'
  obtain ⟨u, hu, rfl⟩ := B.exists_orderedBlocks_of_mem_rootFiltrationSpan x r (-ν) aneg haneg hn
  obtain ⟨v, hv, rfl⟩ := B.exists_orderedBlocks_of_mem_rootFiltrationSpan x r ν apos hapos hq
  refine ⟨Fin.addCases u (Fin.cases z v), ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex,
        minimalCongruentFactorSet] using hu j
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex,
          minimalCongruentFactorSet] using hz
      · simpa [BruhatTits.IntegralModels.TorusRootModelFamilyData.orderedIntegralIndex,
          minimalCongruentFactorSet] using hv j
  · have hsplit (p : Fin (nneg + (npos + 1)) → rationalPoints H) :
        (List.ofFn p).prod =
          (List.ofFn fun j : Fin nneg => p (Fin.castAdd (npos + 1) j)).prod *
            p (Fin.natAdd nneg 0) *
              (List.ofFn fun j : Fin npos => p (Fin.natAdd nneg j.succ)).prod := by
      rw [List.ofFn_add, List.prod_append, List.ofFn_succ, List.prod_cons, mul_assoc]
      rfl
    rw [hsplit]
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.cases_zero, Fin.cases_succ]

end MaximalUnramified.BuildingData

end Langlands.Geometry.Building
