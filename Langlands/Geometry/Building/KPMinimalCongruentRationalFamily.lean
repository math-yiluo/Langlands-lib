import Langlands.Geometry.Building.KPCentralizerLeviLift
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOpenProof
import Langlands.Geometry.Building.KPUnramifiedComparisonExistenceProof
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadComparison
import Langlands.Geometry.Building.KPRationalMoyPrasadFamily

/-! # The minimal congruent rational Moy–Prasad family

For a special-torus lift `LG` of the building of `G`, the groups
`G(F) ∩ G(K)ᵐᶜ_{LG.e y, r}`, `K = F^ur`, form a rational Moy–Prasad family in the sense of
`IsRationalMoyPrasadFamily` (module `KPRationalMoyPrasadFamily`), and its centralizer filtration
is `r ↦ Z(F)_r` (KP §9.8). The `F`-level arguments of that module then give the filtration
axioms and the double-root condition for `Z(F)_r`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal commutatorElement
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

attribute [local instance] centralizerAffineHom

private instance rationalFamilyExtendedAffineHom
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) M).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd M.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- Two centralizer filtrations with the same subgroups are equal. -/
theorem CentralizerFiltration.ext_filtration {Z₁ Z₂ : P.CentralizerFiltration}
    (h : Z₁.filtration = Z₂.filtration) : Z₁ = Z₂ := by
  cases Z₁
  cases Z₂
  cases h
  rfl

local notation "ιK" => rationalExtend F (UnramifiedClosure F) G
local notation "jF" => rationalPoints.map P.centralizer.j

namespace UnramifiedComparisonTorus.ApartmentLift

variable {t : P.UnramifiedComparisonTorus} (LG : t.ApartmentLift)

/-- **The minimal congruent rational Moy–Prasad family.** For a special-torus lift `LG` of the
building of `G`, the groups `G(F) ∩ G(K)ᵐᶜ_{LG.e y, r}` form a rational Moy–Prasad family. -/
theorem isRationalMoyPrasadFamily_minimalCongruent (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) :
    P.IsRationalMoyPrasadFamily (fun y r =>
      (LG.buildingData.minimalCongruentMoyPrasad LG.centralizer_isTorus (LG.e y) r).comap ιK) := by
  have hRootC := unramifiedComparisonRootField F G P hP t LG
  have hZ : ∀ (y : P.Apartment) (r : ℝ≥0),
      ((LG.buildingData.minimalCongruentMoyPrasad LG.centralizer_isTorus (LG.e y) r).comap
        ιK).comap jF = P.minimalCongruentCentralizerPoints r :=
    fun y r => LG.comap_centralizer_minimalCongruentMoyPrasad_eq y r
  refine
    { antitone := fun y _ _ hrs => Subgroup.comap_mono
        (LG.buildingData.moyPrasadWith_antitone
          (LG.buildingData.minimalCongruentTorusFiltration_antitone LG.centralizer_isTorus)
          (LG.e y) hrs)
      filtration_le := ?_
      commutator_le := ?_
      conj_mem := ?_
      map_mem_of_mul_mem := ?_
      comap_eq := fun y y' r => by rw [hZ y r, hZ y' r]
      comap_zero := fun y => by rw [hZ y 0, P.minimalCongruentCentralizerPoints_zero]
      iInf_comap := fun y => by simp only [hZ y]; exact h.2
      mem_filtrationBlock := ?_
      isOpen := ?_ }
  · intro y b s g hg
    obtain ⟨Ψ, ν, hR⟩ := hRootC b
    have hspan : LG.buildingData.rootFiltrationSpan (LG.e y) Ψ s ≤
        LG.buildingData.minimalCongruentMoyPrasad LG.centralizer_isTorus (LG.e y) s :=
      iSup₂_le fun c hc => LG.buildingData.filtration_le_moyPrasadWith _ (LG.e y)
        ⟨c, hR.closed.1 hc⟩ s
    exact Subgroup.mem_comap.2 (hspan (hR.filtration_mem y s g hg))
  · intro y r s
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact LG.buildingData.minimalCongruentMoyPrasad_commutator_le LG.centralizer_isTorus
      (LG.e y) r s (Subgroup.commutator_mem_commutator (Subgroup.mem_comap.1 hg₁)
        (Subgroup.mem_comap.1 hg₂))
  · intro n y r g hg
    rw [Subgroup.mem_comap, ← LG.buildingData.minimalCongruentMoyPrasad_map_conj
      LG.centralizer_isTorus (ιK (n : rationalPoints G)) (LG.e y) (LG.e (n • y))
      (LG.normalizer n y) r, map_mul, map_mul, map_inv]
    exact Subgroup.mem_map_of_mem (MulAut.conj (ιK (n : rationalPoints G))).toMonoidHom
      (Subgroup.mem_comap.1 hg)
  · intro y a t ht v' hv' v hv z hmem
    obtain ⟨Ψ, ν, hR⟩ := hRootC a
    have hpos : LG.buildingData.rootGroupSpan Ψ ≤
        LG.buildingData.rootGroupSpan (LG.buildingData.positivePairingRoots ν) :=
      biSup_mono fun b hb => ⟨hR.closed.1 hb, hR.pos b hb⟩
    have hm := Subgroup.mem_comap.1 hmem
    rw [map_mul, map_mul] at hm
    exact Subgroup.mem_comap.2
      (LG.buildingData.minimalCongruentMoyPrasad_iwahoriFactorization LG.centralizer_isTorus ν
        (LG.e y) t ht (ιK v') (hR.neg_mem v' hv') (ιK (jF z)) (hR.levi_mem z) (ιK v)
        (hpos (hR.root_mem v hv)) hm).2.1
  · intro y a t g hg hgt
    obtain ⟨Ψ, ν, hR⟩ := hRootC a
    have hm : ιK g ∈ LG.buildingData.rootGroupSpan Ψ ⊓
        LG.buildingData.minimalCongruentMoyPrasad LG.centralizer_isTorus (LG.e y) t :=
      Subgroup.mem_inf.2 ⟨hR.root_mem g hg, Subgroup.mem_comap.1 hgt⟩
    rw [LG.buildingData.minimalCongruentMoyPrasad_rootIntersection LG.centralizer_isTorus Ψ ν
      hR.closed hR.pos (LG.e y) t] at hm
    exact hR.block_mem y t g hg hm
  · intro y r
    rw [hZ y r]
    exact minimalCongruentCentralizerOpen F G P h r

/-- The centralizer filtration of the minimal congruent rational family at any base point is
`r ↦ Z(F)_r`. -/
theorem centralizerFiltration_minimalCongruent_eq (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) (x₀ : P.Apartment) :
    (LG.isRationalMoyPrasadFamily_minimalCongruent hP h).centralizerFiltration x₀ =
      P.minimalCongruentCentralizerFiltration h :=
  CentralizerFiltration.ext_filtration
    (funext fun r => LG.comap_centralizer_minimalCongruentMoyPrasad_eq x₀ r)

end UnramifiedComparisonTorus.ApartmentLift

/-- **`Z(F)_r` is the centralizer filtration of a rational Moy–Prasad family.** -/
theorem exists_rationalMoyPrasadFamily_minimalCongruent (hP : P.SatisfiesApartmentAxioms)
    (h : P.MinimalCongruentCentralizerOrder) :
    ∃ (Q : P.Apartment → ℝ≥0 → Subgroup (rationalPoints G))
      (hQ : P.IsRationalMoyPrasadFamily Q) (x₀ : P.Apartment),
      hQ.centralizerFiltration x₀ = P.minimalCongruentCentralizerFiltration h := by
  obtain ⟨t, ⟨LG⟩⟩ := exists_unramifiedApartmentLift specialTorusExistence
    unramifiedValuationDescent P
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P.Apartment)
  exact ⟨_, LG.isRationalMoyPrasadFamily_minimalCongruent hP h, x₀,
    LG.centralizerFiltration_minimalCongruent_eq hP h x₀⟩

end Langlands.Geometry.Building.ParahoricBuildingData
