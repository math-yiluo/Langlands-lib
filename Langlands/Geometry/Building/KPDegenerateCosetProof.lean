import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.Geometry.Building.KPDegenerateCosetStatement
import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionLevi
import Langlands.GroupScheme.Lie.TorusCentralizer
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Mathlib.LinearAlgebra.Projection

/-!
# Proof of KP Proposition 13.7.4 (1) for points of the apartment

Proves `DegenerateCosetOfDeeperIntersectionStatement` by the splitting in the proof of KP
Lemma 13.7.3. For `x, y` in the apartment, an integral cocharacter `λ` of `S` has the sign of
`a(y - x)` on every relative root `a` (`exists_cocharacter_sign_eq`). The weight spaces of `S`
of the characters `χ` with `⟨χ, λ⟩ > 0`, respectively `≤ 0`, span complementary subspaces
`𝔤⁺(λ)` and `𝔤⁻(λ)` of `Lie(G)`. At every depth `t ≥ 0`,
`𝔤_{y,t} ⊆ (𝔤_{x,t} ∩ 𝔤⁻(λ)) + 𝔤⁺(λ)` (`LieFiltrationData.lieFiltration_le_inf_sup`). The
projection onto `𝔤⁻(λ)` along `𝔤⁺(λ)` is `F`-linear, so it commutes with the scalings that
define `𝔤_{x,s}` for real `s` and carries `𝔤_{y,s}` into `𝔤_{x,s}`. The other component lies
in `𝔤⁺(λ) = 𝔤_{>0}(λ)` and is nilpotent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

/-- The `𝒪`-submodule of `GenericLie 𝒪 G` underlying an `F`-subspace `W` of `Lie(G)`. -/
abbrev integralLieSubspace {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (W : Submodule F (Additive (lieKernel G F))) : Submodule 𝒪[F] (GenericLie 𝒪[F] G) :=
  (W.comap (GenericLie.equiv 𝒪[F] G).toLinearMap).restrictScalars 𝒪[F]

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- For a cocharacter `λ` of `S`, the sum `𝔤⁺(λ)` of the weight spaces of `S` in `Lie(G)` of
the characters `χ` with `⟨χ, λ⟩ > 0`. -/
def positivePairingLie (lam : cocharacterLattice P.S) : Submodule F (Additive (lieKernel G F)) :=
  ⨆ χ ∈ {χ : characterLattice P.S | 0 < latticePairing P.S χ lam}, weightSpace P.i χ

/-- For a cocharacter `λ` of `S`, the sum `𝔤⁻(λ)` of the weight spaces of `S` in `Lie(G)` of
the characters `χ` with `⟨χ, λ⟩ ≤ 0`. -/
def nonpositivePairingLie (lam : cocharacterLattice P.S) :
    Submodule F (Additive (lieKernel G F)) :=
  ⨆ χ ∈ {χ : characterLattice P.S | latticePairing P.S χ lam ≤ 0}, weightSpace P.i χ

variable {P}

theorem weightSpace_le_positivePairingLie (lam : cocharacterLattice P.S)
    {χ : characterLattice P.S} (h : 0 < latticePairing P.S χ lam) :
    weightSpace P.i χ ≤ P.positivePairingLie lam :=
  le_iSup₂_of_le (f := fun χ (_ : χ ∈ {χ : characterLattice P.S |
    0 < latticePairing P.S χ lam}) => weightSpace P.i χ) χ h le_rfl

theorem weightSpace_le_nonpositivePairingLie (lam : cocharacterLattice P.S)
    {χ : characterLattice P.S} (h : latticePairing P.S χ lam ≤ 0) :
    weightSpace P.i χ ≤ P.nonpositivePairingLie lam :=
  le_iSup₂_of_le (f := fun χ (_ : χ ∈ {χ : characterLattice P.S |
    latticePairing P.S χ lam ≤ 0}) => weightSpace P.i χ) χ h le_rfl

/-- `𝔤⁻(λ) ∩ 𝔤⁺(λ) = 0`: the weight spaces of the split torus `S` are independent. -/
theorem disjoint_nonpositivePairingLie (lam : cocharacterLattice P.S) :
    Disjoint (P.nonpositivePairingLie lam) (P.positivePairingLie lam) := by
  classical
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  exact (isInternal_weightSpace_of_isSplitTorus F G P.S hT P.i).submodule_iSupIndep
    |>.disjoint_biSup_biSup (Set.disjoint_left.2 fun χ hn hp =>
      (not_lt_of_ge (show latticePairing P.S χ lam ≤ 0 from hn))
        (show 0 < latticePairing P.S χ lam from hp))

theorem iSup_weightSpace_le_nonpositivePairingLie_sup (lam : cocharacterLattice P.S) :
    iSup (weightSpace P.i) ≤ P.nonpositivePairingLie lam ⊔ P.positivePairingLie lam := by
  refine iSup_le fun χ => ?_
  rcases lt_or_ge 0 (latticePairing P.S χ lam) with h | h
  · exact le_sup_of_le_right (weightSpace_le_positivePairingLie lam h)
  · exact le_sup_of_le_left (weightSpace_le_nonpositivePairingLie lam h)

/-- `Lie(G) = 𝔤⁻(λ) ⊕ 𝔤⁺(λ)`. -/
theorem isCompl_nonpositivePairingLie (lam : cocharacterLattice P.S) :
    IsCompl (P.nonpositivePairingLie lam) (P.positivePairingLie lam) := by
  classical
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  have hle := iSup_weightSpace_le_nonpositivePairingLie_sup lam
  rw [(isInternal_weightSpace_of_isSplitTorus F G P.S hT P.i).submodule_iSup_eq_top] at hle
  exact ⟨disjoint_nonpositivePairingLie lam, codisjoint_iff.2 (eq_top_iff.2 hle)⟩

/-- `𝔤_{>0}(λ) = 𝔤⁺(λ)` for the 1-parameter subgroup `𝔾_m → S → G` of a cocharacter `λ`. -/
theorem cocharacterPositiveLie_eq_positivePairingLie (lam : cocharacterLattice P.S) :
    cocharacterPositiveLie (CommGroupScheme.groupHom lam ≫ P.i) = P.positivePairingLie lam := by
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  rw [cocharacterPositiveLie_eq_iSup_succ, iSup_nat_succ_weightSpace_cocharacter hT]
  rfl

/-- If `⟨a, λ⟩ > 0`, then `Lie(U_a) ⊆ 𝔤⁺(λ)`. -/
theorem rootLieSpace_le_positivePairingLie (lam : cocharacterLattice P.S)
    (α : relativeRoots P.i) (hα : 0 < latticePairing P.S α.1 lam) :
    P.rootLieSpace α ≤ integralLieSubspace (P.positivePairingLie lam) := by
  intro Z hZ
  change GenericLie.equiv 𝒪[F] G Z ∈ P.positivePairingLie lam
  refine (show RelativeRoot.positiveWeightSpan P.i α ≤ P.positivePairingLie lam from ?_) hZ
  refine iSup_le fun n => le_iSup₂_of_le (n.1 • α.val) ?_ le_rfl
  change 0 < latticePairing P.S (n.1 • α.val) lam
  rw [← Nat.cast_smul_eq_nsmul ℤ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (by exact_mod_cast n.2) hα

/-- If `⟨a, λ⟩ ≤ 0`, then `Lie(U_a) ⊆ 𝔤⁻(λ)`. -/
theorem rootLieSpace_le_nonpositivePairingLie (lam : cocharacterLattice P.S)
    (α : relativeRoots P.i) (hα : latticePairing P.S α.1 lam ≤ 0) :
    P.rootLieSpace α ≤ integralLieSubspace (P.nonpositivePairingLie lam) := by
  intro Z hZ
  change GenericLie.equiv 𝒪[F] G Z ∈ P.nonpositivePairingLie lam
  refine (show RelativeRoot.positiveWeightSpan P.i α ≤ P.nonpositivePairingLie lam from ?_) hZ
  refine iSup_le fun n => le_iSup₂_of_le (n.1 • α.val) ?_ le_rfl
  change latticePairing P.S (n.1 • α.val) lam ≤ 0
  rw [← Nat.cast_smul_eq_nsmul ℤ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hα

namespace LieFiltrationData

/-- The image of `z_t` in `Lie(G)` lies in the weight-zero space of `S`, hence in `𝔤⁻(λ)`. -/
theorem centralizerLieImage_le_nonpositivePairingLie (L : P.LieFiltrationData)
    (lam : cocharacterLattice P.S) (t : NNReal) :
    L.centralizerLieImage t ≤ integralLieSubspace (P.nonpositivePairingLie lam) := by
  rintro _ ⟨Z, _, rfl⟩
  change GenericLie.equiv 𝒪[F] G (GenericLie.map 𝒪[F] P.centralizer.j Z) ∈
    P.nonpositivePairingLie lam
  rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply]
  apply weightSpace_le_nonpositivePairingLie lam (show latticePairing P.S 0 lam ≤ 0 by simp)
  apply Lie.mem_weightSpace_zero_of_mem_torusCentralizer
  rw [← P.centralizer.isRepresentedBy.2]
  exact SubgroupFunctor.mem_range.2 ⟨(GenericLie.equiv 𝒪[F] P.centralizer.Z Z).toMul.val, rfl⟩

/-- The splitting in the proof of KP Lemma 13.7.3. Let `λ` be a cocharacter of `S` such that
`ψ(y) ≤ ψ(x)` for every affine root `ψ` whose derivative `a` has `⟨a, λ⟩ ≤ 0`. Then
`𝔤_{y,t} ⊆ (𝔤_{x,t} ∩ 𝔤⁻(λ)) + 𝔤⁺(λ)` for every `t ≥ 0`. -/
theorem lieFiltration_le_inf_sup (L : P.LieFiltrationData) (x y : P.Apartment)
    (lam : cocharacterLattice P.S)
    (hlam : ∀ ψ ∈ P.affineRoots, ∀ α : relativeRoots P.i, ψ.linear = rootForm P.i α →
      latticePairing P.S α.1 lam ≤ 0 → ψ y ≤ ψ x)
    (t : NNReal) :
    L.lieFiltration y t ≤
      (L.lieFiltration x t ⊓ integralLieSubspace (P.nonpositivePairingLie lam)) ⊔
        integralLieSubspace (P.positivePairingLie lam) := by
  refine sup_le (le_sup_of_le_left (le_inf (L.centralizerLieImage_le_lieFiltration x t)
    (L.centralizerLieImage_le_nonpositivePairingLie lam t))) ?_
  refine iSup₂_le fun ψ hψ => ?_
  obtain ⟨α, hα, -⟩ := ψ.2
  rcases lt_or_ge 0 (latticePairing P.S α.1 lam) with hp | hn
  · exact le_sup_of_le_right
      ((L.affineRootLie_le ψ α hα).trans (rootLieSpace_le_positivePairingLie lam α hp))
  · refine le_sup_of_le_left (le_inf
      (L.affineRootLie_le_lieFiltration ψ (hψ.trans (hlam ψ.1 ψ.2 α hα hn))) ?_)
    exact (L.affineRootLie_le ψ α hα).trans (rootLieSpace_le_nonpositivePairingLie lam α hn)

/-- KP Lemma 13.7.3 for two points `x, y` of the apartment and a real depth `s`: every
`Y ∈ 𝔤_{y,s}` is `A + B` with `A ∈ 𝔤_{x,s}` and `B ∈ 𝔤_{>0}(λ)` for a cocharacter `λ` of `S`.
The cocharacter has the sign of `a(y - x)` on every relative root `a`. -/
theorem exists_sub_mem_cocharacterPositiveLie (L : P.LieFiltrationData) (x y : P.Apartment)
    (s : ℝ) {Y : GenericLie 𝒪[F] G} (hY : Y ∈ L.lieFiltrationReal y s) :
    ∃ A ∈ L.lieFiltrationReal x s, ∃ lam : cocharacterLattice P.S,
      GenericLie.equiv 𝒪[F] G (Y - A) ∈
        cocharacterPositiveLie (CommGroupScheme.groupHom lam ≫ P.i) := by
  classical
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y -ᵥ x)
  obtain ⟨lam, hlam⟩ := exists_cocharacter_sign_eq P.i (hT.finite_relativeRoots P.i) w
  have hsign : ∀ ψ ∈ P.affineRoots, ∀ α : relativeRoots P.i, ψ.linear = rootForm P.i α →
      latticePairing P.S α.1 lam ≤ 0 → ψ y ≤ ψ x := by
    intro ψ _ α hα hn
    have hslope : ψ y - ψ x = eval P.S α.1 w := by
      rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub, hα, ← hw, rootForm_mk]
    have hev : ¬ 0 < eval P.S α.1 w := fun h => (not_lt_of_ge hn) ((hlam α.1 α.2).1.2 h)
    linarith [not_lt.1 hev]
  have hc := isCompl_nonpositivePairingLie (P := P) lam
  set p := (P.nonpositivePairingLie lam).projection (P.positivePairingLie lam) hc
  refine ⟨(GenericLie.equiv 𝒪[F] G).symm (p (GenericLie.equiv 𝒪[F] G Y)),
    L.mem_lieFiltrationReal.2 fun a ha => ?_, lam, ?_⟩
  · obtain ⟨A', hA', B', hB', hAB⟩ := Submodule.mem_sup.1
      (L.lieFiltration_le_inf_sup x y lam hsign _ (L.mem_lieFiltrationReal.1 hY a ha))
    have hpA : p (GenericLie.equiv 𝒪[F] G A') = GenericLie.equiv 𝒪[F] G A' :=
      Submodule.projection_apply_of_mem_left hc (Submodule.mem_inf.1 hA').2
    have hpB : p (GenericLie.equiv 𝒪[F] G B') = 0 :=
      Submodule.projection_apply_of_mem_right hc hB'
    have h1 : GenericLie.equiv 𝒪[F] G (a • Y) =
        GenericLie.equiv 𝒪[F] G A' + GenericLie.equiv 𝒪[F] G B' := by
      rw [← hAB, map_add]
    have heq : a • (GenericLie.equiv 𝒪[F] G).symm (p (GenericLie.equiv 𝒪[F] G Y)) = A' := by
      apply (GenericLie.equiv 𝒪[F] G).injective
      calc GenericLie.equiv 𝒪[F] G
            (a • (GenericLie.equiv 𝒪[F] G).symm (p (GenericLie.equiv 𝒪[F] G Y))) =
            algebraMap 𝒪[F] F a • p (GenericLie.equiv 𝒪[F] G Y) := by
            rw [GenericLie.smul_def, map_smul, LinearEquiv.apply_symm_apply]
        _ = p (GenericLie.equiv 𝒪[F] G (a • Y)) := by
            rw [GenericLie.smul_def (r := a) (X := Y), map_smul, map_smul]
        _ = GenericLie.equiv 𝒪[F] G A' := by rw [h1, map_add, hpA, hpB, add_zero]
    rw [heq]
    exact (Submodule.mem_inf.1 hA').1
  · rw [cocharacterPositiveLie_eq_positivePairingLie, map_sub, LinearEquiv.apply_symm_apply]
    exact Submodule.sub_projection_mem hc (GenericLie.equiv 𝒪[F] G Y)

end LieFiltrationData

end ParahoricBuildingData

open ParahoricBuildingData.LieFiltrationData in
/-- Proof of `DegenerateCosetOfDeeperIntersectionStatement`: KP Proposition 13.7.4 (1) for
points `x, y` of the apartment and supplied Lie filtration data. -/
theorem degenerateCosetOfDeeperIntersection :
    DegenerateCosetOfDeeperIntersectionStatement.{u} := by
  rintro F _ _ _ _ G _ P L x y r s hrs X - ⟨Y, hY, hYX⟩
  obtain ⟨A, hA, lam, hpos⟩ := L.exists_sub_mem_cocharacterPositiveLie x y s hY
  refine ⟨Y - A, ⟨CommGroupScheme.groupHom lam ≫ P.i, hpos⟩, ?_⟩
  have h : Y - A - X = (Y - X) - A := by abel
  rw [h]
  exact sub_mem hYX (L.lieFiltrationReal_le_lieFiltrationPlusReal x hrs hA)

end Langlands.Geometry.Building
