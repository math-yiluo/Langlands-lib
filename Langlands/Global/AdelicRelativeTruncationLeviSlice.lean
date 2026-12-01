import Langlands.Global.AdelicProjectedLeviIwasawaHeight
import Langlands.Global.AdelicIntrinsicLeviChamber
import Langlands.Global.AdelicIntrinsicRadicalConstantTerm
import Langlands.Global.AdelicNestedParabolicIntrinsicPresentation
import Langlands.Global.AdelicLocalFinitenessProductBridge
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.ArthurTruncationCancellationProof

/-! # Relative truncation as truncation on a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces ArthurRelative AdelicSubgroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "T" => fam.T
local notation "Roots" => characterLattice T
local notation "M" => fam.M J
local notation "j" => fam.l J ≫ fam.p J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => map F M G j
local notation "pG[" S "]" => Standard.parabolicHom fam.i fam.ν S
local notation "pM[" S "]" => Standard.parabolicHom tL fam.ν S
local notation "uG[" S "]" => Standard.unipotentHom fam.i fam.ν S
local notation "uM[" S "]" => Standard.unipotentHom tL fam.ν S
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "rad[" I "]" => SubgroupFunctor.range (fam.iU I ≫ fam.p I)
local notation "U[" I "]" => adelicPoints F G rad[I]
local notation "Γ[" I "]" => parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)
local notation "Rat" => AdelicGroupPoints.rationalSubgroup F G
local notation "pRat[" S "]" => parabolicRationalSubgroup F pG[S]

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono

section Cutoff

variable (D : RelativeRootReflectionData fam.i)

omit [NumberField F] in
private theorem intrinsic_weight_eq (DL : RelativeRootReflectionData tL)
    {β : Roots} (hβ : β ∈ J.val) (H : V T) :
    weight hL hiL fam.ν DL J.val β H = weight fam.connectedReductive fam.maximalSplit fam.ν D J.val β H := by
  let A := levelProjection fam.connectedReductive fam.maximalSplit fam.ν D J.val H
  have hA : A ∈ rootAnnihilator T J.val :=
    levelProjection_mem_rootAnnihilator fam.connectedReductive fam.maximalSplit D fam.generic J.property H
  have hspan : H - A ∈ corootSubspace D J.val :=
    sub_levelProjection_mem_span fam.connectedReductive fam.maximalSplit D J.val H
  have he : simpleRelativeRoots tL fam.ν = J.val := (fam.intrinsicStandardRootData J).2.2.1
  have hJL : J.val ⊆ simpleRelativeRoots tL fam.ν := he.symm ▸ subset_rfl
  have hcoroot : ∀ x ∈ corootSubspace D J.val,
      weight hL hiL fam.ν DL J.val β x =
        weight fam.connectedReductive fam.maximalSplit fam.ν D J.val β x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, ha, rfl⟩ := hx
      let a : relativeRoots tL := ⟨α.val, simpleRelativeRoots_subset_relativeRoots tL fam.ν (hJL ha)⟩
      calc
        _ = weight hL hiL fam.ν DL J.val β (DL.realCoroot a) := by
          rw [sameTorus_realCoroot_eq fam.connectedReductive fam.maximalSplit j (fam.torus_comp J)
            D DL a α rfl]
        _ = _ := by
          rw [weight_coroot hL hiL DL hνL hJL hβ a ha,
            weight_coroot fam.connectedReductive fam.maximalSplit D fam.generic J.property hβ α ha]
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
  have hw := hcoroot (H - A) hspan
  rw [map_sub, map_sub, weight_eq_zero_of_mem_rootAnnihilator hL hiL fam.ν DL J.val β hA,
    weight_eq_zero_of_mem_rootAnnihilator fam.connectedReductive fam.maximalSplit fam.ν D J.val β hA,
    sub_zero, sub_zero] at hw
  exact hw

omit [NumberField F] in
private theorem intrinsic_tauHat_eq (DL : RelativeRootReflectionData tL)
    (S : Set Roots) (H : V T) :
    tauHat fam.connectedReductive fam.maximalSplit fam.ν D S J.val H =
      tauHat hL hiL fam.ν DL S (simpleRelativeRoots tL fam.ν) H := by
  have he : simpleRelativeRoots tL fam.ν = J.val := (fam.intrinsicStandardRootData J).2.2.1
  have hMax : IsMaximalSplitTorus tL := hiL
  change _ = tauHat hL hMax fam.ν DL S (simpleRelativeRoots tL fam.ν) H
  rw [tauHat_eq fam.connectedReductive fam.maximalSplit D S J.property,
    tauHat_eq hL hMax DL S subset_rfl, he]
  apply if_congr ?_ rfl rfl
  exact forall_congr' fun β => forall_congr' fun hβ => by
    rw [fam.intrinsic_weight_eq J D DL hβ.1 H]

end Cutoff

section Cosets

local notation "Cₘ[" S "]" => ParabolicRationalCosets F pM[S]
local notation "Cɢ[" S "]" => RelativeCosets (F := F) (i := fam.i) (ν := fam.ν) S J.val

set_option maxHeartbeats 1300000 in
private theorem relativeLevi_cosets (I : Idx) (hIJ : I ≤ J) :
    ∃ e : Cₘ[I.val] ≃ Cɢ[I.val], ∀ c : Cₘ[I.val], ∃ a : Rat, a ∈ pRat[I.val] ∧
      ((e c).out : pRat[J.val]).val.val = a.val *
        jA (c.out : AdelicGroupPoints.rationalSubgroup F M).val := by
  obtain ⟨t⟩ := fam.standardNestedLeviParabolic I J hIJ
  have hGQ : rationalImage F (t.inclusion ≫ fam.p J) = rationalImage F pG[I.val] := by
    apply rationalImage_eq_of_range_eq
    rw [t.inclusion_comp, (fam.isCompatible I).parabolic_eq,
      (Standard.isRepresentedBy_parabolicHom fam.i fam.ν I.val).2]
  have hGR : rationalImage F (fam.p J) = rationalImage F pG[J.val] := by
    apply rationalImage_eq_of_range_eq
    rw [(fam.isCompatible J).parabolic_eq, (Standard.isRepresentedBy_parabolicHom fam.i fam.ν J.val).2]
  have hMQ : rationalImage F t.p = rationalImage F pM[I.val] := by
    apply rationalImage_eq_of_range_eq
    rw [t.range_intrinsicParabolic, (fam.isCompatible I).parabolic_eq,
      (Standard.isRepresentedBy_parabolicHom tL fam.ν I.val).2]
    exact ((fam.intrinsicStandardRootData J).2.2.2 I.val hIJ).1.symm
  let f := (jA).toMonoidHom.comp (AdelicGroupPoints.rationalSubgroup F M).subtype
  have hfR (x : AdelicGroupPoints.rationalSubgroup F M) :
      f x ∈ rationalImage F pG[J.val] := by
    obtain ⟨q, hq⟩ := x.property
    change jA x.val ∈ rationalImage F pG[J.val]
    rw [← hGR, ← hq]
    exact rationalImage_comp_le (fam.l J) (fam.p J) ⟨q, rfl⟩
  have hpre (x : AdelicGroupPoints.rationalSubgroup F M) :
      f x ∈ rationalImage F pG[I.val] ↔ x ∈ parabolicRationalSubgroup F pM[I.val] := by
    obtain ⟨q, hq⟩ := x.property
    change jA x.val ∈ rationalImage F pG[I.val] ↔ _
    rw [← hGQ, ← hq, t.leviRational_mem_iff, hMQ, hq, rationalImage_eq_map]
    rfl
  have hsurj (b : AG) (hb : b ∈ rationalImage F pG[J.val]) :
      ∃ a ∈ rationalImage F pG[I.val], ∃ x, b = a * f x := by
    rw [← hGR] at hb
    obtain ⟨a, ha, q, rfl⟩ := t.exists_mul_leviRational b hb
    exact ⟨a, hGQ ▸ ha, ⟨rational F M q, ⟨q, rfl⟩⟩, rfl⟩
  let fRat := f.codRestrict Rat (fun x => rationalImage_le_rationalSubgroup pG[J.val] (hfR x))
  have hfR' (x : AdelicGroupPoints.rationalSubgroup F M) : fRat x ∈ pRat[J.val] :=
    (mem_parabolicRationalSubgroup_iff _).mpr (hfR x)
  have hpre' (x : AdelicGroupPoints.rationalSubgroup F M) :
      fRat x ∈ pRat[I.val] ↔ x ∈ parabolicRationalSubgroup F pM[I.val] :=
    (mem_parabolicRationalSubgroup_iff _).trans (hpre x)
  have hsurj' (b : Rat) (hb : b ∈ pRat[J.val]) :
      ∃ a ∈ pRat[I.val], ∃ x, b = a * fRat x := by
    obtain ⟨a, ha, x, hx⟩ := hsurj b.val ((mem_parabolicRationalSubgroup_iff b).mp hb)
    let aRat : Rat := ⟨a, rationalImage_le_rationalSubgroup pG[I.val] ha⟩
    exact ⟨aRat, (mem_parabolicRationalSubgroup_iff aRat).mpr ha, x, Subtype.ext hx⟩
  refine ⟨CosetTransfer.cosetEquiv fRat _ _ _ hfR' hpre' hsurj', fun c => ?_⟩
  obtain ⟨a, ha, h⟩ := CosetTransfer.cosetEquiv_out fRat _ _ _ hfR' hpre' hsurj' c
  exact ⟨a, ha, congrArg Subtype.val h⟩

end Cosets

private theorem rationalImage_representative (I : Idx) :
    rationalImage F pG[I.val] = rationalImage F (fam.p I) := by
  apply rationalImage_eq_of_range_eq
  rw [(fam.isCompatible I).parabolic_eq, (Standard.isRepresentedBy_parabolicHom fam.i fam.ν I.val).2]

private theorem constantTerm_representative (I : Idx) :
    subgroupConstantTerm F uG[I.val] = fam.constantTerm I :=
  fam.subgroupConstantTerm_eq_constantTerm uG[I.val] I
    (Standard.isRepresentedBy_unipotentHom fam.i fam.ν I.val).2

section ConstantTerm

variable {φ : AdelicGroupPoints F G → ℂ}

set_option maxHeartbeats 1700000 in
private theorem constantTerm_leviSlice (hc : Continuous φ)
    (hφ : ∀ a ∈ Γ[J], ∀ x, φ (a * x) = φ x) (I : Idx) (hIJ : I ≤ J)
    (k : AG) (m : AM) :
    ArthurTruncation.constantTerm F fam.i fam.ν I.val φ (jA m * k) =
      ArthurTruncation.constantTerm F tL fam.ν I.val (fun v => φ (jA v * k)) m := by
  let low := fam.intrinsicStandardFamily J
  let Iₗ := fam.intrinsicStandardIndex J I hIJ
  have hr (a : AdelicSubgroupPoints.rationalSubgroup F G rad[I]) (g : AG) :
      φ (a.val.val * g) = φ g := by
    exact hφ a.val.val (fam.rationalRadicalImage_le_of_le hIJ
      ((mem_rationalSubgroup_range_iff (fam.iU I ≫ fam.p I) a.val).mp a.property)) g
  have hn (n : U[J]) (g : AG) : φ (n.val * g) = φ g :=
    hφ n.val (Subgroup.mem_sup_left n.property) g
  have hl : subgroupConstantTerm F uM[I.val] = low.constantTerm Iₗ :=
    low.subgroupConstantTerm_eq_constantTerm uM[I.val] Iₗ
      (Standard.isRepresentedBy_unipotentHom tL fam.ν I.val).2
  rw [ArthurTruncation.constantTerm, fam.constantTerm_representative I,
    ArthurTruncation.constantTerm, hl,
    fam.intrinsicRadicalConstantTerm hIJ φ hc hr hn]
  unfold StandardParabolicFamily.constantTerm subgroupConstantTerm
  dsimp only [low, Iₗ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by simp only [map_mul, mul_assoc]

end ConstantTerm

section Slice

variable (D : RelativeRootReflectionData fam.i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
  {SR : Finset (characterLattice fam.T)} (hSR : (SR : Set (characterLattice fam.T)) = J.val)
  (Tp : V fam.T) {φ : AdelicGroupPoints F G → ℂ} (hc : Continuous φ)
  (hφ : ∀ a ∈ parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J),
    ∀ x, φ (a * x) = φ x)

private def relativeLeviSum (S L : Set Roots) (x : AG) : ℂ :=
  ∑' c : RelativeCosets (F := F) (i := fam.i) (ν := fam.ν) S L,
    let b := ((c.out : pRat[L]).val : AG)
    ArthurTruncation.constantTerm F fam.i fam.ν S φ (b * x) *
      (tauHat fam.connectedReductive fam.maximalSplit fam.ν D S L
        (height fam.maximalSplit hK hρ (b * x) - Tp) : ℂ)

include hSR hc hφ

set_option maxHeartbeats 2600000 in
/-- The relative truncation of a translated outer Levi slice uses the projected compact
and the same parameter in the common maximal split torus. -/
theorem relativeTruncation_eq_truncation_leviSlice
    (DL : RelativeRootReflectionData tL)
    (hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅)) (m : AM) (k : K) :
    relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ (jA m * k.val) =
      truncation hL hiL DL (fam.projectedLevi_isIwasawaCompact J hK) hρL Tp
        (fun v => φ (jA v * k.val)) m := by
  have hSimple : simpleFinset fam.ν hL hiL = SR := by
    ext β
    rw [mem_simpleFinset, (fam.intrinsicStandardRootData J).2.2.1, ← hSR]
    rfl
  unfold relativeTruncation truncation
  rw [hSimple]
  refine Finset.sum_congr rfl fun S hS => congrArg ((-1 : ℂ) ^ (SR.card - S.card) * ·) ?_
  change fam.relativeLeviSum D hK hρ Tp (φ := φ) (S : Set Roots) (SR : Set Roots) _ = _
  rw [hSR]
  dsimp only [relativeLeviSum]
  have hSJ : (S : Set Roots) ⊆ J.val :=
    hSR ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
  let I : Idx := ⟨S, hSJ.trans J.property⟩
  obtain ⟨e, he⟩ := fam.relativeLevi_cosets J I hSJ
  rw [← e.tsum_eq]
  refine tsum_congr fun c => ?_
  obtain ⟨a, ha, haeq⟩ := he c
  let v : AM := (c.out : AdelicGroupPoints.rationalSubgroup F M).val
  let y : AG := jA (v * m) * k.val
  have hy : ((e c).out : pRat[J.val]).val.val * (jA m * k.val) = a.val * y := by
    change _ = a.val * (jA (v * m) * k.val)
    rw [haeq, map_mul]
    simp only [mul_assoc, v]
  have hφI (b : AG) (hb : b ∈ rationalImage F pG[I.val]) (g : AG) :
      φ (b * g) = φ g :=
    hφ b (fam.rationalImage_le_parabolicQuotientSubgroup_of_le hSJ
      (fam.rationalImage_representative I ▸ hb)) g
  have hCT := constantTerm_rationalParabolic_mul fam.connectedReductive fam.maximalSplit fam.generic
    I.property hφI a.val ((mem_parabolicRationalSubgroup_iff a).mp ha) y
  have hcut := tauHat_rationalParabolic_mul fam.connectedReductive fam.maximalSplit fam.generic
    D hK hρ hSJ J.property Tp a ha y
  have hheight : height fam.maximalSplit hK hρ y =
      height hiL (fam.projectedLevi_isIwasawaCompact J hK) hρL (v * m) := by
    calc
      _ = height fam.maximalSplit hK hρ (jA (v * m)) :=
        congrArg (toA0 fam.maximalSplit.isSplitSubtorus.1 hρ)
          (hK.height_mul_right (jA (v * m)) k.property)
      _ = _ := fam.height_map_levi_eq_projected J hK hρ hiL hρL (v * m)
  rw [hy, hCT, hcut, hheight, fam.intrinsic_tauHat_eq,
    fam.constantTerm_leviSlice J hc hφ I hSJ k.val (v * m)]

set_option maxHeartbeats 2400000 in
/-- Relative truncation preserves left invariance under the outer adelic radical. -/
theorem relativeTruncation_outerRadical_mul (n : U[J]) (x : AG) :
    relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ (n.val * x) =
      relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ SR Tp φ x := by
  unfold relativeTruncation
  refine Finset.sum_congr rfl fun S hS => congrArg ((-1 : ℂ) ^ (SR.card - S.card) * ·) ?_
  change fam.relativeLeviSum D hK hρ Tp (φ := φ) (S : Set Roots) (SR : Set Roots) (n.val * x) =
    fam.relativeLeviSum D hK hρ Tp (φ := φ) (S : Set Roots) (SR : Set Roots) x
  rw [hSR]
  dsimp only [relativeLeviSum]
  refine tsum_congr fun c => ?_
  have hSJ : (S : Set Roots) ⊆ J.val :=
    hSR ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS)
  let I : Idx := ⟨S, hSJ.trans J.property⟩
  let b : pRat[J.val] := c.out
  have hb : b.val.val ∈ rationalImage F (fam.p J) := by
    rw [← fam.rationalImage_representative J]
    exact (mem_parabolicRationalSubgroup_iff b.val).mp b.property
  obtain ⟨q, hq⟩ := hb
  change map F (fam.P J) G (fam.p J) (rational F (fam.P J) q) = b.val.val at hq
  have hn := conj_mem_adelicPoints_range (fam.p J) (fam.iU J)
    (fam.isUnipotentRadical J).1.isNormal (rational F (fam.P J) q) n.property
  rw [hq] at hn
  let n' : U[J] := ⟨b.val.val * n.val * b.val.val⁻¹, hn⟩
  have he : b.val.val * (n.val * x) = n'.val * (b.val.val * x) := by
    change _ = (b.val.val * n.val * b.val.val⁻¹) * (b.val.val * x)
    group
  have hU : n'.val ∈ adelicPoints F G (SubgroupFunctor.range uG[J.val]) := by
    rw [(Standard.isRepresentedBy_unipotentHom fam.i fam.ν J.val).2,
      ← fam.range_radical_eq_standardUnipotent J]
    exact n'.property
  have hheight := ArthurTruncation.Idempotence.height_radical_mul fam.connectedReductive
    fam.maximalSplit fam.generic hK hρ J.property ⟨n'.val, hU⟩ (b.val.val * x)
  have hIJ : I ≤ J := hSJ
  have hCT := (fam.constantTerm_continuous_and_invariant hIJ hc hφ).2 n'.val
    (Subgroup.mem_sup_left (fam.radical_le_of_le hIJ _ n'.property)) (b.val.val * x)
  rw [he, hheight]
  congr 1
  change subgroupConstantTerm F uG[I.val] φ (n'.val * (b.val.val * x)) =
    subgroupConstantTerm F uG[I.val] φ (b.val.val * x)
  rw [fam.constantTerm_representative I, hCT]

end Slice

end Langlands.Global.StandardParabolicFamily
