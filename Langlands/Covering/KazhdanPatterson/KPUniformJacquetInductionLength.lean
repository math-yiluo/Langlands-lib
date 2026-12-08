import Langlands.Covering.KazhdanPatterson.CoverCuspidalSupportReduction
import Langlands.Covering.KazhdanPatterson.KPFullLeviShape
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionCount
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Classification.TwoSourceShuffleLabels
import Langlands.Representation.Geometric.BlockDivisibility

/-! # Length of a uniform Jacquet module of covered induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric (blockWeyl IsMinimalRepresentative)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

/-- The minimal representatives for induction from `J` and Jacquet restriction to `I` for
which the inverse permutation takes each `I`-block into one `J`-block. -/
def KPWholeTargetRepresentatives {r : ℕ} (I J K : Finset (Fin (r - 1))) :=
  {w : KPLeviMinimalReps J I K // BlocksInto I J w.val⁻¹}

instance {r : ℕ} (I J K : Finset (Fin (r - 1))) : Finite (KPWholeTargetRepresentatives I J K) :=
  Subtype.finite

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conjugation_mem_iff {Iw Jw : Finset (Fin (r - 1))} {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw)
    (x : σ.Extension) : x ∈ kpStandardLevi σ Iw ↔ g * x * g⁻¹ ∈ kpStandardLevi σ Jw := by
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using (hg (g * x * g⁻¹)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem geometric_target_eq_of_blocksInto {I J Iw Jw : Finset (Fin (r - 1))}
    {w : Equiv.Perm (Fin r)} (hw : IsMinimalRepresentative (kpRootShape r J) (kpRootShape r I) w)
    (hs : BlocksInto I J w⁻¹) {g : σ.Extension} (hgw : projection σ g = permutation r F w)
    (hIw : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Iw ↔
      x ∈ kpStandardLevi σ J ∧ g * x * g⁻¹ ∈ kpStandardLevi σ I)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw) :
    Jw = I := by
  have hw' : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w⁻¹ := ⟨hw.2, hw.1⟩
  apply eq_of_forall_mem_kpStandardLevi_iff σ
  intro x
  rw [hg, hIw]
  have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rw [he]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  have hshape := (mem_conjugateRoots_levi_iff hw' hs (projection σ (g⁻¹ * x * g)))
  have hproj : (permutation r F w⁻¹)⁻¹ * projection σ (g⁻¹ * x * g) *
      permutation r F w⁻¹ = projection σ x := by
    have hgw' : projection σ g⁻¹ = permutation r F w⁻¹ := by
      rw [map_inv, hgw, GeneralLinear.permutation_inv]
    rw [← hgw', ← map_inv, ← map_mul, ← map_mul, inv_inv, he]
  rw [hproj] at hshape
  exact kpStandardLevi_mono σ (conjugateRoots_subset hs) (hshape.mpr hx)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem geometric_target_eq_of_source_subset {I Iw Jw : Finset (Fin (r - 1))}
    (hI : I ⊆ Iw) (hJw : Jw ⊆ I) {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hgw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw) :
    Jw = I := by
  obtain ⟨⟨v, hv⟩⟩ := levisAssociated_of_kpWeylAssociate σ Iw Jw g ⟨w, hgw⟩ hg
  have hlen := CuspidalSupport.TotalConjugatingCount.length_eq hv
  by_contra hne
  have hlt := CuspidalSupportReduction.kpRootShape_length_lt (lt_of_le_of_ne hJw hne)
  have hle : (kpRootShape r Iw).length ≤ (kpRootShape r I).length := by
    obtain he | hlt := eq_or_lt_of_le hI
    · rw [he]
    · exact (CuspidalSupportReduction.kpRootShape_length_lt hlt).le
  exact (not_lt_of_ge (hlen ▸ hle)) hlt

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem geometric_source_eq_of_uniform_target {I Iw : Finset (Fin (r - 1))}
    {d : ℕ} (hI : ∀ i, (kpRootShape r I).size i = d)
    {w : Equiv.Perm (Fin r)} {g : σ.Extension} (hgw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw) :
    Iw = I := by
  have hgw' : projection σ g⁻¹ = permutation r F w⁻¹ := by
    rw [map_inv, hgw, GeneralLinear.permutation_inv]
  obtain ⟨⟨v, hv⟩⟩ := levisAssociated_of_kpWeylAssociate σ I Iw g⁻¹ ⟨w⁻¹, hgw'⟩
    (fun x => by simpa only [inv_inv] using conjugation_mem_iff σ hg x)
  exact (BlockShape.leviRootSubsetEquiv r).symm.injective
    (Geometric.eq_shape_of_uniform_conjugatesLevi hI hv).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem blocksInto_of_geometric_target_eq {I J Iw : Finset (Fin (r - 1))} (hIw : Iw ⊆ J)
    {w : Equiv.Perm (Fin r)} {g : σ.Extension} (hgw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw) :
    BlocksInto I J w⁻¹ := by
  have hgw' : projection σ g⁻¹ = permutation r F w⁻¹ := by
    rw [map_inv, hgw, GeneralLinear.permutation_inv]
  have hb := blocksInto_of_kpStandardLevi_conj σ hgw'
    (fun x => by simpa only [inv_inv] using conjugation_mem_iff σ hg x)
  exact fun a b hab => kpBlock_eq_of_subset hIw (hb a b hab)

private theorem repLength_of_geometric_grade_at_uniform_roots
    {I J Iw Jw : Finset (Fin (r - 1))} (h : I ⊆ J) (hIw : Iw ⊆ J) (hJw : Jw ⊆ I)
    (hi : Iw = I) (hj : Jw = I) {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw)
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (ht : letI := D.topology; ((kpLeviJacquet σ D hn h).obj τ).IsIrreducible) :
    letI := D.topology
    repLength ((kpLeviInduction σ D hn hJw).obj
      ((conjugationFunctor g hg).obj ((kpLeviJacquet σ D hn hIw).obj τ))).representation = 1 := by
  cases hi
  cases hj
  let _ : TopologicalSpace σ.Extension := D.topology
  apply repLength_eq_one_iff.mpr
  let X := (conjugationFunctor g hg).obj ((kpLeviJacquet σ D hn h).obj τ)
  exact (isIrreducible_iff_of_equiv (SmoothRep.equivOfIso (kpLeviInduction_identityIso σ D hn I X))).mpr
    ((isIrreducible_conjugationFunctor_obj_iff g hg _).mpr ht)

set_option maxHeartbeats 1500000 in
/-- For `I ⊆ J ⊆ K`, suppose the `I`-blocks have the same size, `τ` is a subquotient of
induction of a cuspidal representation from `I` to `J`, and `r_I^J τ` is irreducible.
Then `r_I^K (i_J^K τ)` has length equal to the number of minimal representatives that take
whole `I`-blocks back into `J`-blocks. -/
theorem kpLeviJacquet_induction_uniform_length {I J K : Finset (Fin (r - 1))}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) {d : ℕ} (hd : 0 < d)
    (hI : ∀ i, (kpRootShape r I).size i = d)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hτ : letI := D.topology; τ.IsSubquotient ((kpLeviInduction σ D hn hIJ).obj A))
    (ht : letI := D.topology; ((kpLeviJacquet σ D hn hIJ).obj τ).IsIrreducible) :
    letI := D.topology
    repLength ((kpLeviJacquet σ D hn (hIJ.trans hJK)).obj
      ((kpLeviInduction σ D hn hJK).obj τ)).representation =
      (Nat.card (KPWholeTargetRepresentatives I J K) : ℕ∞) := by
  classical
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨m, s, e, hgrade⟩ := kpLeviGeometricLemma F r n σ D hn J I K hJK (hIJ.trans hJK) τ
  have hlen (j : Fin m) : repLength (s.gradedRepresentation j).ρ =
      (if BlocksInto I J (e j).val⁻¹ then 1 else 0 : ℕ) := by
    obtain ⟨Iw, Jw, hIw, hJw, g, -, hgw, hinter, hg, ⟨E⟩⟩ := hgrade j
    change repLength (s.smoothGradedObject j).representation = _
    rw [repLength_congr (SmoothRep.equivOfIso E)]
    by_cases hw : BlocksInto I J (e j).val⁻¹
    · have hJw' := geometric_target_eq_of_blocksInto σ (e j).property.1 hw hgw hinter hg
      have hg' (x : σ.Extension) : x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw := by
        rw [← hJw']
        exact hg x
      have hIw' := geometric_source_eq_of_uniform_target σ hI hgw hg'
      simpa only [ite_eq_left hw, Nat.cast_one] using
        repLength_of_geometric_grade_at_uniform_roots σ D hn hIJ hIw hJw hIw' hJw' hg τ ht
    · let R := kpLeviJacquet σ D hn hIw
      have hz : Subsingleton (R.obj τ) := by
        apply not_nontrivial_iff_subsingleton.mp
        intro hne
        have hs := ExactSmoothTransport.map_isSubquotient R (kpLeviJacquet_isExact σ D hn hIw) hτ
        obtain ⟨hsub, _⟩ := kpUniformJacquet_detects_nontrivial σ D hn kpLeviCuspidalGeometricLemma
          kpLeviParabolicStages I Iw J hIJ hIw hd hI A hA (R.obj τ) hs hne
        have hJw' := geometric_target_eq_of_source_subset σ hsub hJw hgw hg
        have hg' (x : σ.Extension) : x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw := by
          rw [← hJw']
          exact hg x
        exact hw (blocksInto_of_geometric_target_eq σ hIw hgw hg')
      let C := (conjugationFunctor g hg).obj (R.obj τ)
      let _ : Subsingleton C := hz
      let Ind := kpLeviInduction σ D hn hJw
      have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hJw
        ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 Jw I hJw)
      have hz' := ExactFunctorIrreducibility.obj_subsingleton Ind hInd C
      simpa only [ite_eq_right hw, Nat.cast_zero] using repLength_eq_zero_iff.mpr hz'
  rw [repLength_eq_sum_of_filtration s]
  simp only [hlen, ← Nat.cast_sum]
  congr 1
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)

end Cover

/-- For two source blocks of sizes `a * d` and `b * d`, the permutations that send whole
uniform target blocks back to source blocks are indexed by the `a`-element subsets of the
`a + b` target blocks. -/
theorem card_kpWholeTargetRepresentatives_two_blocks {a b d : ℕ} (hd : 0 < d)
    {I J : Finset (Fin ((a + b) * d - 1))}
    (hI : kpRootShape ((a + b) * d) I = BlockShape.uniform (a + b) d hd)
    (h₂ : (kpRootShape ((a + b) * d) J).length = 2)
    (h₀ : (kpRootShape ((a + b) * d) J).size (Fin.cast h₂.symm 0) = a * d)
    (h₁ : (kpRootShape ((a + b) * d) J).size (Fin.cast h₂.symm 1) = b * d) :
    Nat.card (KPWholeTargetRepresentatives I J Finset.univ) = (a + b).choose a := by
  let B := kpRootShape ((a + b) * d) J
  let C := BlockShape.uniform (a + b) d hd
  have hfull (w : Equiv.Perm (Fin ((a + b) * d))) :
      w ∈ blockWeyl (kpRootShape ((a + b) * d) Finset.univ) := fun k => by
    have hlen := kpRootShape_univ_length k.pos
    apply Fin.ext
    have h₁ := (Geometric.blockIndex (kpRootShape ((a + b) * d) Finset.univ) (w k)).isLt
    have h₂ := (Geometric.blockIndex (kpRootShape ((a + b) * d) Finset.univ) k).isLt
    omega
  have hmin (w : Equiv.Perm (Fin ((a + b) * d))) :
      IsMinimalRepresentative B (kpRootShape ((a + b) * d) I) w ↔
        IsMinimalRepresentative B C w := by
    rw [hI]
  have hblocks (w : Equiv.Perm (Fin ((a + b) * d))) :
      BlocksInto I J w⁻¹ ↔ Classification.ShuffleRefinement.TargetBlocksContained B C w := by
    unfold BlocksInto kpBlock Classification.ShuffleRefinement.TargetBlocksContained
    rw [hI]
    rfl
  let e : KPWholeTargetRepresentatives I J Finset.univ ≃
      Classification.ShuffleRefinement.WholeTargetRepresentatives hd B :=
    { toFun := fun w => ⟨⟨w.val.val, (hmin _).mp w.val.property.1⟩, (hblocks _).mp w.property⟩
      invFun := fun w => ⟨⟨w.val.val, (hmin _).mpr w.val.property, hfull _⟩, (hblocks _).mpr w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans
    (Classification.ShuffleRefinement.card_wholeTargetRepresentatives hd B h₂ h₀ h₁)

end Langlands.KazhdanPatterson
