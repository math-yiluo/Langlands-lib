import Langlands.Ngo.KostantCoordinateDilation
import Langlands.Ngo.KostantSectionProof
import Langlands.Ngo.PrincipalBorelProof
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The graded basis of the Kostant slice -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo

namespace KostantCoordinates

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

private abbrev piece (j : KostantDegree p) := principalCentralizerGrade p j.down.val
private abbrev Index := Σ j : KostantDegree p, Fin (kostantRank p j)
private abbrev vec (i : Index p) : Additive (lieKernel G k) := (kostantBasis p i.1 i.2).val

private theorem pieces (hc : principalCentralizer p = ⨆ n : ℕ, principalCentralizerGrade p n) :
    principalCentralizer p = iSup (piece p) := by
  classical
  apply le_antisymm
  · refine hc.le.trans (iSup_le fun n => ?_)
    by_cases hn : n < coxeterBound p.base - 1 + 1
    · exact le_iSup (piece p) (ULift.up ⟨n, hn⟩)
    have hbot : principalGrade p n = ⊥ := by
      rw [principalGrade, ite_eq_right (by omega)]
      refine bot_unique (iSup₂_le fun a ha => ?_)
      let := Fintype.ofFinite p.rootIndex
      have hb : (p.base.height a + 1).toNat ≤ coxeterBound p.base :=
        Finset.le_sup (f := fun j => (p.base.height j + 1).toNat) (Finset.mem_univ a)
      omega
    rw [principalCentralizerGrade, hbot, bot_inf_eq]
    exact bot_le
  · exact iSup_le fun _ => inf_le_right

private theorem rank_sum (hc : principalCentralizer p = iSup (piece p)) :
    ∑ j : KostantDegree p, kostantRank p j = Module.finrank k (principalCentralizer p) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  let d : KostantDegree p → ℤ := fun j => j.down.val
  have hd : Function.Injective d := by
    intro i j hij
    exact ULift.ext (Fin.ext (Int.ofNat_inj.mp hij))
  have hind : iSupIndep (piece p) :=
    ((iSupIndep_principalGrade p).comp hd).mono fun _ => inf_le_left
  have hu : (⨆ j ∈ (Finset.univ : Finset (KostantDegree p)), piece p j) = iSup (piece p) :=
    iSup_congr fun j => iSup_pos (Finset.mem_univ j)
  rw [hc, ← hu, Langlands.Plancherel.finrank_biSup_eq_sum hind]
  rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
private theorem span (hc : principalCentralizer p = iSup (piece p)) :
    Submodule.span k (Set.range (vec p)) = principalCentralizer p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (kostantBasis p i.1 i.2).property.2
  refine hc.le.trans (iSup_le fun j => ?_)
  intro x hx
  let z : piece p j := ⟨x, hx⟩
  have h := congrArg (piece p j).subtype ((kostantBasis p j).sum_repr z)
  rw [map_sum] at h
  change _ = x at h
  rw [← h]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, i⟩, rfl⟩)

variable (A : Type u) [CommRing A] [Algebra k A]

private abbrev vecA (i : Index p) : Additive (lieKernel G A) :=
  lieKernelMapLinear G (Algebra.ofId k A) (vec p i)

set_option maxHeartbeats 800000 in
private theorem independent (hc : principalCentralizer p = iSup (piece p)) :
    LinearIndependent A (vecA p A) := by
  classical
  have hi : LinearIndependent k (vec p) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span p hc, ← rank_sum p hc]
    simp [Index, Fintype.card_sigma]
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let b := Module.Basis.extend hi.linearIndepOn_id
  let e : Index p → hi.linearIndepOn_id.extend (Set.subset_univ _) :=
    fun i => ⟨vec p i, hi.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩
  have he : Function.Injective e := fun _ _ h => hi.injective (congrArg Subtype.val h)
  have eq : Lie.kernelBaseChangeBasis G A b ∘ e = vecA p A := by
    funext i
    rw [Function.comp_apply, Lie.kernelBaseChangeBasis_apply, Module.Basis.extend_apply_self]
  rw [← eq]
  exact (Lie.kernelBaseChangeBasis G A b).linearIndependent.comp _ he

private theorem vector_sum (v : KostantTuple p A) :
    kostantVector p v = lieKernelMapLinear G (Algebra.ofId k A) (principalMinus p) +
      ∑ i : Index p, v i.1 i.2 • vecA p A i := by
  rw [Fintype.sum_sigma]
  rfl

set_option maxHeartbeats 1000000 in
private theorem slice_bijective (hc : principalCentralizer p = iSup (piece p)) :
    Function.Bijective (fun v : KostantTuple p A =>
      (⟨kostantVector p v, kostantVector_mem p v⟩ : {ξ // InKostantSlice p ξ})) := by
  constructor
  · intro v w h
    have hvw : kostantVector p v = kostantVector p w := congrArg Subtype.val h
    rw [vector_sum, vector_sum] at hvw
    funext j i
    exact (Fintype.linearIndependent_iffₛ.mp (independent p A hc))
      (fun l => v l.1 l.2) (fun l => w l.1 l.2) (add_left_cancel hvw) ⟨j, i⟩
  · rintro ⟨x, hx⟩
    have h : x - lieKernelMapLinear G (Algebra.ofId k A) (principalMinus p) ∈
        Submodule.span A (Set.range (vecA p A)) := by
      refine Submodule.span_le.mpr ?_ hx
      rintro _ ⟨y, hy, rfl⟩
      rw [← span p hc] at hy
      rw [show Set.range (vecA p A) =
        lieKernelMapLinear G (Algebra.ofId k A) '' Set.range (vec p) from Set.range_comp _ _]
      exact Lie.lieKernelMapLinear_mem_span_image G A _ hy
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp h
    refine ⟨fun j i => c ⟨j, i⟩, Subtype.ext ?_⟩
    change kostantVector p (fun j i => c ⟨j, i⟩) = x
    rw [vector_sum]
    exact (congrArg (_ + ·) hc').trans (add_sub_cancel _ _)

end KostantCoordinates

open KostantCoordinates

set_option maxHeartbeats 1500000 in
private theorem coordinates_of_slice {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (hg : principalCentralizer p = iSup (piece p)) (δ : ToralDilation k p.rootDatum) :
    IsKostantCoordinates p χ δ := by
  intro A _ _
  constructor
  · let f := fun v : KostantTuple p A =>
      (⟨kostantVector p v, kostantVector_mem p v⟩ : {ξ // InKostantSlice p ξ})
    have hf : Function.Bijective f := slice_bijective p A hg
    have heq : kostantPoint p χ (A := A) = (hε.sliceEquiv A) ∘ f := rfl
    rw [heq]
    exact (hε.sliceEquiv A).bijective.comp hf
  · intro t v
    exact kostantPoint_dilate hχ δ t v

set_option maxHeartbeats 1500000 in
theorem kostantCoordinates : KostantCoordinatesStatement.{u} := by
  intro k _ G _ p hc χ hχ δ
  have h := (principalBorelDecomposition k G p hc).2.2.2
  have hpieces := pieces p h.1
  obtain ⟨ε, hε⟩ := (kostantSection k G p hc χ hχ).exists
  exact ⟨coordinates_of_slice hχ hε hpieces δ, (rank_sum p hpieces).trans h.2.1⟩

end Langlands.Ngo
