import Langlands.Ngo.Hitchin.PicardModel.CongruenceChart
import Mathlib.AlgebraicGeometry.Properties

/-! # Choosing a single closed mark on an integral base -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme.Dilatation (quotientBase)

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {S : Scheme.{u}} {J K : Over S} {i : J ⟶ K}

private theorem common_ideal {α : Type v} [Finite α] (I : α → S.IdealSheafData)
    (x : S) (hx : ∀ j, x ∉ (I j).support) :
    ∃ A : S.IdealSheafData, x ∉ A.support ∧ ∀ j, A ≤ I j := by
  classical
  let := Fintype.ofFinite α
  suffices ∀ t : Finset α, ∃ A : S.IdealSheafData, x ∉ A.support ∧ ∀ j ∈ t, A ≤ I j by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨⊤, fun h => h, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨A, ha, ht⟩ := ih
    refine ⟨I a * A, fun h => Or.elim h (hx a) ha, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Scheme.IdealSheafData.le_def.mpr (fun _ => Ideal.mul_le_left)
    · exact le_trans (Scheme.IdealSheafData.le_def.mpr (fun _ => Ideal.mul_le_right)) (ht j hj)

private theorem mem_generic [IsIntegral S] {V : Set S} (hV : IsOpen V) (hn : V.Nonempty) :
    genericPoint S ∈ V := (genericPoint_spec S).mem_open_set_iff hV |>.mpr (by simpa using hn)

variable [IsIntegral S] [QuasiSeparatedSpace S]

private theorem avoids_generic {R : Type u} [CommRing R]
    (b : Spec (.of R) ⟶ S) [IsOpenImmersion b] (r : R) (n : ℕ)
    (hn : (PrimeSpectrum.basicOpen r).carrier.Nonempty) :
    genericPoint S ∉ (quotientBase (Ideal.span {r ^ n}) ≫ b).ker.support := by
  let D : Set (Spec (.of R)) := (PrimeSpectrum.basicOpen r).carrier
  have ho : IsOpen (b '' D) := b.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen r).isOpen
  have hg := mem_generic ho (hn.image b)
  change genericPoint S ∉ ((quotientBase (Ideal.span {r ^ n}) ≫ b).ker.support : Set S)
  rw [Scheme.Hom.support_ker]
  intro h
  obtain ⟨_, ⟨x, hx, rfl⟩, y, hy⟩ := mem_closure_iff.mp h _ ho hg
  have he : quotientBase (Ideal.span {r ^ n}) y = x := b.isOpenEmbedding.injective hy
  rw [← he] at hx
  have hp := (PrimeSpectrum.le_basicOpen_pow r n) hx
  apply (PrimeSpectrum.mem_basicOpen _ _).mp hp
  change Ideal.Quotient.mk (Ideal.span {r ^ n}) (r ^ n) ∈ PrimeSpectrum.asIdeal y
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
  exact Ideal.zero_mem _

variable [IsAffineHom J.hom] [IsAffineHom K.hom] [Flat J.hom] [LocallyOfFiniteType J.hom]

private theorem local_mark {R : Type u} [CommRing R] (b : Spec (.of R) ⟶ S)
    [IsOpenImmersion b] [Nonempty (Spec (.of R))] {V : S.Opens} (hn : (V : Set S).Nonempty)
    (h : BijectiveOn V i) :
    ∃ (W : Scheme.{u}) (w : W ⟶ Spec (.of R)), genericPoint S ∉ (w ≫ b).ker.support ∧
      Lifting w ((Over.pullback b).map i) := by
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp (isIntegral_of_isOpenImmersion b)
  obtain ⟨x, hx⟩ := mem_generic b.isOpenEmbedding.isOpen_range (Set.range_nonempty b)
  have hxV : x ∈ b ⁻¹' (V : Set S) := by rw [Set.mem_preimage, hx]; exact mem_generic V.isOpen hn
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (V.isOpen.preimage b.continuous) x hxV
  have hr0 : r ≠ 0 := fun he => (PrimeSpectrum.mem_basicOpen _ _).mp hr (he.symm ▸ Ideal.zero_mem _)
  have : IsAffine ((Over.pullback b).obj J).left := inferInstanceAs (IsAffine (pullback J.hom b))
  have : IsAffine ((Over.pullback b).obj K).left := inferInstanceAs (IsAffine (pullback K.hom b))
  have : Flat ((Over.pullback b).obj J).hom := inferInstanceAs (Flat (pullback.snd J.hom b))
  have : LocallyOfFiniteType ((Over.pullback b).obj J).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd J.hom b))
  obtain ⟨n, hL⟩ := affine_lift hr0 (h.chart b hsub)
  exact ⟨_, _, avoids_generic b r n ⟨x, hr⟩, hL.all⟩

/-- A single closed subscheme avoiding the generic point suffices for unique lifting
on all flat tests. -/
theorem exists_mark [CompactSpace S] {V : S.Opens} (hn : (V : Set S).Nonempty)
    (h : BijectiveOn V i) :
    ∃ A : S.IdealSheafData, genericPoint S ∉ A.support ∧ Lifting A.subschemeι i := by
  let 𝒰 := S.affineCover.finiteSubcover
  have hl (j : 𝒰.I₀) : ∃ (W : Scheme.{u}) (w : W ⟶ 𝒰.X j),
      genericPoint S ∉ (w ≫ 𝒰.f j).ker.support ∧ Lifting w ((Over.pullback (𝒰.f j)).map i) := by
    let R := S.affineOpenCover.X (S.affineCover.idx j.val)
    have : Nonempty (Spec (CommRingCat.of R)) := ⟨(S.affineCover.covers j.val).choose⟩
    exact local_mark (R := R) (𝒰.f j) hn h
  choose W w hw hlift using hl
  obtain ⟨A, ha, hA⟩ := common_ideal (fun j => (w j ≫ 𝒰.f j).ker) _ hw
  refine ⟨A, ha, of_charts 𝒰 fun j => ?_⟩
  have hj : A.subschemeι.ker ≤ (w j ≫ 𝒰.f j).ker := by rw [A.ker_subschemeι]; exact hA j
  exact ⟨W j, w j, IsClosedImmersion.lift _ _ hj, IsClosedImmersion.lift_fac _ _ hj, hlift j⟩

end Langlands.Ngo.Hitchin.CongruenceLift
