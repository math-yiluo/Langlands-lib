import Langlands.Automorphic.InducedReciprocityMackeyCompositum
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferContainedCase
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferNonContainedCase

/-! # Weak base change of a monomial class along a prime cyclic step, from Mackey constituents

Let `π` over `F` be a weak automorphic induction of a regular unitary Hecke character `ξ`
of `D`, and let `E / F` be Galois of prime degree `ℓ`, all inside the Galois extension
`L / F`. If for every `g ∈ W_{L/F}` a unitarizable cuspidal class over `E` is weakly
associated with the Mackey constituent at `g` of the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)`, then the isobaric sum of these classes over a set of
representatives of `W_{L/D} \ W_{L/F} / W_{L/E}` is a weak base change of `π`. There are `1`
or `ℓ` representatives, and all the classes have the same rank.
-/

noncomputable section

set_option autoImplicit false

universe uW uP

open Langlands.Geometric.General in
/-- If `H ≤ K` and `K` is normal, the double cosets `H \ G / K` are the cosets of `K`. -/
theorem DoubleCoset.nat_card_quotient_of_le_of_normal {G : Type*} [Group G]
    {H K : Subgroup G} [K.Normal] (hHK : H ≤ K) :
    Nat.card (DoubleCoset.Quotient (H : Set G) K) = K.index := by
  let e : DoubleCoset.Quotient (H : Set G) K ≃ G ⧸ K :=
    Quotient.congrRight fun a b => by
      rw [DoubleCoset.rel_iff, QuotientGroup.leftRel_apply]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hc : a⁻¹ * x * a⁻¹⁻¹ ∈ K := Subgroup.Normal.conj_mem inferInstance x (hHK hx) a⁻¹
        rw [inv_inv] at hc
        have : a⁻¹ * (x * a * y) = (a⁻¹ * x * a) * y := by group
        rw [this]
        exact K.mul_mem hc hy
      · intro hab
        exact ⟨1, H.one_mem, a⁻¹ * b, hab, by group⟩
  rw [Subgroup.index, Nat.card_congr e]

namespace Langlands.Global.GeneralPosition

/-- For `K` normal, the subgroups `g H g⁻¹ ∩ K` of `K` all have the same index. -/
theorem index_conjugate_subgroupOf_of_normal {G : Type*} [Group G] (H K : Subgroup G)
    [K.Normal] (g : G) :
    ((conjugate H g).subgroupOf K).index = (H.subgroupOf K).index := by
  have hcomap : (conjugate H g).subgroupOf K =
      (H.subgroupOf K).comap (MulAut.conjNormal (H := K) g⁻¹).toMonoidHom := by
    ext k
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.mem_comap,
      Subgroup.mem_subgroupOf]
    change g⁻¹ * (k : G) * g⁻¹⁻¹ ∈ H ↔ ((MulAut.conjNormal (H := K) g⁻¹ k : K) : G) ∈ H
    rw [MulAut.conjNormal_apply]
  rw [hcomap]
  exact Subgroup.index_comap_of_surjective _ (MulAut.conjNormal g⁻¹).surjective

end Langlands.Global.GeneralPosition

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global Langlands.Global.GeneralPosition FiniteRepresentation

attribute [local instance] relativeGaloisTopology

section Step

open Langlands.Automorphic CuspidalOperatorRealization LocalFactor.CommonClosure

variable (c : FundamentalClass.ClassFamily.{0}) (F E D L : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Field D] [NumberField D]
  [Field L] [NumberField L] [Algebra F E] [Algebra F D] [Algebra F L]
  [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]
  [IsGalois F E] [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- The image of `W_{L/E}` in `W_{L/F}` is normal when `E / F` is Galois. -/
theorem normal_range_restrictionInclusion :
    ((restrictionInclusion c F L E h).toMonoidHom.range).Normal :=
  ⟨fun k hk w => conj_mem_range_restrictionInclusion c F L h E w k hk⟩

/-- All Mackey constituents of the restriction to `W_{L/E}` of a reciprocity induction from
`W_{L/D}` have the same dimension. -/
theorem rank_mackeyReciprocityConstituent (ξ : HeckeCharacter D)
    (g : RelativeWeilGroup c F L) :
    (mackeyReciprocityConstituent.{uW} c F E D L h ξ g).rank =
      (mackeyReciprocityConstituent.{uW} c F E D L h ξ 1).rank := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  have := normal_range_restrictionInclusion c F E L h
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let K := (restrictionInclusion c F L E h).toMonoidHom.range
  have hNH : ideleClassSubgroup c F L ≤ H := by
    rintro _ ⟨a, rfl⟩
    exact ⟨inclusion c D L a, restrictionInclusion_inclusion c F L D h a⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le hNH
  have hr : ∀ g' : RelativeWeilGroup c F L,
      (mackeyReciprocityConstituent.{uW} c F E D L h ξ g').rank =
        ((conjugate H g'⁻¹).subgroupOf K).index *
          (characterLine.{0, uW} (rangeReciprocityCharacter c F D L h ξ)).rank := by
    intro g'
    exact rank_induce _ _
  rw [hr, hr, index_conjugate_subgroupOf_of_normal, index_conjugate_subgroupOf_of_normal]

/-- If the image of `E` lies in that of `D`, there are `[E : F]` double cosets
`W_{L/D} \ W_{L/F} / W_{L/E}`; otherwise there is one. -/
theorem nat_card_doubleCoset_eq_one_or_finrank (hprime : (Module.finrank F E).Prime) :
    Nat.card (DoubleCoset.Quotient
        ((restrictionInclusion c F L D h).toMonoidHom.range : Set (RelativeWeilGroup c F L))
        (restrictionInclusion c F L E h).toMonoidHom.range) = 1 ∨
      Nat.card (DoubleCoset.Quotient
        ((restrictionInclusion c F L D h).toMonoidHom.range : Set (RelativeWeilGroup c F L))
        (restrictionInclusion c F L E h).toMonoidHom.range) = Module.finrank F E := by
  classical
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  have := normal_range_restrictionInclusion c F E L h
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let K := (restrictionInclusion c F L E h).toMonoidHom.range
  by_cases hED : ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e
  · right
    have hHK : H ≤ K := by
      intro t ht
      change t ∈ (restrictionInclusion c F L D h).toMonoidHom.range at ht
      change t ∈ (restrictionInclusion c F L E h).toMonoidHom.range
      rw [range_restrictionInclusion, Subgroup.mem_comap, mem_range_restrictScalarsHom_iff]
        at ht ⊢
      intro e
      obtain ⟨d, hd⟩ := hED e
      rw [← hd, ht]
    rw [DoubleCoset.nat_card_quotient_of_le_of_normal hHK]
    exact index_range_restrictionInclusion c F E L h
  · left
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun q q' => ?_⟩, ⟨DoubleCoset.mk H K 1⟩⟩
    have hone : ∀ q : DoubleCoset.Quotient (H : Set (RelativeWeilGroup c F L)) K,
        q = DoubleCoset.mk H K 1 := by
      intro q
      rw [← DoubleCoset.out_eq' q, DoubleCoset.eq]
      obtain ⟨a, ha, b, hb, hab⟩ :=
        exists_mul_eq_of_not_forall_mem_range c F E D L h hprime hED q.out
      exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, by rw [← hab]; group⟩
    exact (hone q).trans (hone q').symm

/-- **The step.** Let `π` over the totally complex field `F` be a weak automorphic induction
of a regular unitary Hecke character `ξ` of `D`, and let `E / F` be Galois of prime degree.
If for every `g ∈ W_{L/F}` the unitarizable cuspidal class `πE g` over `E` is weakly
associated with the Mackey constituent at `g` of the restriction to `W_{L/E}` of
`Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)`, then for representatives `x` of the double cosets
`W_{L/D} \ W_{L/F} / W_{L/E}`, of which there are `1` or `[E : F]`, the isobaric sum of the
`πE (x i)` is a unitary weak base change of `π`, and the `πE (x i)` have the same rank. -/
theorem exists_isWeakBaseChangeOf_mackeyConstituents [NumberField.IsTotallyComplex F]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (hc : IsArithmeticClassFamily c) (hprime : (Module.finrank F E).Prime)
    (ξ : HeckeCharacter D) (hreg : Harris.IsRelativelyRegular F ξ) (hξ : ξ.IsUnitary)
    {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    (πE : RelativeWeilGroup c F L → PositiveRankCuspidalClass E)
    (hπE : ∀ g, letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
      IsWeaklyAssociatedClass.{0, uW, uP}
        (mackeyReciprocityConstituent.{uW} c F E D L h ξ g) (πE g).2)
    (hU : ∀ g, (πE g).2.toOperatorClass.IsUnitarizable) :
    ∃ (k : ℕ) (x : Fin k → RelativeWeilGroup c F L),
      (k = 1 ∨ k = Module.finrank F E) ∧
      (∀ i j, (πE (x i)).1 = (πE (x j)).1) ∧
      IsobaricData.IsUnitary (Finset.univ.val.map (fun i => πE (x i)) : IsobaricData E) ∧
      IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP}
        (Finset.univ.val.map (fun i => πE (x i)))
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) := by
  classical
  let _ : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let _ : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  let ι := (restrictionInclusion c F L E h).toMonoidHom
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let I := inducedReciprocityRepresentation.{0, uW} c F D L h ξ
  obtain ⟨k, x, hx, -, ⟨eA⟩⟩ :=
    exists_mackey_reciprocity_decomposition.{uW} c F E D L h ξ hreg hξ
  set A := fun i => mackeyReciprocityConstituent.{uW} c F E D L h ξ (x i) with hAdef
  have hcard : k = Nat.card (DoubleCoset.Quotient (H : Set (RelativeWeilGroup c F L)) ι.range) := by
    have := Nat.card_eq_of_bijective _ hx
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hk : NeZero k := by
    obtain ⟨i, -⟩ := hx.2 (DoubleCoset.mk H ι.range 1)
    exact NeZero.of_pos i.pos
  have hassoc : ∀ i, IsWeaklyAssociatedClass.{0, uW, uP} (A i) (πE (x i)).2 :=
    fun i => hπE (x i)
  have hsum := isWeaklyAssociatedIsobaric_directSum (fun i => πE (x i)) A hassoc
  have hIπ : IsWeaklyAssociatedClass.{0, uW, uP} I π :=
    weakInductionAssociation.{0, uW, uP} c hc h F D L π ξ hπ
  have hIiso : IsWeaklyAssociatedIsobaric.{0, uW, uP} I
      (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) :=
    (isWeaklyAssociatedIsobaric_ofCuspidal_iff I π).mpr hIπ
  have hrank : ∀ g, (mackeyReciprocityConstituent.{uW} c F E D L h ξ g).rank = (πE g).1 + 1 :=
    fun g => by
      obtain ⟨s, -, -, hr, -⟩ := hπE g
      exact hr
  refine ⟨k, x, ?_, fun i j => ?_, ?_, ?_⟩
  · rw [hcard]
    exact nat_card_doubleCoset_eq_one_or_finrank c F E D L h hprime
  · have hi := hrank (x i)
    have hj := hrank (x j)
    rw [rank_mackeyReciprocityConstituent] at hi hj
    omega
  · intro d hd
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hd
    exact hU (x i)
  · exact IsWeaklyAssociatedIsobaric.isWeakBaseChangeOf_of_restrict localRelativeWeilMapTower h
      hIiso (hsum.of_equiv eA.symm)

end Step

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
