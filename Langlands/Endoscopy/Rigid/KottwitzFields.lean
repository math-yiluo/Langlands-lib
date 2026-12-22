import Langlands.Endoscopy.Rigid.RegularTorus
import Langlands.Endoscopy.Rigid.KottwitzLevel
import Langlands.GroupScheme.Torus.FixedFieldSplitting
import Langlands.Algebra.BrauerComparison.SeparableFiniteStages

/-! # Splitting fields and change of level for the Newton restriction -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open StarActionFiniteStage LocalDuality GaloisCohomology BrauerComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {N M : OpenNormalSubgroup Gal(K/F)}

namespace KottwitzFields

variable [IsSepClosure F K]

/-- Character descent through a finite splitting field, for an arbitrary separable closure. -/
private theorem of_fixed (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E]
    (h : ∀ g ∈ E.fixingSubgroup, ∀ χ : characterLattice (baseChanged F K T),
      characterLattice.galoisRepresentation F K T g χ = χ) :
    IsSplitTorus (baseChanged F E T).toGrp := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨E₀, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside K T.toGrp hT
  let L : IntermediateField F K := E ⊔ E₀
  have hEL : E ≤ L := le_sup_left
  have hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le (le_sup_right : E₀ ≤ L) hsplit
  have : FiniteDimensional F L := inferInstance
  have : IsGalois F L := inferInstance
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite F E L
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have hc : algebraBaseMap E L ≫ algebraBaseMap F E = algebraBaseMap F L :=
    Lie.algebraBaseMap_tower (k := F) (K := E) (L := L)
  apply IsSplitTorus.of_galoisFixedCharacters (k := E) (L := L)
  · exact IsSplitTorus.of_iso (groupTowerIsoOf _ _ _ hc T.toGrp).symm hL
  · intro σ χ
    obtain ⟨χ', rfl⟩ := (characterLattice.congr
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc)).surjective χ
    let g : L ≃ₐ[F] L := σ.restrictScalars F
    obtain ⟨g', hg'⟩ := (AlgEquiv.restrictNormalHom_surjective K :
      Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) L)) g
    have hg'r : g'.restrictNormal L = g := hg'
    have hfixE : g' ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have e1 := AlgEquiv.restrictNormal_commutes g' L ⟨x, hEL hx⟩
      rw [hg'r] at e1
      have e2 : g ⟨x, hEL hx⟩ = ⟨x, hEL hx⟩ := σ.commutes ⟨x, hx⟩
      rw [e2] at e1
      exact e1.symm
    have hinj : Function.Injective (fun c : characterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T) =>
        (characterTowerEquiv F L K T).symm (characterLattice.baseChange (algebraBaseMap L K)
          ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T) c)) :=
      (characterTowerEquiv F L K T).symm.injective.comp
        (hL.characterLattice_baseChange_bijective (algebraBaseMap L K) _).injective
    have hfixL : characterLattice.galoisRepresentation F L T g χ' = χ' := by
      apply hinj
      have e := characterLattice.towerExtension_restrictNormal (k := F) (K := L) (E := K) g' χ'
      rw [hg'r] at e
      simp only
      rw [e, h g' hfixE]
    have key := characterLattice.galoisRepresentation_scalarExtension hc T σ χ'
    change characterLattice.galoisRepresentation E L _ σ
        ((towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc).inv ≫ χ') =
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc).inv ≫ χ'
    rw [← key]
    exact congrArg _ hfixL

/-- A splitting level in the cocharacter sense gives an actual splitting field. -/
theorem split (hS : IsTorus S.toGrp) (hs : SplitsAt S N) :
    IsSplitTorus (baseChanged F (galoisFixedStage F K N) S).toGrp := by
  apply of_fixed S hS (galoisFixedStage F K N).toIntermediateField
  intro σ hσ χ
  change σ ∈ (IntermediateField.fixedField N.toSubgroup).fixingSubgroup at hσ
  rw [fixingSubgroup_fixedField_openSubgroup N.toOpenSubgroup] at hσ
  have hK : IsSplitTorus (baseChanged F K S).toGrp :=
    AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure S hS
  apply hK.isPerfPair_latticePairing.bijective_left.injective
  apply LinearMap.ext
  intro y
  have he := latticePairing_galoisRepresentation F K S σ χ y
  rw [hs σ hσ y] at he
  exact he

/-- There is at least one finite splitting level. -/
theorem exists_level (hS : IsTorus S.toGrp) : ∃ N : OpenNormalSubgroup Gal(K/F), SplitsAt S N := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨L,hf,hg,hL⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside K S.toGrp hS
  let U : OpenSubgroup Gal(K/F) := ⟨L.fixingSubgroup, (InfiniteGalois.isOpen_iff_finite L).mpr hf⟩
  have hn : L.fixingSubgroup.Normal := by
    rw [← L.restrictNormalHom_ker]
    infer_instance
  refine ⟨⟨U,hn⟩, fun σ hσ y => ?_⟩
  have he : (AlgEquiv.restrictNormalHom L : Gal(K/F) →* Gal(L/F)) σ = 1 := by
    change σ ∈ L.fixingSubgroup at hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact (AlgEquiv.restrictNormal_eq_one_iff L σ).mpr hσ
  obtain ⟨x,rfl⟩ := (cocharacterLattice.towerExtension_bijective F L K S hL).surjective y
  rw [← KottwitzSplit.ext_act F L K S hL, he, map_one, Module.End.one_apply]

open ClassFieldTheory.Local in
/-- Restriction identifies the quotient indexing a norm with the relative Galois group. -/
def equiv (N : OpenNormalSubgroup Gal(K/F)) :
    (Level.ofSubgroup N).Quot ≃* Gal((galoisFixedStage F K N)/F) :=
  InfiniteGalois.normalAutEquivQuotient (FixedFieldRefinement.closed F K N)

local notation "L" => galoisFixedStage F K N

omit [IsSepClosure F K] in
theorem norm_eq [Fintype Gal(L/F)] (hL : IsSplitTorus (baseChanged F L S).toGrp)
    (y : Ylat F L S) :
    cocharacterNorm N (cocharacterLattice.towerExtension F L K S y) =
      cocharacterLattice.towerExtension F L K S ((latticeRepresentation F L S).ρ.norm y) := by
  unfold cocharacterNorm
  simp only [Representation.norm, LinearMap.sum_apply, map_sum]
  rw [← Equiv.sum_comp (equiv N).toEquiv]
  apply Finset.sum_congr rfl
  intro g _
  have he : (equiv N).toEquiv g = (AlgEquiv.restrictNormalHom L : Gal(K/F) →* Gal(L/F))
      (Quotient.out g) := by
    have hq := Quotient.out_eq' g
    exact (congrArg (equiv N).toEquiv hq.symm)
  rw [he, KottwitzSplit.ext_act F L K S hL]

end KottwitzFields

omit [IsGalois F K] in
theorem SplitsAt.mono (hs : SplitsAt S N) (h : M.toSubgroup ≤ N.toSubgroup) : SplitsAt S M :=
  fun σ hσ => hs σ (h hσ)

private theorem fibre_count (h : M.toSubgroup ≤ N.toSubgroup) (a : (Level.ofSubgroup N).Quot) :
    (fibre (Level.ofSubgroup_le h) a).card = M.toSubgroup.relIndex N.toSubgroup := by
  let f := Level.ofSubgroup_le h
  have hc (U : OpenNormalSubgroup Gal(K/F)) : Fintype.card (Level.ofSubgroup U).Quot =
      U.toSubgroup.index := by
    change _ = Nat.card (Level.ofSubgroup U).Quot
    exact Nat.card_eq_fintype_card.symm
  have ht : (∑ i : (Level.ofSubgroup N).Quot, ∑ _ ∈ fibre f i, (1 : ℕ)) =
      ∑ _ : (Level.ofSubgroup M).Quot, (1 : ℕ) := by
    classical
    unfold fibre
    convert Finset.sum_fiberwise (Finset.univ : Finset (Level.ofSubgroup M).Quot) (quotMap f)
      (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hc] at ht
  have hsum : (∑ i : (Level.ofSubgroup N).Quot, (fibre f i).card) =
      (fibre f a).card * N.toSubgroup.index := by
    rw [Finset.sum_congr rfl (fun i _ => card_fibre f i a), Finset.sum_const, Finset.card_univ,
      hc, smul_eq_mul, mul_comm]
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_openNormal N))
  exact hsum.symm.trans (ht.trans (Subgroup.relIndex_mul_index h).symm)

variable [IsSepClosure F K]

/-- Refining a splitting level multiplies the group norm by the relative index. -/
theorem SplitsAt.norm_refine (hs : SplitsAt S N) (h : M.toSubgroup ≤ N.toSubgroup)
    (y : Ylat F K S) :
    cocharacterNorm M y = M.toSubgroup.relIndex N.toSubgroup • cocharacterNorm N y := by
  classical
  let f := Level.ofSubgroup_le h
  let u (g : (Level.ofSubgroup M).Quot) := torusAction F K S (Quotient.out g) y
  have hsum : (∑ i : (Level.ofSubgroup N).Quot, ∑ g ∈ fibre f i, u g) = ∑ g, u g := by
    unfold fibre
    convert Finset.sum_fiberwise (Finset.univ : Finset (Level.ofSubgroup M).Quot) (quotMap f) u
  change ∑ g, u g = _
  rw [← hsum, cocharacterNorm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he (g) (hg : g ∈ fibre f i) : u g = torusAction F K S (Quotient.out i) y := by
    apply hs.congr
    exact (congrArg (quotMap f) (Quotient.out_eq' g)).trans
      (((mem_fibre f i g).mp hg).trans (Quotient.out_eq' i).symm)
  rw [Finset.sum_congr rfl he, Finset.sum_const, fibre_count h]

/-- The Newton homomorphism is unchanged by passage to a finer splitting level. -/
theorem SplitsAt.eval_refine (hs : SplitsAt S N) (h : M.toSubgroup ≤ N.toSubgroup)
    (y : Ylat F K S) (x : DPoints F K) :
    cocharacterEvalHom (cocharacterNorm M y) (x.val M) =
      cocharacterEvalHom (cocharacterNorm N y) (x.val N) := by
  rw [hs.norm_refine h, cocharacterEvalHom_nsmul, x.property N M h]

end Langlands.Endoscopy.Rigid
