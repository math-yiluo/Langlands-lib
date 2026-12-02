import Langlands.AbelianScheme.OrdinaryDoublePointChart
import Langlands.AlgebraicGeometry.FieldGroupSchemeHomogeneity
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.KrullDimension

/-! # Affine neighbourhoods of the nodes of a semistable curve -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Langlands.RingTheory
open TopologicalSpace Order

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}

/-- A point with split-node completion has residue field `k`, so it is a closed point. -/
theorem IsOrdinaryDoublePoint.isClosed [IsLocallyNoetherian X] {x : X}
    (hx : IsOrdinaryDoublePoint p x) : IsClosed {x} := by
  let A := X.presheaf.stalk x
  let : Algebra k A := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
  obtain ⟨e⟩ := hx
  let E := residueFieldEquivOfNodeCompletion k e
  let f : X.residueField x ⟶ CommRingCat.of k := CommRingCat.ofHom E.toRingHom
  let t : Spec (.of k) ⟶ X := Spec.map f ≫ X.fromSpecResidueField x
  let i : CommRingCat.of k ⟶ A := CommRingCat.ofHom (algebraMap k A)
  have hi : Spec.map i = X.fromSpecStalk x ≫ p :=
    Langlands.AlgebraicGeometry.Picard.spec_algebraMap_stalkAlgebraOver p x
  have ht : t ≫ p = 𝟙 _ := by
    have he : (i ≫ X.residue x) ≫ f = 𝟙 _ := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun c ↦ E.commutes c
    rw [show t = Spec.map f ≫ X.fromSpecResidueField x from rfl, Scheme.fromSpecResidueField]
    simp only [Category.assoc]
    rw [← hi, ← Spec.map_comp, ← Spec.map_comp, he, Spec.map_id]
  have := isClosedImmersion_of_comp_eq_id p t ht
  have hc := t.isClosedEmbedding.isClosed_range
  have he : Set.range t = {x} := Set.range_eq_singleton fun a ↦
    (Scheme.Hom.comp_apply _ _ _).trans (X.fromSpecResidueField_apply _ _)
  exact he ▸ hc

open scoped Classical in
private theorem finite_of_isClosed_of_isClosed_singleton {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] [QuasiSober T] {S : Set T} (hS : IsClosed S)
    (h : ∀ x ∈ S, IsClosed {x}) : S.Finite := by
  obtain ⟨F, hF, hFc, hFi, hEq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  rw [hEq, Set.sUnion_eq_biUnion]
  refine hF.biUnion fun V hV ↦ ?_
  let x := (hFi V hV).genericPoint
  have hx : IsGenericPoint x V := (hFi V hV).isGenericPoint_genericPoint (hFc V hV)
  have hxS : x ∈ S := hEq ▸ Set.mem_sUnion_of_mem hx.mem hV
  rw [← hx.def, (h x hxS).closure_eq]
  exact Set.finite_singleton _

private theorem coheight_eq_one_of_isClosed {T : Type*} [TopologicalSpace T] [T0Space T]
    [QuasiSober T] [NoetherianSpace T] [ConnectedSpace T]
    (hT : topologicalKrullDim T = 1) {x : T} (hx : IsClosed {x}) :
    letI := specializationOrder T
    coheight x = 1 := by
  let _ := specializationOrder T
  have hT' : krullDim T = 1 :=
    (krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T)).symm).trans hT
  have hle : (coheight x : WithBot ℕ∞) ≤ 1 := hT' ▸ coheight_le_krullDim x
  have hone : coheight x ≤ 1 := mod_cast hle
  apply le_antisymm hone (not_lt.mp ?_)
  rw [Order.lt_one_iff]
  intro hzero
  have hmax := coheight_eq_zero.mp hzero
  let V := irreducibleComponent x
  have hV : V ∈ irreducibleComponents T := irreducibleComponent_mem_irreducibleComponents x
  let y := hV.1.genericPoint
  have hy : IsGenericPoint y V := hV.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ hV)
  have hxy : x ≤ y := hy.specializes mem_irreducibleComponent
  have he : y = x := le_antisymm (hmax hxy) hxy
  have hVx : V = {x} := by rw [← hy.def, he, hx.closure_eq]
  obtain ⟨W, hW, ⟨z, hz⟩, hWV⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent V hV
  have hWx : W = {x} := by
    rw [hVx] at hWV
    exact hWV.antisymm (Set.singleton_subset_iff.mpr ((hWV hz : z = x) ▸ hz))
  have hclopen : IsClopen ({x} : Set T) := ⟨hx, hWx ▸ hW⟩
  have hall := hclopen.eq_univ (Set.singleton_nonempty x)
  have : Subsingleton T := ⟨fun a b ↦
    (Set.mem_singleton_iff.mp (hall ▸ Set.mem_univ a)).trans
      (Set.mem_singleton_iff.mp (hall ▸ Set.mem_univ b)).symm⟩
  have h₀ := topologicalKrullDim_zero_of_discreteTopology T
  rw [hT] at h₀
  exact not_le_of_gt zero_lt_one h₀

section Semistable

variable (p) [IsProper p] (h : IsSemistableCurveOverField p)

include h

/-- At each closed point of a proper semistable curve the stalk has Krull dimension one. -/
theorem IsSemistableCurveOverField.ringKrullDim_stalk_of_isClosed {x : X} (hx : IsClosed {x}) :
    ringKrullDim (X.presheaf.stalk x) = 1 := by
  have : IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian p
      __ := QuasiCompact.compactSpace_of_compactSpace p }
  have := h.2.1
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_one_of_isClosed h.2.2.1 hx]
  rfl

omit h in
private theorem isRegularLocalRing_stalk_of_mem_smoothLocus {x : X} (hx : x ∈ p.smoothLocus) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let U := p.smoothLocus
  have : Smooth (U.ι ≫ p) := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext y
    exact iff_of_true y.2 trivial)
  have := AlgebraicGeometry.Smooth.isRegularLocalRing_stalkFLT (f := U.ι ≫ p) ⟨x, hx⟩
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso (⟨x, hx⟩ : U)).commRingCatIsoToRingEquiv

/-- The nodes of a proper semistable curve are exactly the complement of the smooth locus. -/
theorem IsSemistableCurveOverField.isOrdinaryDoublePoint_iff_notMem_smoothLocus {x : X} :
    IsOrdinaryDoublePoint p x ↔ x ∉ p.smoothLocus := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  constructor
  · intro hn hs
    have hreg := isRegularLocalRing_stalk_of_mem_smoothLocus p hs
    have hdim := h.ringKrullDim_stalk_of_isClosed p hn.isClosed
    let : Algebra k (X.presheaf.stalk x) := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
    obtain ⟨e⟩ := hn
    obtain ⟨a, b, hab⟩ := exists_nodeChart_of_completion k e
    apply hab.not_isPrincipal
    apply finrank_cotangentSpace_le_one_iff.mp
    have hr := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk x)).mp hreg
    rw [hdim] at hr
    exact_mod_cast hr.le
  · intro hx
    exact (h.2.2.2 x).resolve_left (Scheme.Hom.mem_smoothLocus.not.mp hx)

/-- There are finitely many nodes on a proper semistable curve. -/
theorem IsSemistableCurveOverField.finite_nodes :
    {x | x ∉ p.smoothLocus}.Finite := by
  have : IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian p
      __ := QuasiCompact.compactSpace_of_compactSpace p }
  exact finite_of_isClosed_of_isClosed_singleton p.smoothLocus.isOpen.isClosed_compl
    fun x hx ↦ ((h.isOrdinaryDoublePoint_iff_notMem_smoothLocus p).mpr hx).isClosed

/-- The smooth locus is smooth of relative dimension one. -/
theorem IsSemistableCurveOverField.smoothOfRelativeDimension_smoothLocus :
    SmoothOfRelativeDimension 1 (p.smoothLocus.ι ≫ p) := by
  let U := p.smoothLocus
  have : Smooth (U.ι ≫ p) := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext y
    exact iff_of_true y.2 trivial)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  apply Langlands.AlgebraicGeometry.smoothOfRelativeDimension_of_ringKrullDim_stalk
  intro z hz
  have he := U.ι.isOpenEmbedding.preimage_closedPoints
  have hc : IsClosed ({U.ι z} : Set X) := by
    change U.ι z ∈ closedPoints X
    rw [← Set.mem_preimage, he]
    exact hz
  rw [ringKrullDim_eq_of_ringEquiv (U.stalkIso (z : U)).commRingCatIsoToRingEquiv]
  exact h.ringKrullDim_stalk_of_isClosed p hc

end Semistable

/-- An affine neighbourhood of a node with chart generators whose sum defines the
intersection of the neighbourhood with the smooth locus. -/
structure SemistableNodeNeighborhood (p : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation p]
    (x : X) where
  U : X.Opens
  isAffineOpen : IsAffineOpen U
  mem : x ∈ U
  a : Γ(X, U)
  b : Γ(X, U)
  isNodeChart : IsNodeChart (isAffineOpen.primeIdealOf ⟨x, mem⟩).asIdeal a b
  inf_smoothLocus_eq : U ⊓ p.smoothLocus = X.basicOpen (a + b)

private theorem notMem_basicOpen_iff_mem_primeIdeal {V : X.Opens} (hV : IsAffineOpen V)
    (y : V) (s : Γ(X, V)) : (y : X) ∉ X.basicOpen s ↔ s ∈ (hV.primeIdealOf y).asIdeal := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  have := hV.isLocalization_stalk y
  rw [X.mem_basicOpen' s y]
  change ¬ IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk (y : X)) s) ↔ _
  rw [IsLocalization.AtPrime.isUnit_to_map_iff
    (X.presheaf.stalk (y : X)) (hV.primeIdealOf y).asIdeal s]
  exact not_not

/-- Inside any open containing a node there is an affine node neighbourhood. -/
theorem exists_semistableNodeNeighborhood (p : X ⟶ Spec (.of k)) [IsProper p]
    (h : IsSemistableCurveOverField p) {x : X} (hx : x ∉ p.smoothLocus)
    (W : X.Opens) (hxW : x ∈ W) :
    ∃ V : SemistableNodeNeighborhood p x, V.U ≤ W := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let Z : Set X := {y | y ∉ p.smoothLocus} \ {x}
  have hz : IsClosed Z := by
    have he : Z = ⋃ z ∈ Z, ({z} : Set X) := by ext z; simp
    rw [he]
    exact (h.finite_nodes p).sdiff.isClosed_biUnion
      fun y hy ↦ ((h.isOrdinaryDoublePoint_iff_notMem_smoothLocus p).mpr hy.1).isClosed
  let W' : X.Opens := ⟨Zᶜ, hz.isOpen_compl⟩
  have hxW' : x ∈ W' := fun hmem ↦ hmem.2 (Set.mem_singleton x)
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W ⊓ W' from ⟨hxW, hxW'⟩)
  let A := X.presheaf.stalk x
  let _ := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
  let B := Γ(X, U)
  let m := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have hnode := (h.isOrdinaryDoublePoint_iff_notMem_smoothLocus p).mpr hx
  have : m.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hxU⟩ hnode.isClosed
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨e⟩ := hnode
  obtain ⟨a₀, b₀, hloc⟩ := exists_nodeChart_of_completion k e
  obtain ⟨g, hg, a, b, hchart⟩ := IsNodeChart.exists_away_nodeChart m A hloc
  let V := X.basicOpen g
  let T := Γ(X, V)
  let i := algebraMap B T
  have : IsLocalization.Away g T := hU.isLocalization_basicOpen g
  have hV := hU.basicOpen g
  have hxV : x ∈ V := not_not.mp fun hn ↦ hg ((notMem_basicOpen_iff_mem_primeIdeal hU ⟨x, hxU⟩ g).mp hn)
  have hn : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal = m.map i := by
    let n := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    have he := IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X) U hU V hV
      (by simpa using X.basicOpen_le g) hxV
    have he' : n.comap i = m := congrArg PrimeSpectrum.asIdeal he
    rw [← he', IsLocalization.map_under (Submonoid.powers g) T]
  have hC : IsNodeChart (hV.primeIdealOf ⟨x, hxV⟩).asIdeal (i a) (i b) :=
    hn ▸ hchart T
  refine ⟨⟨V, hV, hxV, i a, i b, hC, ?_⟩, (X.basicOpen_le g).trans (hUW.trans inf_le_left)⟩
  ext y
  constructor
  · rintro ⟨hyV, hy⟩
    by_contra hn
    have hP := (notMem_basicOpen_iff_mem_primeIdeal hV ⟨y, hyV⟩ _).mp hn
    have eq := hC.eq_of_isPrime (hV.primeIdealOf ⟨y, hyV⟩).isPrime hP
    have he := congrArg hV.fromSpec (PrimeSpectrum.ext eq)
    have : y = x := by simpa only [hV.fromSpec_primeIdealOf] using he
    exact hx (this ▸ hy)
  · intro hy
    have hyV : y ∈ V := X.basicOpen_le _ hy
    refine ⟨hyV, ?_⟩
    by_contra hny
    have h' : y ∉ Z := (hUW.trans inf_le_right) (X.basicOpen_le g hyV)
    have hxy : y = x := by
      by_contra hne
      exact h' ⟨hny, hne⟩
    exact ((notMem_basicOpen_iff_mem_primeIdeal hV ⟨x, hxV⟩ _).mpr hC.add_mem') (hxy ▸ hy)

end Langlands.AbelianScheme
