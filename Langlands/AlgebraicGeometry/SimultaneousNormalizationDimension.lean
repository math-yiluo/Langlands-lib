import StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components

/-!
# Finite exceptional sets for maps of curves
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry.SimultaneousNormalization

private lemma meets_component {X : Scheme.{u}} [IsNoetherian X] {U : Set X}
    (hd : Dense U) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    ∃ x ∈ C, x ∈ U := by
  obtain ⟨V, hV, hne, hVC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨x, hx, hxU⟩ := hd.inter_open_nonempty V hV hne
  exact ⟨x, hVC hx, hxU⟩

private lemma closed_compl_of_le {Y : Scheme.{u}} [IsNoetherian Y]
    (h : topologicalKrullDim Y ≤ 1) (U : Y.Opens) (hd : Dense (U : Set Y))
    (y : Y) (hy : y ∉ U) : IsClosed ({y} : Set Y) := by
  refine Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
    h U.isOpen.isClosed_compl (fun C hC hsub => ?_) hy
  obtain ⟨z, hz, hzU⟩ := meets_component hd hC
  exact hsub hz hzU

/-- Every point outside a dense open of a Noetherian curve is closed. -/
theorem closed_compl {Y : Scheme.{u}} [IsNoetherian Y]
    (h : topologicalKrullDim Y = 1) (U : Y.Opens) (hd : Dense (U : Set Y))
    (y : Y) (hy : y ∉ U) : IsClosed ({y} : Set Y) := closed_compl_of_le h.le U hd y hy

private lemma finite_compl_of_le {Y : Scheme.{u}} [IsNoetherian Y]
    (h : topologicalKrullDim Y ≤ 1) (U : Y.Opens) (hd : Dense (U : Set Y)) :
    (U : Set Y)ᶜ.Finite := by
  have hc := U.isOpen.isClosed_compl
  exact hc.isCompact.finite
    (Stacks.AlgebraicGeometry.BirationalCurveFinite.isDiscrete_of_forall_isClosed_singleton hc
      (closed_compl_of_le h U hd))

/-- On a Noetherian curve the complement of a dense open is finite. -/
theorem finite_compl {Y : Scheme.{u}} [IsNoetherian Y]
    (h : topologicalKrullDim Y = 1) (U : Y.Opens) (hd : Dense (U : Set Y)) :
    (U : Set Y)ᶜ.Finite := finite_compl_of_le h.le U hd

/-- A dense open in a finite type scheme over a field has full dimension,
including when the components have different dimensions. -/
theorem dimension_le_of_dense_open {K : Type u} [Field K] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType x] [QuasiCompact x]
    (V : X.Opens) (hd : Dense (V : Set X)) :
    topologicalKrullDim X ≤ topologicalKrullDim V.toScheme := by
  have : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian x
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace x }
  rw [topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun z => ?_
  obtain ⟨C, hC, -, hdim⟩ :=
    exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt K X x z
  obtain ⟨w, hw, hwV⟩ := meets_component hd hC
  rw [← topologicalKrullDimAt_eq_localKrullDim, ← hdim]
  calc
    topologicalKrullDim C ≤ stacksTopologicalKrullDimAt X w := by
      rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents K X x w]
      exact le_iSup₂_of_le C ⟨hC, hw⟩ le_rfl
    _ ≤ topologicalKrullDim V.toScheme := by
      rw [topologicalKrullDimAt_eq_localKrullDim, localKrullDim]
      exact iInf_le_of_le (V : Set X) (iInf_le_of_le V.isOpen (iInf_le_of_le hwV le_rfl))

/-- A map to a curve that is an isomorphism over an open with dense inverse
image has finite set-theoretic fibres if its source is of finite type over a field. -/
theorem finite_preimage {K : Type u} [Field K] {X Y : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType x] [QuasiCompact x]
    (f : X ⟶ Y) (h : topologicalKrullDim Y = 1) (U : Y.Opens)
    (hi : IsIso (f ∣_ U)) (hd : Dense (f ⁻¹' (U : Set Y))) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ U
  · apply Set.Subsingleton.finite
    intro a ha b hb
    have ha' : f a = y := ha
    have hb' : f b = y := hb
    let a' : (f ⁻¹ᵁ U).toScheme := ⟨a, show f a ∈ U by rwa [ha']⟩
    let b' : (f ⁻¹ᵁ U).toScheme := ⟨b, show f b ∈ U by rwa [hb']⟩
    have he : (f ∣_ U) a' = (f ∣_ U) b' := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe, morphismRestrict_base_coe]
      exact ha'.trans hb'.symm
    exact congrArg Subtype.val ((f ∣_ U).isOpenEmbedding.injective he)
  have : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian x
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace x }
  have hdim : topologicalKrullDim X ≤ 1 := by
    have e := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso (f ∣_ U)))
    calc
      topologicalKrullDim X ≤ topologicalKrullDim (f ⁻¹ᵁ U).toScheme :=
        dimension_le_of_dense_open x (f ⁻¹ᵁ U) hd
      _ = topologicalKrullDim U.toScheme := e.isHomeomorph.topologicalKrullDim_eq
      _ ≤ topologicalKrullDim Y := topologicalKrullDim_subspace_le _ (U : Set Y)
      _ = 1 := h
  exact (finite_compl_of_le hdim (f ⁻¹ᵁ U) hd).subset fun a ha haU =>
    hy ((show f a = y from ha) ▸ (show f a ∈ U from haU))

end Langlands.AlgebraicGeometry.SimultaneousNormalization
