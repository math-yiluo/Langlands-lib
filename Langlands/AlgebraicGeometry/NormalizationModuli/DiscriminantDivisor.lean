import Langlands.AlgebraicGeometry.NormalizationModuli.DiscriminantSheaf
import Langlands.AlgebraicGeometry.NormalizationModuli
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality
import Langlands.AlgebraicGeometry.FibreDenseOpen
import Langlands.AlgebraicGeometry.Picard.FibreRegularSection
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-! # The discriminant as a relative effective divisor -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Picard Picard.SectionZeroIdeal

variable {S X Y : Scheme.{u}} {f : X ⟶ S} {q : Y ⟶ X} {I : X.IdealSheafData}

lemma dense_of_dense_fibers [GeometricallyIntegral f] {W : X.Opens}
    (hd : ∀ t, Dense (f.fiberι t ⁻¹' (W : Set X))) : FibreGenerizationDense f W := by
  intro x
  let t := f x
  let z := genericPoint (f.fiber t)
  refine ⟨f.fiberι t z, ?_, (f.fiberHomeo t z).2, ?_⟩
  · obtain ⟨y, hy⟩ := (hd t).nonempty
    exact (genericPoint_specializes y).mem_open (W.2.preimage (f.fiberι t).continuous) hy
  · have hz : z ⤳ f.asFiber x := genericPoint_specializes _
    exact (show f.fiberι t (f.asFiber x) = x from f.fiberι_asFiber x) ▸ hz.map (f.fiberι t).continuous

section Chart

variable {V : S.affineOpens} {U : X.affineOpens} {W : X.Opens}

set_option backward.isDefEq.respectTransparency false in
private lemma tmul_ne_zero_of_dense (hD : FibreGenerizationDense f W)
    (hW : ∀ x ∈ W, x ∉ I.support) (e : U.1 ≤ f ⁻¹ᵁ V.1)
    (K : Type u) [Field K] [Algebra Γ(S, V.1) K]
    (s : Γ(X, U.1)) (hs : I.ideal U = Ideal.span {s})
    [Nontrivial (letI := (f.appLE V.1 U.1 e).hom.toAlgebra; Γ(X, U.1) ⊗[Γ(S, V.1)] K)] :
    letI := (f.appLE V.1 U.1 e).hom.toAlgebra
    s ⊗ₜ[Γ(S, V.1)] (1 : K) ≠ 0 := by
  let := (f.appLE V.1 U.1 e).hom.toAlgebra
  intro hzero
  let c := fibrePoint K (V := V)
  let j := fibreChartι f e K
  let g := j ≫ pullback.fst f c
  let E := pullbackSpecIso Γ(S, V.1) Γ(X, U.1) K
  have : IsAffine (fibreChart f e K) := IsAffine.of_isIso E.hom
  have hg : g = pullback.fst _ _ ≫ U.2.fromSpec := pullback.lift_fst _ _ _
  have hle : (⊤ : (fibreChart f e K).Opens) ≤ (pullback.fst _ _ ≫ U.2.fromSpec) ⁻¹ᵁ U.1 := by
    intro z _
    exact U.2.range_fromSpec.le ⟨_, rfl⟩
  have hz : I.comap g = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [hg, Scheme.IdealSheafData.ideal_comap_of_le _ _ U _ hle, hs, Ideal.map_span,
      Set.image_singleton, appLE_fibreChart_eq_zero f e K s hzero hle]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  obtain ⟨z⟩ : Nonempty (Spec (.of (Γ(X, U.1) ⊗[Γ(S, V.1)] K))) := inferInstance
  have hd := hD.preimage_isPullback (IsPullback.of_hasPullback f c)
  obtain ⟨y, hy, -, hyz⟩ := hd (j (E.inv z))
  have hyj := hyz.mem_open j.opensRange.2 (show j (E.inv z) ∈ j.opensRange from ⟨_, rfl⟩)
  obtain ⟨x, rfl⟩ := hyj
  apply hW (g x) hy
  have hx : x ∈ (I.comap g).support := by rw [hz, Scheme.IdealSheafData.support_bot]; trivial
  rw [Scheme.IdealSheafData.support_comap] at hx
  exact hx

/-- A locally principal ideal missing a fibrewise dense open is relative
Cartier on a flat family with geometrically integral fibres. -/
theorem relativeCartier_of_dense [GeometricallyIntegral f] [Flat f] [IsLocallyNoetherian X]
    (hD : FibreGenerizationDense f W) (hW : ∀ x ∈ W, x ∉ I.support)
    (hloc : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ s : Γ(X, U.1), I.ideal U = Ideal.span {s}) :
    IsRelativeEffectiveCartierIdeal f I := by
  apply LocalEquationCartier.isRelativeEffectiveCartierIdeal_of_fibreRegular I f
  intro x
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  obtain ⟨U, hxU, s, hs⟩ := hloc x
  obtain ⟨T, hT, hxT, ht⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := U.1 ⊓ f ⁻¹ᵁ V) ⟨hxU, hxV⟩
  have i : T ≤ U.1 := le_trans ht inf_le_left
  have e : T ≤ f ⁻¹ᵁ V := le_trans ht inf_le_right
  let r := (X.presheaf.map (homOfLE i).op).hom s
  have hr : I.ideal ⟨T, hT⟩ = Ideal.span {r} := by
    rw [← I.map_ideal' (V := U) (homOfLE i).op, hs, Ideal.map_span, Set.image_singleton]
  refine ⟨⟨V, hV⟩, ⟨T, hT⟩, hxT, e, r, hr, ?_⟩
  let := (f.appLE V T e).hom.toAlgebra
  intro P _
  let p := P.comap (algebraMap Γ(S, V) Γ(X, T))
  obtain ⟨m, hm, -⟩ := Langlands.CommutativeAlgebra.FibreLocalDomain.exists_fiber_prime
    (A := Γ(S, V)) P
  let c := Algebra.TensorProduct.comm Γ(S, V) Γ(X, T) p.ResidueField
  have : Nontrivial (p.Fiber Γ(X, T)) := by
    by_contra! hn
    exact hm.ne_top (Subsingleton.elim _ _)
  have : Nontrivial (Γ(X, T) ⊗[Γ(S, V)] p.ResidueField) := c.toEquiv.nontrivial
  have := isDomain_tensor (V := ⟨V, hV⟩) (U := ⟨T, hT⟩) f e p.ResidueField
  have hne := tmul_ne_zero_of_dense (V := ⟨V, hV⟩) (U := ⟨T, hT⟩) hD hW e p.ResidueField r hr
  apply Langlands.CommutativeAlgebra.FibreLocalDomain.isSMulRegular_of_isDomain_fiber P r
    c.symm.toMulEquiv.isDomain
  intro h
  apply hne
  have := congrArg c.symm h
  rwa [map_zero, Algebra.TensorProduct.comm_symm_tmul] at this

end Chart

/-- A proper closed subset of an irreducible Noetherian curve is finite. -/
lemma finite_of_isClosed_ne_univ {T : Scheme.{u}} [NoetherianSpace T] [IrreducibleSpace T]
    (hd : topologicalKrullDim T ≤ 1) {Z : Set T} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) :
    Z.Finite := by
  rw [topologicalKrullDim, Order.krullDim_le_one_iff] at hd
  obtain ⟨C, hC, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hC.sUnion fun D hD => ?_
  let B : IrreducibleCloseds T := ⟨D, hi D hD, hc D hD⟩
  rcases hd B with hmin | hmax
  · obtain ⟨z, hz, hzc⟩ := B.isClosed.exists_closed_singleton B.isIrreducible.nonempty
    let A : IrreducibleCloseds T := ⟨{z}, isIrreducible_singleton, hzc⟩
    have hAB : A ≤ B := Set.singleton_subset_iff.mpr hz
    exact (Set.finite_singleton z).subset (show B ≤ A from hmin hAB)
  · let E : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
    have hBE : B ≤ E := Set.subset_univ D
    exact (hne (Set.eq_univ_of_univ_subset ((show Set.univ ⊆ D from hmax hBE).trans
      (show D ⊆ ⋃₀ C from Set.subset_sUnion_of_mem hD)))).elim

open SchemeFiberGeometry

/-- Finite over the base by properness and the dimension bound on fibres. -/
theorem finite_of_dense [IsProper f] [GeometricallyIntegral f]
    (hdim : ∀ t, HasPureDimension (f.fiber t) 1) {W : X.Opens}
    (hd : ∀ t, Dense (f.fiberι t ⁻¹' (W : Set X))) (hW : ∀ x ∈ W, x ∉ I.support) :
    IsFinite (I.subschemeι ≫ f) := by
  suffices LocallyQuasiFinite (I.subschemeι ≫ f) from
    IsFinite.of_isProper_of_locallyQuasiFinite _
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro t
  have : IsProper (f.fiberToSpecResidueField t) :=
    inferInstanceAs (IsProper (pullback.snd f (S.fromSpecResidueField t)))
  have : CompactSpace (f.fiber t) := QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField t)
  have : AlgebraicGeometry.IsNoetherian (f.fiber t) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField t) }
  have hdim' : topologicalKrullDim (f.fiber t) ≤ 1 := by
    have hu := hdim t Set.univ (by rw [irreducibleComponents_eq_singleton]; exact rfl)
    rw [(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq _] at hu
    simpa using hu.le
  have hfin : (f.fiberι t ⁻¹' (I.support : Set X)).Finite := by
    refine finite_of_isClosed_ne_univ hdim' (I.support.isClosed.preimage (f.fiberι t).continuous) ?_
    obtain ⟨z, hz⟩ := (hd t).nonempty
    intro he
    exact hW _ hz (show z ∈ f.fiberι t ⁻¹' (I.support : Set X) by rw [he]; trivial)
  refine ((hfin.image (f.fiberι t)).preimage I.subschemeι.isClosedEmbedding.injective.injOn).subset ?_
  intro x hx
  obtain ⟨z, hz⟩ := (f.fiberHomeo t).surjective ⟨I.subschemeι x, hx⟩
  have he : f.fiberι t z = I.subschemeι x := congrArg Subtype.val hz
  refine ⟨z, ?_, he⟩
  rw [Set.mem_preimage, he, ← I.range_subschemeι]
  exact ⟨x, rfl⟩

/-- The discriminant sheaf and the relative divisor properties of all its positive powers. -/
def IsDiscriminantDivisor (q : Y ⟶ X) (f : X ⟶ S) (I : X.IdealSheafData) : Prop :=
  IsDiscriminantSheaf q I ∧ ∀ n : ℕ, n ≠ 0 →
    IsRelativeEffectiveCartierIdeal f (I ^ n) ∧ IsFinite ((I ^ n).subschemeι ≫ f)

/-- Existence and uniqueness of the discriminant divisor of a generically étale
cover of smooth projective curves over a Noetherian base. -/
theorem existsUnique_discriminantDivisor [AlgebraicGeometry.IsNoetherian S]
    (h : IsGenericallyEtaleCurveCover q f) : ∃! I, IsDiscriminantDivisor q f I := by
  obtain ⟨hp, hs, hf, hfin, hflat, -, U, hU, hd⟩ := h
  obtain ⟨hc, hdim⟩ := (nonemptyGeometricallyConnectedPureDimensionFibers_iff f).mp hf
  have := hp.isProper
  have := geometricallyIntegral_of_smooth_geometricallyConnected f
  have := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  obtain ⟨I, hI, hu⟩ := exists_discriminantSheaf_of_finite_flat q
  refine ⟨I, ⟨hI, ?_⟩, fun J hJ => hu J hJ.1⟩
  intro n hn
  have hw : ∀ x ∈ U, x ∉ (I ^ n).support := by
    rw [I.support_pow n hn]
    exact fun _ hx => hI.notMem_support hx
  refine ⟨relativeCartier_of_dense (dense_of_dense_fibers hd) hw ?_, finite_of_dense hdim hd hw⟩
  intro x
  obtain ⟨V, hx, d, -, he⟩ := hI x
  refine ⟨V, hx, d ^ n, ?_⟩
  rw [I.ideal_pow, Pi.pow_apply, he, Ideal.span_singleton_pow]

end Langlands.AlgebraicGeometry.NormalizationModuli
