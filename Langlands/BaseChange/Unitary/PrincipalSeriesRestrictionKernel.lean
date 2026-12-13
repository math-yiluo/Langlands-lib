import Langlands.BaseChange.Unitary.PrincipalSeriesLevelExtension
import Langlands.BaseChange.Unitary.PrincipalSeriesJacquetWeights

/-! # Weights in the kernel of restriction to a Levi Jacquet module -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl

section Linear

variable {M : Type*} [Group M] {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ M V} {σ : Representation ℂ M W}

private theorem trace_ker_add [FiniteDimensional ℂ V] (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) (t : M) :
    LinearMap.trace ℂ V (ρ t) =
      LinearMap.trace ℂ f.ker.toSubmodule (f.ker.toRepresentation t) +
        LinearMap.trace ℂ W (σ t) := by
  let K := LinearMap.ker f.toLinearMap
  have hK : K ≤ K.comap (ρ t) := fun x hx => f.ker.apply_mem_toSubmodule t hx
  rw [LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ K (ρ t) hK]
  congr 1
  let e : (V ⧸ K) ≃ₗ[ℂ] W := f.toLinearMap.quotKerEquivOfSurjective hf
  have he (x : V) : e (Submodule.Quotient.mk x) = f x := rfl
  rw [← LinearMap.trace_conj' (K.mapQ K (ρ t) hK) e]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hf y
  have hx : e.symm (f x) = Submodule.Quotient.mk x := by rw [LinearEquiv.symm_apply_eq, he]
  rw [LinearEquiv.conj_apply_apply, hx, Submodule.mapQ_apply, he]
  exact Representation.IntertwiningMap.isIntertwining _ _ f t x

private theorem weight_of_image {ι : Type*} {ψ : ι → M →* ℂˣ} {S : Set ι}
    (h : HasCharacterFactors (Rep.of ρ) ψ S) (f : ρ.IntertwiningMap σ)
    {x : V} (hne : f x ≠ 0) (η : M →* ℂ) (hx : ∀ t, σ t (f x) = η t • f x) :
    ∃ i ∈ S, (Units.coeHom ℂ).comp (ψ i) = η := by
  let g : ρ.IntertwiningMap f.range.toRepresentation :=
    { toLinearMap := f.toLinearMap.rangeRestrict
      isIntertwining' t := by
        ext v
        exact Representation.IntertwiningMap.isIntertwining _ _ f t v }
  obtain ⟨T, hT, ht⟩ := HasCharacterFactors.of_surjective h g
    (LinearMap.surjective_rangeRestrict _)
  have hw : weightSpace f.range.toRepresentation η ≠ ⊥ := by
    have hv : g x ∈ weightSpace f.range.toRepresentation η := by
      refine (Submodule.mem_iInf _).mpr fun t => ?_
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
      exact Subtype.ext (hx t)
    intro hb
    rw [hb] at hv
    exact hne (congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hv))
  obtain ⟨i, hi, he⟩ := Unitary.HasCharacterFactors.exists_eq_of_weightSpace_ne_bot ht η hw
  exact ⟨i, hT hi, MonoidHom.ext fun t => (he t).symm⟩

end Linear

namespace BorelEmbedding

variable {L G : Type u} [Group L] [TopologicalSpace L] [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L] [NonarchimedeanGroup L]
  {BL : BorelData L} {B : BorelData G} {e : BL.BorelEmbedding B}
  (hdec : e.UnipotentDecomposition) (χ : B.UnramifiedCharacter)

/-- The restriction from the full induced representation on Jacquet modules. -/
def fullJacquetRestriction :
    (B.jacquet (B.principalSeries χ)).ρ.IntertwiningMap
      ((BL.jacquet (BL.principalSeries (e.character χ))).ρ.comp
        e.torusEquiv.symm.toMonoidHom) :=
  jacquetRestrict hdec χ (Representation.IntertwiningMap.id (B.principalSeries χ).representation)

theorem fullJacquetRestriction_surjective
    (hs : Function.Surjective (e.restrictIntertwining χ)) :
    Function.Surjective (fullJacquetRestriction hdec χ) := by
  intro y
  obtain ⟨w, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ y
  obtain ⟨v, rfl⟩ := hs w
  exact ⟨Jacquet.Localization.mk _ _ _ v, rfl⟩

/-- If every Weyl label for `η` comes from the Levi, no nonzero vector of weight `η`
in any equivariant image of the ambient Jacquet module comes from the restriction kernel. -/
theorem eq_zero_of_restriction_kernel
    (hs : Function.Surjective (e.restrictIntertwining χ))
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (hJac : B.JacquetStatement) (hJacL : BL.JacquetStatement)
    (η : B.borel.M →* ℂ) (hη : ∀ w, B.jacquetWeight χ w = η → w ∈ Set.range e.weylMap)
    {W : Type u} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ B.borel.M W}
    (q : (B.jacquet (B.principalSeries χ)).ρ.IntertwiningMap σ)
    {x : B.jacquet (B.principalSeries χ)} (hx : fullJacquetRestriction hdec χ x = 0)
    (hw : ∀ t, σ t (q x) = η t • q x) : q x = 0 := by
  classical
  let : Finite B.W := B.finite_W_of_jacquetStatement hJac χ
  let : Finite BL.W := BL.finite_W_of_jacquetStatement hJacL (e.character χ)
  let : Fintype B.W := Fintype.ofFinite _
  let : Fintype BL.W := Fintype.ofFinite _
  let I := B.principalSeries χ
  let : FiniteDimensional ℂ (B.jacquet I) :=
    B.finiteDimensional_jacquet_of_hasWeylWeights (hJac χ)
  let f := fullJacquetRestriction hdec χ
  let i : f.ker.toRepresentation.IntertwiningMap (B.jacquet I).ρ :=
    { toLinearMap := f.ker.toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  obtain ⟨S, -, hS⟩ := HasCharacterFactors.of_injective
    ((B.hasWeylWeights_iff χ I _).mp (hJac χ)) i Subtype.val_injective
  by_contra hn
  obtain ⟨w, hwS, he⟩ := weight_of_image hS (q.comp i) (x := ⟨x, hx⟩) hn η hw
  let T := (Set.toFinite S).toFinset
  let A := Finset.univ.image e.weylMap
  let ψ := B.jacquetWeight χ
  have hsum (t : B.borel.M) : ∑ w, ψ w t = ∑ w ∈ T, ψ w t + ∑ w ∈ A, ψ w t := by
    have ht := trace_ker_add f (fullJacquetRestriction_surjective hdec χ hs) t
    have h1 := B.trace_jacquet_eq_sum (χ := χ) (V := I) (S := Finset.univ)
      (by rw [Finset.coe_univ]; exact hJac χ) t
    have h2 := BL.trace_jacquet_eq_sum (χ := e.character χ)
      (V := BL.principalSeries (e.character χ)) (S := Finset.univ)
      (by rw [Finset.coe_univ]; exact hJacL _) (e.torusEquiv.symm t)
    have h3 := HasCharacterFactors.trace_eq_sum (S := T)
      (show HasCharacterFactors (Rep.of f.ker.toRepresentation)
          (fun w => B.borel.halfModulus * χ.weylCharacter w) (T : Set B.W) by
        simpa only [T, Set.Finite.coe_toFinset] using hS) t
    refine h1.symm.trans (ht.trans (congrArg₂ (· + ·) h3 (h2.trans ?_)))
    unfold A
    rw [Finset.sum_image (fun a _ b _ h => e.weylMap_injective h)]
    exact Finset.sum_congr rfl fun v _ => e.weight_apply hratio χ v t
  have hcount := Langlands.card_filter_eq_add_of_sum_eq ψ Finset.univ T A hsum η
  have hle : (Finset.univ.filter fun v => ψ v = η).card ≤ (A.filter fun v => ψ v = η).card := by
    apply Finset.card_le_card
    intro v hv
    have hev := (Finset.mem_filter.mp hv).2
    obtain ⟨v', rfl⟩ := hη v hev
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hev⟩
  have hpos : 0 < (T.filter fun v => ψ v = η).card := Finset.card_pos.mpr
    ⟨w, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hwS, he⟩⟩
  omega

include hdec in
/-- If the restrictions of the image of `j` can all be matched in the kernel of `q`,
then the composite on Jacquet modules kills any weight accounted for by the Levi. -/
theorem jacquetMap_eq_zero_of_match
    (hs : Function.Surjective (e.restrictIntertwining χ))
    (hratio : ∀ (w : BL.W) (t : BL.borel.M),
      e.halfModulusRatio (torusAction _ w t) = e.halfModulusRatio t)
    (hJac : B.JacquetStatement) (hJacL : BL.JacquetStatement)
    (η : B.borel.M →* ℂ) (hη : ∀ w, B.jacquetWeight χ w = η → w ∈ Set.range e.weylMap)
    {V W : SmoothRep.{0,u,u} ℂ G}
    (j : V.representation.IntertwiningMap (B.principalSeries χ).representation)
    (q : (B.principalSeries χ).representation.IntertwiningMap W.representation)
    (hm : ∀ v, ∃ z, q z = 0 ∧ e.restrictIntertwining χ z = e.restrictIntertwining χ (j v))
    (x : B.jacquet V) (hw : ∀ t, (B.jacquet V).ρ t x = η t • x) :
    B.jacquetMap (q.comp j) x = 0 := by
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ x
  obtain ⟨z, hz, he⟩ := hm v
  let mk := Jacquet.Localization.mk (B.principalSeries χ).representation B.borel.U
    B.trivialRadical.theta
  let y := Jacquet.Localization.mk V.representation B.borel.U B.trivialRadical.theta v
  have hy : B.jacquetMap (q.comp j) y = B.jacquetMap q (mk (j v - z)) := by
    change Jacquet.Localization.mk W.representation B.borel.U B.trivialRadical.theta (q (j v)) =
      Jacquet.Localization.mk W.representation B.borel.U B.trivialRadical.theta (q (j v - z))
    rw [map_sub, hz, sub_zero]
  rw [hy]
  apply eq_zero_of_restriction_kernel hdec χ hs hratio hJac hJacL η hη
  · change Jacquet.Localization.mk (BL.principalSeries (e.character χ)).representation BL.borel.U
      BL.trivialRadical.theta (e.restrictIntertwining χ (j v - z)) = 0
    rw [map_sub, he, sub_self, map_zero]
  · intro t
    rw [← hy, ← Representation.IntertwiningMap.isIntertwining, hw, map_smul]

end BorelEmbedding
end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
