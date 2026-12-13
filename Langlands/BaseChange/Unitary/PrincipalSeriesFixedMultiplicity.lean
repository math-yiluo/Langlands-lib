import Langlands.BaseChange.Unitary.PrincipalSeriesTwistedTrace
import Langlands.BaseChange.Unitary.SimilitudeSeparationReduction

/-! # Multiplicities of Jacquet characters and the fixed Weyl labels -/

noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u

namespace Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction

open Classical in
/-- Compare a character expansion with a labelled sum, allowing repetitions. -/
theorem coefficient_eq_card {M ι : Type*} [Monoid M] (S : Finset (M →* ℂˣ))
    (c : (M →* ℂˣ) → ℂ) (L : Finset ι) (ψ : ι → M →* ℂˣ)
    (hL : ∀ i ∈ L, ψ i ∈ S)
    (h : ∀ t, ∑ η ∈ S, c η * (η t : ℂ) = ∑ i ∈ L, (ψ i t : ℂ))
    (η : M →* ℂˣ) (hη : η ∈ S) : c η = ((L.filter fun i => ψ i = η).card : ℂ) := by
  classical
  let f : (M →* ℂˣ) → (M →* ℂ) := fun ξ => (Units.coeHom ℂ).comp ξ
  have hf : Function.Injective f := fun _ _ he => MonoidHom.ext fun t =>
    Units.ext (DFunLike.congr_fun he t)
  let a := fun ξ => c ξ - ((L.filter fun i => ψ i = ξ).card : ℂ)
  have hz : ∑ ξ ∈ S, a ξ • (fun t => (f ξ) t) = 0 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, a, sub_mul,
      Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine (h t).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := S) (g := ψ) hL]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
    rfl
  exact sub_eq_zero.mp (linearIndependent_iff'.mp ((linearIndependent_monoidHom M ℂ).comp f hf)
    S a hz η hη)

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {σ : CyclicBorelAction B} {V : SmoothRep.{0, u, u} ℂ G} {A : σ.Intertwiner V}
  {H : Type*} [Group H] [TopologicalSpace H] {B₀ : BorelData H} (N : σ.NormComparison B₀)

theorem IsJacquetAction.eq_jacquetAction {J : Module.End ℂ (B.jacquet V)}
    (hJ : σ.IsJacquetAction A J) : J = A.jacquetAction := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective V.representation B.borel.U
    B.trivialRadical.theta y
  exact (hJ x).trans (A.isJacquetAction x).symm

theorem NormComparison.fixed_of_fixedWeyl (χ : B₀.UnramifiedCharacter) (w : σ.fixedWeyl) :
    ((N.pullback χ).weylCharacter w.val).comp σ.torusAutomorphism.toMonoidHom =
      (N.pullback χ).weylCharacter w.val := by
  refine MonoidHom.ext fun t => ?_
  rw [MonoidHom.comp_apply, N.pullback_weylCharacter_fixed, N.pullback_weylCharacter_fixed]
  exact congrArg (χ.weylCharacter (N.fixedEquiv.symm w)) (DFunLike.congr_fun N.norm_invariant t)

variable [NonarchimedeanGroup G] [LocallyCompactSpace G]

/-- In a permuted grading with the given ordinary labels, the trace on a fixed weight
space counts exactly the fixed labels over that character. -/
theorem NormComparison.jacquetTwistCoefficient_eq_fixedWeightMultiplicity
    {χ : B₀.UnramifiedCharacter} {labels : Finset B.W}
    (hw : B.HasWeylWeights (N.pullback χ) V labels)
    (hgr : σ.HasPermutedJacquetGrading (N.pullback χ) A labels)
    (hMcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s)
    (η : B.borel.M →* ℂˣ) (hη : η ∈ N.fixedJacquetCharacters χ labels) :
    jacquetTwistCoefficient A.jacquetAction η = (N.fixedWeightMultiplicity χ labels η : ℂ) := by
  classical
  have hfin : FiniteDimensional ℂ (B.jacquet V) := by
    obtain ⟨m, e, s, he⟩ := hw
    exact s.finiteDimensional_of_graded fun i =>
      LinearEquiv.finiteDimensional (he i).some.toLinearEquiv.symm
  obtain ⟨J, h, hJ, htr⟩ := HasPermutedJacquetGrading.exists_trace σ hgr
  rw [hJ.eq_jacquetAction] at htr
  unfold fixedWeightMultiplicity
  rw [← Finset.filter_filter]
  refine coefficient_eq_card (N.fixedJacquetCharacters χ labels) _ _ _ ?_ ?_ η hη
  · intro w hw
    obtain ⟨hw, hσ⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hw, N.fixed_of_fixedWeyl χ ⟨w, hσ⟩⟩
  · intro t
    apply mul_left_cancel₀ (Units.ne_zero (B.borel.halfModulus t))
    rw [← trace_rho_mul_eq_sum_fixedJacquetCharacters N χ labels hw hMcomm hδ A.isJacquetAction]
    refine (htr t).trans ((N.sum_fixed_eq χ labels h t).trans (congrArg (_ * ·) ?_))
    unfold fixedWeightSum
    rw [← Finset.sum_coe_sort (labels.filter fun w => w ∈ σ.fixedWeyl)
      (fun w => ((N.pullback χ).weylCharacter w t : ℂ))]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact congrArg (fun z : ℂˣ => (z : ℂ))
      (N.pullback_weylCharacter_fixed χ ⟨w.val, (Finset.mem_filter.mp w.property).2⟩ t).symm

open Classical in
/-- The ordinary multiplicity counts all the labels over a normalized character, even
if that character does not occur. -/
theorem finrank_jacquetWeightSpace_eq_card {χ : B.UnramifiedCharacter} {labels : Finset B.W}
    (hw : B.HasWeylWeights χ V labels) (hMcomm : ∀ a b : B.borel.M, a * b = b * a)
    (η : B.borel.M →* ℂˣ) :
    Module.finrank ℂ (jacquetWeightSpace (B := B) V η) =
      (labels.filter fun w => χ.weylCharacter w = η).card := by
  classical
  have hfin : FiniteDimensional ℂ (B.jacquet V) := by
    obtain ⟨m, e, s, he⟩ := hw
    exact s.finiteDimensional_of_graded fun i =>
      LinearEquiv.finiteDimensional (he i).some.toLinearEquiv.symm
  let ρ := (B.jacquet V).ρ
  let Φ : (B.borel.M →* ℂˣ) → (B.borel.M → ℂ) := fun ξ t => (ξ t : ℂ)
  have hΦ : Function.Injective Φ := fun _ _ he => MonoidHom.ext fun t => Units.ext (congrFun he t)
  let ψ := fun w => B.borel.halfModulus * χ.weylCharacter w
  let ξ := B.borel.halfModulus * η
  let S := insert ξ (labels.image ψ)
  have hS : ∀ f, weightSpace ρ f ≠ ⊥ → f ∈ S.image Φ := by
    intro f hf
    obtain ⟨w, hw, hfw⟩ := HasCharacterFactors.exists_eq_of_weightSpace_ne_bot
      ((B.hasWeylWeights_iff _ V _).mp hw) f hf
    exact Finset.mem_image.mpr ⟨ψ w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ hw),
      (funext hfw).symm⟩
  have hc : ∀ s s', Commute (ρ s) (ρ s') := fun s s' => by
    change ρ s * ρ s' = ρ s' * ρ s
    rw [← map_mul, ← map_mul, hMcomm]
  let c := fun μ => (Module.finrank ℂ (weightSpace ρ (Φ μ)) : ℂ)
  have h : ∀ t, ∑ μ ∈ S, c μ * (μ t : ℂ) = ∑ w ∈ labels, (ψ w t : ℂ) := by
    intro t
    refine Eq.trans ?_ (B.trace_jacquet_eq_sum hw t)
    have he := trace_mul_eq_sum_weightSpace ρ hc (MulEquiv.refl _) 1 (by simp)
      (show 0 < 1 by decide) (by simp) _ hS t
    rw [mul_one, show (S.image Φ).filter (fun f => f ∘ MulEquiv.refl B.borel.M = f) = S.image Φ from
      Finset.filter_true_of_mem (fun _ _ => rfl),
      Finset.sum_image (fun _ _ _ _ he => hΦ he)] at he
    refine Eq.trans ?_ he.symm
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [restrictTrace_eq 1 _ (fun _ hx => hx), mul_comm]
    exact congrArg (fun z : ℂ => (μ t : ℂ) * z) (LinearMap.trace_one ℂ (weightSpace ρ (Φ μ))).symm
  have he := coefficient_eq_card S c labels ψ (fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)) h ξ (Finset.mem_insert_self _ _)
  have hf : labels.filter (fun w => ψ w = ξ) = labels.filter (fun w => χ.weylCharacter w = η) :=
    Finset.filter_congr fun w _ => mul_right_inj _
  rw [hf] at he
  exact Nat.cast_injective (R := ℂ) he

variable {I : SmoothRep.{0, u, u} ℂ G} {AI : σ.Intertwiner I}

/-- The Jacquet map restricted to the generalized weight of a normalized character. -/
def jacquetWeightMap (i : V ⟶ I) (η : B.borel.M →* ℂˣ) :
    jacquetWeightSpace (B := B) V η →ₗ[ℂ] jacquetWeightSpace (B := B) I η := by
  let j := B.jacquetMap (SmoothRep.hom i)
  refine j.toLinearMap.restrict fun x hx => ?_
  simp only [jacquetWeightSpace, Submodule.mem_iInf] at hx ⊢
  intro t
  exact Module.End.mapsTo_genEigenspace_of_comp j.toLinearMap
    (j.isIntertwining' t).symm _ ⊤ (hx t)

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem jacquetWeightMap_intertwines (i : V ⟶ I)
    (hA : ∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x))
    (x : B.jacquet V) :
    B.jacquetMap (SmoothRep.hom i) (A.jacquetAction x) =
      AI.jacquetAction (B.jacquetMap (SmoothRep.hom i) x) := by
  obtain ⟨v, rfl⟩ := Jacquet.Localization.mk_surjective V.representation B.borel.U
    B.trivialRadical.theta x
  rw [A.isJacquetAction v]
  exact (congrArg (Jacquet.Localization.mk I.representation B.borel.U B.trivialRadical.theta)
    (hA v)).trans (AI.isJacquetAction (SmoothRep.hom i v)).symm

/-- For an equivariant embedding, equality of the ordinary multiplicities at a fixed
weight implies equality of the two twisted coefficients there. -/
theorem jacquetTwistCoefficient_eq_of_finrank_eq
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (i : V ⟶ I) (hi : Function.Injective (SmoothRep.hom i))
    (hA : ∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x))
    (hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s)
    (η : B.borel.M →* ℂˣ) (hη : η.comp σ.torusAutomorphism.toMonoidHom = η)
    [FiniteDimensional ℂ (B.jacquet V)] [FiniteDimensional ℂ (B.jacquet I)]
    (hd : Module.finrank ℂ (jacquetWeightSpace (B := B) V η) =
      Module.finrank ℂ (jacquetWeightSpace (B := B) I η)) :
    jacquetTwistCoefficient A.jacquetAction η = jacquetTwistCoefficient AI.jacquetAction η := by
  let f := jacquetWeightMap (B := B) i η
  have hj : Function.Injective (B.jacquetMap (SmoothRep.hom i)) :=
    Jacquet.Localization.map_injective_of_smooth B.borel.U hU B.trivialRadical.theta
      B.trivialRadical.locallyConstant B.borel.M B.borel.normalizes B.trivialRadical.invariant
      _ hi I.isSmooth
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (hj (congrArg Subtype.val he))
  let e := LinearEquiv.ofBijective f
    ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hf⟩
  obtain ⟨h, he⟩ := exists_mapsTo_jacquetWeightSpace_of_fixed hδ A.isJacquetAction η hη
  obtain ⟨h', he'⟩ := exists_mapsTo_jacquetWeightSpace_of_fixed hδ AI.isJacquetAction η hη
  rw [he, he', ← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  change e ((A.jacquetAction.restrict h) (e.symm (e y))) = _
  rw [e.symm_apply_apply]
  exact Subtype.ext (jacquetWeightMap_intertwines i hA y.val)

/-- When all labels in the absolute stabilizer are retained by a cyclic subrepresentation,
its twisted coefficient at each fixed character of that absolute value counts fixed labels. -/
theorem NormComparison.jacquetTwistCoefficient_eq_of_absoluteStabilizer
    (hU : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (i : V ⟶ I) (hi : Function.Injective (SmoothRep.hom i))
    (hA : ∀ x : V, SmoothRep.hom i (A.equiv x) = AI.equiv (SmoothRep.hom i x))
    (hMcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hδ : ∀ s, B.borel.halfModulus (σ.torusAutomorphism s) = B.borel.halfModulus s)
    {χ : B₀.UnramifiedCharacter} {labels full : Finset B.W}
    (hw : B.HasWeylWeights (N.pullback χ) V labels)
    (habs : (N.pullback χ).absoluteStabilizer ⊆ (labels : Set B.W))
    (hfull : (full : Set B.W) = Set.univ)
    (hwI : B.HasWeylWeights (N.pullback χ) I full)
    (hgr : σ.HasPermutedJacquetGrading (N.pullback χ) AI full)
    (η : B.borel.M →* ℂˣ) (hη : η ∈ N.fixedJacquetCharacters χ labels)
    (hval : ∀ t, ‖(η t : ℂ)‖ = ‖((N.pullback χ).toMonoidHom t : ℂ)‖) :
    jacquetTwistCoefficient A.jacquetAction η = (N.fixedWeightMultiplicity χ labels η : ℂ) := by
  classical
  have hfin {W : SmoothRep.{0, u, u} ℂ G} {L : Finset B.W}
      (h : B.HasWeylWeights (N.pullback χ) W L) : FiniteDimensional ℂ (B.jacquet W) := by
    obtain ⟨m, e, s, he⟩ := h
    exact s.finiteDimensional_of_graded fun i =>
      LinearEquiv.finiteDimensional (he i).some.toLinearEquiv.symm
  have := hfin hw
  have := hfin hwI
  have hall (w : B.W) : w ∈ full := show w ∈ (full : Set B.W) by rw [hfull]; trivial
  have hmem (w : B.W) (he : (N.pullback χ).weylCharacter w = η) : w ∈ labels :=
    habs (show ∀ t, ‖((N.pullback χ).weylCharacter w t : ℂ)‖ =
      ‖((N.pullback χ).toMonoidHom t : ℂ)‖ by rw [he]; exact hval)
  obtain ⟨him, hfix⟩ := Finset.mem_filter.mp hη
  have hηI : η ∈ N.fixedJacquetCharacters χ full := by
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp him
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hall w, he⟩, hfix⟩
  refine (jacquetTwistCoefficient_eq_of_finrank_eq hU i hi hA hδ η hfix ?_).trans
    ((N.jacquetTwistCoefficient_eq_fixedWeightMultiplicity hwI hgr hMcomm hδ η hηI).trans ?_)
  · rw [finrank_jacquetWeightSpace_eq_card hw hMcomm, finrank_jacquetWeightSpace_eq_card hwI hMcomm]
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, hall, true_and]
    exact ⟨And.right, fun he => ⟨hmem w he, he⟩⟩
  · unfold fixedWeightMultiplicity
    apply congrArg Nat.cast
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, hall, true_and]
    exact ⟨fun he => ⟨hmem w he.2, he⟩, And.right⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.CyclicBorelAction
