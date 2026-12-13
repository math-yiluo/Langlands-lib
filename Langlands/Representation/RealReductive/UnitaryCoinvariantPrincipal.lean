import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFrobeniusProof
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof
import Langlands.Representation.RealReductive.GKModuleMaximalQuotient
import Langlands.Representation.RealReductive.UnitaryTensoringImage
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.LanglandsClassification.HilbertQuotientCoefficientTransfer
import Langlands.Representation.RealReductive.BifiniteInductionObstruction

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Langlands.Archimedean
open scoped InnerProductSpace TensorProduct Topology ComplexConjugate

namespace Langlands.RealReductive.UnitaryCoinvariants

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w w'
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

variable (X : GKModule.{u,v,w} R) (hP : P.IsMinimal)

/-- Choose the irreducible compact Levi quotient above the prescribed single weight. -/
private theorem maximal_at_weight
    [FiniteDimensional ℂ (X.Space ⧸ X.nilradicalPower P 1)]
    (H₀ : P.splitPart) (c₀ : ℂ) (f : X.Space →ₗ[ℂ] ℂ)
    (hf : f ≠ 0) (hn : X.nilradicalPower P 1 ≤ f.ker)
    (hc : ∀ x, f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ]
      (⟨(H₀ : 𝔸), P.splitPart_le H₀.2⟩ : R.lieAlgebra)) x) = c₀ * f x) :
    ∃ (U : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1)) (μ : P.splitPart →ₗ[ℝ] ℂ),
      μ H₀ = c₀ ∧ U ≠ ⊤ ∧ (∀ m, ∀ q ∈ U, X.nilradicalQuotientZeroLevi P hP m q ∈ U) ∧
      (∀ W : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1), U ≤ W →
        (∀ m, ∀ q ∈ W, X.nilradicalQuotientZeroLevi P hP m q ∈ W) → W = U ∨ W = ⊤) ∧
      ∀ H q, X.nilradicalQuotientSplit P H q - μ H • q ∈ U := by
  classical
  let Q := X.Space ⧸ X.nilradicalPower P 1
  let A : Module.End ℂ Q := X.nilradicalQuotientSplit P H₀ - c₀ • LinearMap.id
  let F : Q →ₗ[ℂ] ℂ := (X.nilradicalPower P 1).liftQ f hn
  have hA : LinearMap.range A ≠ ⊤ := by
    intro h
    apply hf
    ext x
    obtain ⟨q, hq⟩ := LinearMap.range_eq_top.mp h ((X.nilradicalPower P 1).mkQ x)
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    change F ((X.nilradicalPower P 1).mkQ x) = 0
    rw [← hq, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul]
    exact sub_eq_zero.mpr (hc y)
  let S : Set (Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1)) :=
    Set.range (X.nilradicalQuotientZeroLevi P hP) ∪ Set.range (X.nilradicalQuotientSplit P)
  have hcomm : ∀ H, ∀ T ∈ S, Commute (X.nilradicalQuotientSplit P H) T := by
    rintro H T (⟨m, rfl⟩ | ⟨H', rfl⟩)
    · exact X.commute_nilradicalQuotientSplit_zeroLevi P hP H m
    · exact X.commute_nilradicalQuotientSplit P H H'
  have hstable : ∀ T ∈ S, ∀ q ∈ LinearMap.range A, T q ∈ LinearMap.range A := by
    rintro T hT _ ⟨q, rfl⟩
    refine ⟨T q, ?_⟩
    simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, ← Module.End.mul_apply, (hcomm H₀ T hT).eq]
    rfl
  obtain ⟨U, ⟨hAU,hU,hUinv⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {W : Submodule ℂ Q | LinearMap.range A ≤ W ∧ W ≠ ⊤ ∧ ∀ T ∈ S, ∀ q ∈ W, T q ∈ W}
    ⟨_, le_rfl, hA, hstable⟩
  have hUmax : ∀ W : Submodule ℂ Q, U ≤ W → (∀ T ∈ S, ∀ q ∈ W, T q ∈ W) →
      W = U ∨ W = ⊤ := by
    intro W hUW hW
    by_cases hw : W = ⊤
    · exact Or.inr hw
    left
    by_contra hne
    exact hmax W ⟨hAU.trans hUW, hw, hW⟩ (lt_of_le_of_ne hUW (Ne.symm hne))
  have hscalar : ∀ H, ∃ c : ℂ, ∀ q, X.nilradicalQuotientSplit P H q - c • q ∈ U := fun H =>
    exists_smul_sub_mem_of_maximal_invariant S U hU hUinv hUmax _
      (hUinv _ (Or.inr ⟨H, rfl⟩)) (hcomm H)
  choose c hc using hscalar
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∉ U := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hU (eq_top_iff.mpr fun q _ => h q)
  have hzero : ∀ a : ℂ, a • q₀ ∈ U → a = 0 := fun a ha => by
    by_contra h
    exact hq₀ ((Submodule.smul_mem_iff U h).mp ha)
  have hadd : ∀ H H' : P.splitPart, c (H + H') = c H + c H' := by
    intro H H'
    have h := U.sub_mem (U.sub_mem (hc (H + H') q₀) (hc H q₀)) (hc H' q₀)
    rw [X.nilradicalQuotientSplit_add P, LinearMap.add_apply] at h
    have h' : (c H + c H' - c (H + H')) • q₀ ∈ U := by
      convert h using 1
      rw [sub_smul, add_smul]
      abel
    exact (sub_eq_zero.mp (hzero _ h')).symm
  have hsmul : ∀ (r : ℝ) (H : P.splitPart), c (r • H) = (r : ℂ) * c H := by
    intro r H
    have h := U.sub_mem (hc (r • H) q₀) (U.smul_mem (r : ℂ) (hc H q₀))
    rw [X.nilradicalQuotientSplit_smul P, LinearMap.smul_apply] at h
    have h' : ((r : ℂ) * c H - c (r • H)) • q₀ ∈ U := by
      convert h using 1
      rw [sub_smul, mul_smul, smul_sub]
      abel
    exact (sub_eq_zero.mp (hzero _ h')).symm
  let μ : P.splitPart →ₗ[ℝ] ℂ :=
    { toFun := c
      map_add' := hadd
      map_smul' := fun r H => by
        rw [hsmul, RingHom.id_apply, Complex.real_smul] }
  have he : μ H₀ = c₀ := by
    apply sub_eq_zero.mp
    apply hzero
    rw [sub_smul]
    have ha : X.nilradicalQuotientSplit P H₀ q₀ - c₀ • q₀ ∈ U :=
      hAU (LinearMap.mem_range_self A q₀)
    simpa only [sub_sub_sub_cancel_left] using! U.sub_mem ha (hc H₀ q₀)
  refine ⟨U, μ, he, hU, fun m q hq => hUinv _ (Or.inl ⟨m, rfl⟩) q hq,
    fun W hUW hW => hUmax W hUW ?_, hc⟩
  rintro T (⟨m, rfl⟩ | ⟨H, rfl⟩) q hq
  · exact hW m q hq
  · rw [← sub_add_cancel (X.nilradicalQuotientSplit P H q) (c H • q)]
    exact W.add_mem (hUW (hc H q)) (W.smul_mem _ hq)

include hP in
/-- Frobenius reciprocity with the specified value of the inducing parameter. -/
theorem principal_at_weight (hR : R.IsInnerType) (hi : X.IsIrreducible) (ha : X.IsAdmissible)
    (H₀ : P.splitPart) (c₀ : ℂ) (f : X.Space →ₗ[ℂ] ℂ)
    (hf : f ≠ 0) (hn : X.nilradicalPower P 1 ≤ f.ker)
    (hc : ∀ x, f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ]
      (⟨(H₀ : 𝔸), P.splitPart_le H₀.2⟩ : R.lieAlgebra)) x) = c₀ * f x) :
    ∃ (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
      σ.IsIrreducible ∧ σ.IsUnitary ∧ FiniteDimensional ℂ σ.Space ∧ ν H₀ + P.rho H₀ = c₀ ∧
      ∃ T : X.Space →ₗ[ℂ] harishChandraSpace R (P.normalizedInduction σ ν).toFrechet,
        X.IsIntertwiner (GKModule.ofHilbertRepresentation R (P.normalizedInduction σ ν)) T ∧ T ≠ 0 := by
  classical
  have := GKModule.finiteDimensional_quotient_nilradicalPower_one P X
    (osborneFiniteGeneration 𝔸 G R hR P hP X ha (X.isFinitelyGenerated_of_isIrreducible hi))
  obtain ⟨U, μ, he, hU, hUinv, hUmax, hμ⟩ := maximal_at_weight X hP H₀ c₀ f hf hn hc
  have : CompactSpace P.zeroLeviSubgroup := P.compactSpace_zeroLeviSubgroup hP
  have : Nontrivial ((X.Space ⧸ X.nilradicalPower P 1) ⧸ U) :=
    Submodule.Quotient.nontrivial_iff.mpr hU
  let A : P.zeroLeviSubgroup →* Module.End ℂ ((X.Space ⧸ X.nilradicalPower P 1) ⧸ U) :=
    quotientEndHom (X.nilradicalQuotientZeroLevi P hP) U hUinv
  let π₀ : X.Space →ₗ[ℂ] (X.Space ⧸ X.nilradicalPower P 1) ⧸ U :=
    U.mkQ ∘ₗ (X.nilradicalPower P 1).mkQ
  have hπ₀ : Function.Surjective π₀ :=
    (Submodule.mkQ_surjective U).comp (Submodule.mkQ_surjective _)
  have hAπ : ∀ m x, A m (π₀ x) = π₀ (X.compactAction (P.zeroLeviToCompact hP m) x) :=
    fun _ _ => rfl
  have hAc : ∀ (v : (X.Space ⧸ X.nilradicalPower P 1) ⧸ U)
      (ℓ : ((X.Space ⧸ X.nilradicalPower P 1) ⧸ U) →ₗ[ℂ] ℂ), Continuous fun m => ℓ (A m v) := by
    intro v ℓ
    obtain ⟨x, rfl⟩ := hπ₀ v
    simp only [hAπ]
    exact (X.compatible.2.1 x (ℓ ∘ₗ π₀)).comp (P.continuous_zeroLeviToCompact hP)
  obtain ⟨σ, e, hfd, hunit, hσ⟩ :=
    exists_unitary_hilbertRepresentation_of_compact.{v, w, w} A hAc
  have hirr : σ.IsIrreducible := by
    refine ⟨e.symm.surjective.nontrivial, fun W _ hW => ?_⟩
    let W' : Submodule ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
      (W.comap e.toLinearMap).comap U.mkQ
    have hmemW' : ∀ q, q ∈ W' ↔ e (U.mkQ q) ∈ W := fun _ => Iff.rfl
    have hUW : U ≤ W' := fun q hq => by
      rw [hmemW', Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hq, map_zero]
      exact W.zero_mem
    have hW' : ∀ m, ∀ q ∈ W', X.nilradicalQuotientZeroLevi P hP m q ∈ W' := by
      intro m q hq
      rw [hmemW'] at hq ⊢
      have h : U.mkQ (X.nilradicalQuotientZeroLevi P hP m q) = A m (U.mkQ q) := rfl
      rw [h, ← hσ]
      exact hW m _ hq
    rcases hUmax W' hUW hW' with h | h
    · left
      rw [eq_bot_iff]
      intro s hs
      obtain ⟨v, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective U v
      have hq : q ∈ U := h ▸ (hmemW' q).mpr hs
      rw [(Submodule.mkQ_apply U q), (Submodule.Quotient.mk_eq_zero U).mpr hq, map_zero]
      exact Submodule.zero_mem _
    · right
      rw [eq_top_iff]
      intro s _
      obtain ⟨v, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective U v
      exact (hmemW' q).mp (h ▸ Submodule.mem_top)
  let ν : P.ComplexDual := μ - (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap ∘ₗ P.rho
  let d : MinimalPrincipalSeriesData.{u, v, w} P := ⟨σ, ν, hirr, hunit, hfd⟩
  let Y : d.HarishChandraModule :=
    ⟨harishChandraKAction R _, harishChandraLieAction R _, isHarishChandraModuleOf_harishChandra R _⟩
  let S : X.Space →ₗ[ℂ] σ.Space := e.toLinearMap ∘ₗ π₀
  have hS : Function.Surjective S := e.surjective.comp hπ₀
  have h1 : ∀ Y' : R.lieAlgebra, (Y' : 𝔸) ∈ P.nilradical →
      ∀ x, S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y') x) = 0 := by
    intro Y' hY' x
    have hmem := X.lieAction_mem_nilradicalPower_one P (P.one_tmul_mem_complexNilradical hY') x
    show e (U.mkQ ((X.nilradicalPower P 1).mkQ _)) = 0
    rw [Submodule.mkQ_apply (X.nilradicalPower P 1),
      (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero, map_zero]
  have h2 : ∀ (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : X.Space),
      S (X.compactAction ⟨m, hm⟩ x) = d.inducing.action m (S x) := by
    intro m hm x
    show e (π₀ (X.compactAction (P.zeroLeviToCompact hP m) x)) = σ.action m (e (π₀ x))
    rw [hσ, hAπ]
  have h3 : ∀ (H : P.splitPart) (x : X.Space),
      S (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : 𝔸), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        (d.exponent H + (P.rho H : ℂ)) • S x := by
    intro H x
    have hν : d.exponent H + (P.rho H : ℂ) = μ H := by
      show (μ - (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap ∘ₗ P.rho) H + (P.rho H : ℂ) = μ H
      rw [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, sub_add_cancel]
    rw [hν]
    show e (U.mkQ ((X.nilradicalPower P 1).mkQ _)) =
      μ H • e (U.mkQ ((X.nilradicalPower P 1).mkQ x))
    rw [← map_smul, ← map_smul]
    congr 1
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply U, Submodule.Quotient.mk_eq_zero]
    exact hμ H _
  obtain ⟨T, hT, hTae⟩ := minimalPrincipalSeriesFrobenius 𝔸 G R P hP d X S h1 h2 h3 Y
  refine ⟨σ, ν, hirr, hunit, hfd, (sub_add_cancel (μ H₀) (P.rho H₀ : ℂ)).trans he, T, hT, ?_⟩
  intro h
  have : Nontrivial σ.Space := hirr.1
  obtain ⟨s, hs⟩ := exists_ne (0 : σ.Space)
  obtain ⟨x, rfl⟩ := hS s
  have hTx : T x = 0 := LinearMap.congr_fun h x
  have hae := hTae x
  rw [hTx] at hae
  have h0 : (((0 : Y.toGKModule.Space).1.1 : Lp d.inducing.Space 2 R.maximalCompactHaar) :
      R.maximalCompact → d.inducing.Space) =ᵐ[R.maximalCompactHaar] 0 :=
    Lp.coeFn_zero _ _ _
  have hf : (fun k : R.maximalCompact => S (X.compactAction k⁻¹ x)) =ᵐ[R.maximalCompactHaar]
      fun _ => 0 := hae.symm.trans h0
  have hcont : Continuous fun k : R.maximalCompact => S (X.compactAction k⁻¹ x) :=
    continuous_of_forall_linearMap_comp fun ℓ =>
      (X.compatible.2.1 x (ℓ ∘ₗ S)).comp continuous_inv
  have h1' := congrFun ((hcont.ae_eq_iff_eq R.maximalCompactHaar continuous_const).mp hf) 1
  simp only [inv_one, map_one, Module.End.one_apply] at h1'
  exact hs h1'

open private BifiniteInduction.hc_map BifiniteInduction.compact_map from
  Langlands.Representation.RealReductive.BifiniteInductionObstruction

/-- A nonzero vector in the dual induction against which all compact-finite
coefficients are bounded. -/
theorem bounded_dual (hR : R.IsInnerType) (hi : X.IsIrreducible) (ha : X.IsAdmissible)
    (hu : R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hirr : σ.IsIrreducible) (hunit : σ.IsUnitary)
    (T : X.Space →ₗ[ℂ] harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hT : X.IsIntertwiner (GKModule.ofHilbertRepresentation R (P.normalizedInduction σ ν)) T)
    (hne : T ≠ 0) :
    let W := P.normalizedInduction σ (P.hermitianDualExponent ν)
    ∃ a : harishChandraSpace R W.toFrechet, a.val ≠ 0 ∧
      ∀ y : harishChandraSpace R W.toFrechet, ∃ C : ℝ, ∀ g : G,
        ‖@inner ℂ W.Space _ a.val (W.action g y.val)‖ ≤ C := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨π, i, hiπ⟩ := UnitaryCompletion.exists_isUnitaryGlobalization b X.compatible ha
    (fun Y => hb ((1 : ℂ) ⊗ₜ[ℝ] Y) ⟨Y, rfl⟩)
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π (hiπ.isIrreducible hi) hiπ.1
  let η := P.hermitianDualExponent ν
  let V := P.normalizedInduction σ ν
  let W := P.normalizedInduction σ η
  let U := T.comp i.symm.toLinearMap
  have hU : (GKModule.ofHilbertRepresentation R π).IsIntertwiner
      (GKModule.ofHilbertRepresentation R V) U := by
    constructor
    · intro k x
      obtain ⟨x, rfl⟩ := i.surjective x
      change T (i.symm (harishChandraKAction R π.toFrechet k (i x))) = _
      change _ = harishChandraKAction R V.toFrechet k (T (i.symm (i x)))
      rw [← hiπ.map_k, i.symm_apply_apply, i.symm_apply_apply]
      exact hT.1 k x
    · intro Z x
      obtain ⟨x, rfl⟩ := i.surjective x
      change T (i.symm (harishChandraLieAction R π.toFrechet Z (i x))) = _
      change _ = harishChandraLieAction R V.toFrechet Z (T (i.symm (i x)))
      rw [← hiπ.map_lie, i.symm_apply_apply, i.symm_apply_apply]
      exact hT.2 Z x
  obtain ⟨_, hA⟩ := (inductionBasicStatement 𝔸 G R P hR).2.2 σ hunit hirr
  have hV : IsAdmissibleLC V.action R.maximalCompact := (hA ν).1
  have hW : IsAdmissibleLC W.action R.maximalCompact := (hA η).1
  have hKV := normalizedInductionCompactUnitary P σ ν
  have hKW := normalizedInductionCompactUnitary P σ η
  obtain ⟨e, he⟩ := normalizedInductionHermitianPairing inductionBasicStatement
    normalizedInductionSmoothComparison hR P σ ν hunit hirr
  have heK := BifiniteInduction.compact_map (V := V) (W := W) e he hKW
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  refine ⟨⟨_, BifiniteInduction.hc_map (V := V) (W := W) e heK hW (T x)⟩,
    fun h => hx (Subtype.ext (e.injective (h.trans (map_zero e).symm))), ?_⟩
  intro y
  have hs (k : R.maximalCompact) (a : W.Space) :
      e.symm (W.action (k : G) a) = V.action (k : G) (e.symm a) := by
    apply e.injective
    rw [e.apply_symm_apply, heK, e.apply_symm_apply]
  let y' : harishChandraSpace R V.toFrechet :=
    ⟨_, BifiniteInduction.hc_map (V := W) (W := V) e.symm hs hV y⟩
  obtain ⟨z, hz⟩ := hilbertQuotientCoefficientTransfer (R := R) V π
    _ _ (isHarishChandraModuleOf_harishChandra R V.toFrechet)
    _ _ (isHarishChandraModuleOf_harishChandra R π.toFrechet)
    (GKModule.ofHilbertRepresentation R V) LinearMap.id U
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hU (fun x => ⟨x,rfl⟩) hV hadm hKV
    (fun k => hiπ.1 k) y' (by intro a h; change a = 0 at h; rw [h]; exact inner_zero_right _)
  let z₀ : π.Space := z.val
  let x₀ : π.Space := (i x).val
  refine ⟨‖z₀‖ * ‖x₀‖, fun g => ?_⟩
  let a : V.Space := (T x).val
  change ‖⟪e a, W.action g y.val⟫_ℂ‖ ≤ _
  have hcancel : V.action g (V.action g⁻¹ a) = a := by
    change (V.action g * V.action g⁻¹) a = a
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hp := he g (V.action g⁻¹ a) y.val
  rw [hcancel] at hp
  rw [hp, ← e.apply_symm_apply y.val, e.inner_map_map, ← inner_conj_symm, RCLike.norm_conj]
  have heq : T x = U (i x) := by simp [U]
  have hnorm : ‖π.action g⁻¹ x₀‖ = ‖x₀‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hiπ.1, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  exact (congrArg norm (hz (T x) (i x) heq g⁻¹)).trans_le
    ((norm_inner_le_norm z₀ (π.action g⁻¹ x₀)).trans_eq (congrArg (‖z₀‖ * ·) hnorm))

end Langlands.RealReductive.UnitaryCoinvariants
