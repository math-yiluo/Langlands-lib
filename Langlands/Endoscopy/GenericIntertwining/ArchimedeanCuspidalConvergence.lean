import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalConvergenceStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalLeviGrowth
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalWhittakerGrowth
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence

/-! # Proof of absolute convergence of Jacquet integrals for discrete series inducing data -/

noncomputable section

namespace Langlands

open RealReductive RealReductive.ParabolicPair MeasureTheory Filter Set
open scoped _root_.Topology
open private oppositeRayConj oppositeRayConj_add oppositeLogBall isCompact_oppositeLogBall
  exists_oppositeRay_mem_logBall exists_splitCoord_lower_on_oppositeShell from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability
open private integrable_of_exp_cover from
  Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence
open private opposite_conj_mem from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace RealReductive.ParabolicPair

variable (P : ParabolicPair R)

local notation "N̄" => P.coverNbar (MonoidHom.id G)

private theorem list_prod_le_pow {l : List ℝ} {M : ℝ} (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have hl : ∀ y ∈ l, 0 ≤ y ∧ y ≤ M := fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul hx.2 (ih hl) (List.prod_nonneg fun y hy => (hl y hy).1) (hx.1.trans hx.2)

/-- A continuous functional on the smooth vectors of a unitary representation of the zero
Levi, evaluated after the inverse of the zero Levi component of an element of the opposite
radical, grows at most polynomially in `exp (2 ρ(H))`, where `H` is the split coordinate
of that element; the bound is by finitely many derivatives of the vector. -/
theorem exists_norm_dual_zeroLeviPart_inv_le {σ : HilbertRepresentation.{v, b} P.zeroLeviSubgroup}
    (hσ : σ.IsUnitary) {ω : Module.Dual ℂ σ.Space}
    (hω : IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet
      (ω.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype)) :
    ∃ (W : Finset (List P.zeroLevi.lieAlgebra)) (C : ℝ) (r : ℕ), 0 ≤ C ∧
      ∀ (m : N̄) (x : σ.Space), x ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet →
        ‖ω (σ.action (P.zeroLeviPart (P.inducingLevi (P.inducingPart (m : G))))⁻¹ x)‖ ≤
          C * (1 + Real.exp (2 * P.rho (P.inductionSplitCoord (m : G)))) ^ r *
            ∑ w ∈ W, @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w x) := by
  classical
  obtain ⟨S, C₀, hC₀, hS⟩ := exists_norm_action_le hσ hω
  let 𝔪 := P.zeroLevi.lieAlgebra
  let b := Module.finBasis ℝ 𝔪
  let j : 𝔪 →ₗ[ℝ] 𝔸 :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨L, hL⟩ := b.exists_sum_abs_repr_le_norm j Subtype.val_injective
  let L' := max L 0
  have hlevi (X : 𝔪) : (X : 𝔸) ∈ P.leviLie :=
    (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp X.property).1
  choose CA hCA hA using fun X : 𝔪 => P.exists_norm_ad_zeroLeviPart_le (hlevi X)
  let Λ : Finset 𝔪 := S.biUnion List.toFinset
  let C₁ := ∑ X ∈ Λ, CA X
  have hC₁ (X : 𝔪) (hX : X ∈ Λ) : CA X ≤ C₁ :=
    Finset.single_le_sum (f := CA) (fun Y _ => (hCA Y).le) hX
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun Y _ => (hCA Y).le
  let r := S.sup List.length
  let W : Finset (List 𝔪) := S.biUnion fun Xs =>
    Finset.univ.image fun J : Fin Xs.length → Fin (Module.finrank ℝ 𝔪) =>
      List.ofFn fun k => b (J k)
  refine ⟨W, C₀ * S.card * (L' * C₁ + 1) ^ r, r, by positivity, fun m x hx => ?_⟩
  set m₀ := P.zeroLeviPart (P.inducingLevi (P.inducingPart (m : G)))
  set E := 1 + Real.exp (2 * P.rho (P.inductionSplitCoord (m : G)))
  have hE : 1 ≤ E := le_add_of_nonneg_right (Real.exp_pos _).le
  let M := (L' * C₁ + 1) * E
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (mul_nonneg (le_max_right L 0) hC₁0)) hE
  let T := ∑ w ∈ W, @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w x)
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hletter (Xs : List 𝔪) (hXs : Xs ∈ S) :
      ∀ Y ∈ Xs.map (P.zeroLevi.adjoint m₀), 0 ≤ ∑ i, |b.repr Y i| ∧ ∑ i, |b.repr Y i| ≤ M := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hY
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    have hXΛ : X ∈ Λ := Finset.mem_biUnion.mpr ⟨Xs, hXs, List.mem_toFinset.mpr hX⟩
    have had : j (P.zeroLevi.adjoint m₀ X) = R.ad (m₀ : G) (X : 𝔸) := by
      change ((P.zeroLevi.adjoint m₀ X : 𝔪) : 𝔸) = _
      rw [RealReductiveGroup.coe_adjoint_apply, P.zeroLevi_toUnits_apply, R.ad_apply]
    calc ∑ i, |b.repr (P.zeroLevi.adjoint m₀ X) i|
        ≤ L * ‖j (P.zeroLevi.adjoint m₀ X)‖ := hL _
      _ ≤ L' * ‖j (P.zeroLevi.adjoint m₀ X)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
      _ ≤ L' * (C₁ * E) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right L 0)
          rw [had]
          exact (hA X m).trans (mul_le_mul_of_nonneg_right (hC₁ X hXΛ) (by positivity))
      _ ≤ M := by
          change L' * (C₁ * E) ≤ (L' * C₁ + 1) * E
          nlinarith [le_max_right L 0]
  have hword (Xs : List 𝔪) (hXs : Xs ∈ S) :
      @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet
        (Xs.map (P.zeroLevi.adjoint m₀)) x) ≤ M ^ r * T := by
    have h := seminorm_iteratedLieDerivativeFrechet_append_le b (normSeminorm ℂ σ.Space) hx
      (Xs.map (P.zeroLevi.adjoint m₀)) []
    simp only [List.nil_append] at h
    refine h.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hM) _))
    · refine (list_prod_le_pow (M := M) ?_).trans ?_
      · intro y hy
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hy
        exact hletter Xs hXs Y hY
      · rw [List.length_map, List.length_map]
        exact pow_le_pow_right₀ hM (Finset.le_sup (f := List.length) hXs)
    · have hinj : Set.InjOn (fun J : Fin (Xs.map (P.zeroLevi.adjoint m₀)).length →
          Fin (Module.finrank ℝ 𝔪) => List.ofFn fun k => b (J k)) Set.univ := by
        intro J _ J' _ hJ
        funext k
        exact b.injective (congrFun (List.ofFn_injective hJ) k)
      have hsum : ∑ J : Fin (Xs.map (P.zeroLevi.adjoint m₀)).length →
          Fin (Module.finrank ℝ 𝔪), normSeminorm ℂ σ.Space
            (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet (List.ofFn fun k => b (J k)) x) =
          ∑ w ∈ Finset.univ.image (fun J : Fin (Xs.map (P.zeroLevi.adjoint m₀)).length →
            Fin (Module.finrank ℝ 𝔪) => List.ofFn fun k => b (J k)),
              @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w x) :=
        (Finset.sum_image (f := fun w => @norm σ.Space _
          (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w x))
          fun J _ J' _ => hinj trivial trivial).symm
      refine hsum.le.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _)
      intro w hw
      obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_biUnion.mpr ⟨Xs, hXs, Finset.mem_image.mpr ⟨fun k => J (Fin.cast ?_ k),
        Finset.mem_univ _, ?_⟩⟩
      · simp
      · simp only [List.length_map]
  have h := hS m₀⁻¹ x hx
  rw [inv_inv] at h
  calc ‖ω (σ.action m₀⁻¹ x)‖ = ‖ω.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype
        ⟨σ.action m₀⁻¹ x, action_mem_smoothVectorsFrechet m₀⁻¹ hx⟩‖ := rfl
    _ ≤ C₀ * ∑ Xs ∈ S, @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet
          (Xs.map (P.zeroLevi.adjoint m₀)) x) := h
    _ ≤ C₀ * ∑ Xs ∈ S, M ^ r * T :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Xs hXs => hword Xs hXs) hC₀
    _ = C₀ * S.card * (L' * C₁ + 1) ^ r * E ^ r * T := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
        ring

end RealReductive.ParabolicPair

namespace Endoscopy.GenericIntertwining.SmoothModel

variable {P : ParabolicPair R}

local notation "N̄" => P.coverNbar (MonoidHom.id G)

section Sections

variable {σ : HilbertRepresentation.{v, b} P.zeroLeviSubgroup} {ν : P.ComplexDual}

private theorem continuous_translate_inv (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν) :
    Continuous[_, P.smoothInductionTopology σ ν]
      (fun g : G => P.normalizedInductionTranslation σ ν g⁻¹ F) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  exact (P.continuous_smoothInductionTranslation σ ν hσ).comp
    (continuous_inv.prodMk continuous_const)

private theorem continuous_norm_derivative (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν)
    (w : List P.zeroLevi.lieAlgebra) :
    Continuous fun g : G =>
      @norm σ.Space _ (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w (F.val g)) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  have h := (continuous_derivative_one σ ν w).comp (continuous_translate_inv hσ F)
  have h' : @Continuous G σ.Space _ _ (fun g : G =>
      iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w
        ((P.normalizedInductionTranslation σ ν g⁻¹ F).val 1)) := h
  refine (continuous_norm.comp h').congr fun g => ?_
  have he : (g⁻¹)⁻¹ * 1 = g := by group
  exact congrArg (fun y => @norm σ.Space _
    (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w (F.val y))) he

private theorem exists_bound_compact (hσ : σ.IsUnitary) (F : P.normalizedInductionSmooth σ ν)
    (W : Finset (List P.zeroLevi.lieAlgebra)) (k : G) :
    ∃ D : ℝ, ∀ κ : R.maximalCompact, ∑ w ∈ W, @norm σ.Space _
      (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w (F.val (k * κ))) ≤ D := by
  have hc : Continuous fun κ : R.maximalCompact => ∑ w ∈ W, @norm σ.Space _
      (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet w (F.val (k * κ))) :=
    continuous_finsetSum W fun w _ =>
      (continuous_norm_derivative hσ F w).comp (continuous_const.mul continuous_subtype_val)
  have : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  obtain ⟨D, hD⟩ := (isCompact_range hc).bddAbove
  exact ⟨D, fun κ => hD ⟨κ, rfl⟩⟩

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}
  {ω : Module.Dual ℂ σ.Space}

private theorem norm_integrand_eq (hχ : ∀ n, ‖(χ n : ℂ)‖ = 1) (F : P.normalizedInductionSmooth σ ν)
    (n : c.domain) (m : N̄) (hm : (m : G) = c.long⁻¹ * (n : G)⁻¹ * c.long) :
    ‖integrand c χ ω F n‖ = Real.exp (-(ν (P.inductionSplitCoord (m : G))).re -
        P.rho (P.inductionSplitCoord (m : G))) *
      ‖ω (σ.action (P.zeroLeviPart (P.inducingLevi (P.inducingPart (m : G))))⁻¹
        (F.val (c.long * P.compactPart (m : G))))‖ := by
  have he : (n : G)⁻¹ * c.long = c.long * P.compactPart (m : G) * P.inducingPart (m : G) := by
    rw [mul_assoc, P.compactPart_mul_inducingPart, hm]
    group
  unfold integrand
  rw [norm_mul, norm_inv, hχ, inv_one, mul_one, he,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.property, P.inducingRep_apply,
    map_inv, P.splitCoord_inv, map_inv, smul_apply, map_smul, norm_smul,
    Complex.norm_exp, Complex.add_re, Complex.ofReal_re, map_neg, map_neg, Complex.neg_re,
    sub_eq_add_neg]
  rfl

private theorem continuous_integrand (hσ : σ.IsUnitary) (hω : SmoothWhittaker c χ σ ω)
    (hχ : Continuous fun n : U => (χ n : ℂ)) (F : P.normalizedInductionSmooth σ ν) :
    Continuous (integrand c χ ω F) := by
  have h1 : Continuous fun g : G => ω (F.val g) := by
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
    refine ((hω.continuous_eval ν).comp (continuous_translate_inv hσ F)).congr fun g => ?_
    have he : (g⁻¹)⁻¹ * 1 = g := by group
    exact congrArg (fun y => ω (F.val y)) he
  have h2 : Continuous fun n : c.domain => (χ (Subgroup.inclusion c.le n) : ℂ) :=
    hχ.comp (continuous_subtype_val.subtype_mk fun n => c.le n.2)
  exact (h1.comp ((continuous_subtype_val.inv).mul continuous_const)).mul
    (h2.inv₀ fun n => (χ _).ne_zero)

end Sections

section Domain

variable [MeasurableSpace G] {U : Subgroup G} (c : JacquetCell U)

private theorem conj_inv_mem (hc : c.opp = N̄) (n : c.domain) :
    c.long⁻¹ * (n : G)⁻¹ * c.long ∈ N̄ :=
  hc ▸ (c.mem_domain _).mp (c.domain.inv_mem n.property)

private theorem conj_mem (hc : c.opp = N̄) {a : G} (ha : a ∈ P.leviSubgroup) (n : c.domain) :
    c.long * a * c.long⁻¹ * n * (c.long * a * c.long⁻¹)⁻¹ ∈ c.domain := by
  have hn : c.long⁻¹ * (n : G) * c.long ∈ N̄ := hc ▸ (c.mem_domain n).mp n.property
  refine (c.mem_domain _).mpr ?_
  have he : c.long⁻¹ * (c.long * a * c.long⁻¹ * n * (c.long * a * c.long⁻¹)⁻¹) * c.long =
      a * (c.long⁻¹ * (n : G) * c.long) * a⁻¹ := by group
  rw [he, hc]
  exact opposite_conj_mem P ha ⟨_, hn⟩

/-- Conjugation of the domain by the conjugate under the long representative of the
exponential of the regular element of the split part. -/
private def domainConj (hc : c.opp = N̄) : c.domain ≃ₜ* c.domain where
  toFun n := ⟨_, conj_mem c hc (P.splitPartExp P.regularElement).property n⟩
  invFun n := ⟨_, conj_mem c hc (P.leviSubgroup.inv_mem
    (P.splitPartExp P.regularElement).property) n⟩
  left_inv n := Subtype.ext (by simp only; group)
  right_inv n := Subtype.ext (by simp only; group)
  map_mul' m n := Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

private theorem domainConj_iterate (hc : c.opp = N̄) (j : ℕ) (z : c.domain) (m : N̄)
    (hm : (m : G) = c.long⁻¹ * (z : G)⁻¹ * c.long) :
    (oppositeRayConj P (j : ℝ) m : G) =
      c.long⁻¹ * (((domainConj c hc)^[j] z : c.domain) : G)⁻¹ * c.long := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, Function.iterate_zero_apply, ← hm]
    exact P.splitFlow_zero P.regularElement (m : G)
  | succ j ih =>
    have hcast : ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by push_cast; ring
    rw [hcast, oppositeRayConj_add P 1 j m, Function.iterate_succ_apply']
    change (P.splitPartExp ((1 : ℝ) • P.regularElement) : G) * (oppositeRayConj P (j : ℝ) m : G) *
      (P.splitPartExp ((1 : ℝ) • P.regularElement) : G)⁻¹ = _
    rw [one_smul, ih]
    change _ = c.long⁻¹ * (c.long * (P.splitPartExp P.regularElement : G) * c.long⁻¹ *
      (((domainConj c hc)^[j] z : c.domain) : G) *
      (c.long * (P.splitPartExp P.regularElement : G) * c.long⁻¹)⁻¹)⁻¹ * c.long
    group

private theorem exists_compact_core (hc : c.opp = N̄) :
    ∃ K : Set c.domain, IsCompact K ∧ ∀ (z : c.domain) (m : N̄),
      (m : G) = c.long⁻¹ * (z : G)⁻¹ * c.long → m ∈ oppositeLogBall P → z ∈ K := by
  have hmem (m : N̄) : c.long * (m : G)⁻¹ * c.long⁻¹ ∈ c.domain := by
    refine (c.mem_domain _).mpr ?_
    have he : c.long⁻¹ * (c.long * (m : G)⁻¹ * c.long⁻¹) * c.long = (m : G)⁻¹ := by group
    rw [he, hc]
    exact inv_mem m.property
  let f (m : N̄) : c.domain := ⟨_, hmem m⟩
  have hf : Continuous f :=
    ((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).subtype_mk _
  refine ⟨f '' oppositeLogBall P, (isCompact_oppositeLogBall P).image hf,
    fun z m hm hball => ⟨m, hball, Subtype.ext ?_⟩⟩
  change c.long * (m : G)⁻¹ * c.long⁻¹ = z
  rw [hm]
  group

end Domain

section Measure

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} (c : JacquetCell U)

omit [BorelSpace G] in
private theorem isClosed_domain (hc : c.opp = N̄) : IsClosed (c.domain : Set G) := by
  have h : (c.domain : Set G) = (fun g => c.long⁻¹ * g * c.long) ⁻¹' (N̄ : Set G) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_preimage]
    rw [c.mem_domain, hc]
  rw [h]
  refine IsClosed.preimage ((continuous_const.mul continuous_id).mul continuous_const) ?_
  rw [P.coverNbar_id]
  exact P.oppositePair.isClosed_nilradicalSubgroup

/-- The conjugation `domainConj` scales the Haar measure of the domain by a fixed
exponential factor. -/
private theorem exists_map_iterate (hc : c.opp = N̄) :
    ∃ a : ℝ, ∀ j : ℕ, c.μ.map ((domainConj c hc)^[j + 1]) =
      ENNReal.ofReal (Real.exp (((j : ℝ) + 1) * a)) • c.μ := by
  have : LocallyCompactSpace G := R.locallyCompactSpace
  have : SecondCountableTopology G := R.secondCountableTopology
  have : TopologicalSpace.PseudoMetrizableSpace G :=
    R.isEmbedding_complexMatrixRealization.isInducing.pseudoMetrizableSpace
  have : LocallyCompactSpace c.domain :=
    (isClosed_domain c hc).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : Measure.IsHaarMeasure c.μ := c.haar
  have : TopologicalSpace.PseudoMetrizableSpace c.domain :=
    Topology.IsInducing.subtypeVal.pseudoMetrizableSpace
  have : SigmaCompactSpace c.domain := inferInstance
  have : Measure.Regular c.μ := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure c.μ
  set θ := domainConj c hc
  have hθ : Measurable θ := (map_continuous θ).measurable
  have hpos := mulEquivHaarChar_pos θ
  have hxpos : (0 : ℝ) < mulEquivHaarChar θ := hpos
  have h1 : c.μ.map θ = ENNReal.ofReal (Real.exp (-Real.log (mulEquivHaarChar θ))) • c.μ := by
    have hx : (mulEquivHaarChar θ : ENNReal) ≠ 0 := by exact_mod_cast hpos.ne'
    have h2 : (mulEquivHaarChar θ : ENNReal) • c.μ.map θ = c.μ :=
      (ENNReal.smul_def _ _).symm.trans (mulEquivHaarChar_smul_map c.μ θ)
    calc c.μ.map θ = ((mulEquivHaarChar θ : ENNReal)⁻¹ * mulEquivHaarChar θ) • c.μ.map θ := by
          rw [ENNReal.inv_mul_cancel hx ENNReal.coe_ne_top, one_smul]
      _ = (mulEquivHaarChar θ : ENNReal)⁻¹ • c.μ := by rw [mul_smul, h2]
      _ = _ := by
          rw [Real.exp_neg, Real.exp_log hxpos, ENNReal.ofReal_inv_of_pos hxpos,
            ENNReal.ofReal_coe_nnreal]
  have h (j : ℕ) : c.μ.map (θ^[j]) =
      ENNReal.ofReal (Real.exp (j * -Real.log (mulEquivHaarChar θ))) • c.μ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', ← Measure.map_map hθ (hθ.iterate j), ih,
        Measure.map_smul _ hθ.aemeasurable, h1, smul_smul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      push_cast
      ring
  exact ⟨_, fun j => by rw [h, Nat.cast_succ]⟩

end Measure

section Convergence

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}
  {σ : HilbertRepresentation.{v, b} P.zeroLeviSubgroup} {ω : Module.Dual ℂ σ.Space}

private theorem one_add_exp_pow_le (y : ℝ) (r : ℕ) :
    (1 + Real.exp (2 * y)) ^ r ≤ 2 ^ r * Real.exp (r * (2 * max y 0)) := by
  have h1 : 1 + Real.exp (2 * y) ≤ 2 * Real.exp (2 * max y 0) := by
    have ha : Real.exp (2 * y) ≤ Real.exp (2 * max y 0) :=
      Real.exp_le_exp.mpr (by linarith [le_max_left y 0])
    have hb : 1 ≤ Real.exp (2 * max y 0) := Real.one_le_exp (by linarith [le_max_right y 0])
    linarith
  calc (1 + Real.exp (2 * y)) ^ r ≤ (2 * Real.exp (2 * max y 0)) ^ r :=
        pow_le_pow_left₀ (by positivity) h1 r
    _ = 2 ^ r * Real.exp (r * (2 * max y 0)) := by rw [mul_pow, Real.exp_nat_mul]

private theorem exponent_le {A r δ B y : ℝ} {j : ℕ} (hr : 0 ≤ r) (hA : 0 ≤ A - 2 * r)
    (hδ : 0 < δ) (hy : δ * ((j : ℝ) + 1) / 2 - B ≤ y) :
    -A * y + r * (2 * max y 0) ≤
      (A - 2 * r) * B + 2 * r * |B| - ((j : ℝ) + 1) * ((A - 2 * r) * δ / 2) := by
  have hpos : 0 ≤ δ * ((j : ℝ) + 1) / 2 := by positivity
  have hAy : (A - 2 * r) * (δ * ((j : ℝ) + 1) / 2 - B) ≤ (A - 2 * r) * y :=
    mul_le_mul_of_nonneg_left hy hA
  rcases le_total y 0 with h | h
  · rw [max_eq_right h]
    have h' : 0 ≤ r * (y + |B|) := mul_nonneg hr (by linarith [le_abs_self B])
    linarith
  · rw [max_eq_left h]
    have h' : 0 ≤ r * |B| := mul_nonneg hr (abs_nonneg B)
    linarith

/-- Absolute convergence of the Jacquet integrand along a translated positive cone, from
the unitarity of the representation and the character, the continuity of the functional
on smooth vectors and the identification of the opposite subgroup of the cell. -/
private theorem exists_integrable_integrand (hopp : c.opp = N̄)
    (hχc : Continuous fun n : U => (χ n : ℂ)) (hχu : ∀ n, ‖(χ n : ℂ)‖ = 1)
    (hσ : σ.IsUnitary) (hω : SmoothWhittaker c χ σ ω) :
    ∃ t : ℝ, ∀ x ∈ P.positiveConeTranslate t, ∀ F : P.normalizedInductionSmooth σ x,
      Integrable (integrand c χ ω F) c.μ := by
  classical
  have : T2Space G := R.t2Space
  have : Measure.IsHaarMeasure c.μ := c.haar
  obtain ⟨W, C₁, r, hC₁, hbound⟩ := P.exists_norm_dual_zeroLeviPart_inv_le hσ hω.continuous
  obtain ⟨a, ha⟩ := exists_map_iterate c hopp
  obtain ⟨K, hK, hmem⟩ := exists_compact_core c hopp
  obtain ⟨δ, hδ, Bsh, hlower⟩ := exists_splitCoord_lower_on_oppositeShell P
  let A' := (|a| + 1) * 2 / δ
  let A := 2 * (r : ℝ) + A'
  have hA' : 0 < A' := by positivity
  have hAeq : A - 2 * (r : ℝ) = A' := by simp only [A]; ring
  have hrate : a < A' * δ / 2 := by
    show a < (|a| + 1) * 2 / δ * δ / 2
    rw [div_mul_cancel₀ _ hδ.ne']
    linarith [le_abs_self a]
  obtain ⟨t, ht⟩ := P.exists_positive_shiftedExponent A
  refine ⟨t, fun x hx F => ?_⟩
  obtain ⟨N, hN, hpos⟩ := ht x hx
  obtain ⟨D, hD⟩ := exists_bound_compact hσ F W c.long
  have hD0 : 0 ≤ D := (Finset.sum_nonneg fun w _ => @norm_nonneg σ.Space _ _).trans (hD 1)
  let K₀ := C₁ * D * 2 ^ r
  have hK₀ : 0 ≤ K₀ := by positivity
  have hpt (z : c.domain) (m : N̄) (hm : (m : G) = c.long⁻¹ * (z : G)⁻¹ * c.long) :
      ‖integrand c χ ω F z‖ ≤ K₀ * Real.exp (-A * P.rho (P.inductionSplitCoord (m : G)) +
        (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0)) := by
    have h₁ := nonneg_height_of_contracted (g := (m : G)) hN (P.tendsto_oppositeSplitConj N hpos m)
    change 0 ≤ (x (P.inductionSplitCoord (m : G))).re -
      (A - 1) * P.rho (P.inductionSplitCoord (m : G)) at h₁
    rw [norm_integrand_eq hχu F z m hm]
    have h₂ := hbound m _ (smooth_eval F (c.long * P.compactPart (m : G)))
    have h₃ := hD (P.compactPart (m : G))
    have h₄ := one_add_exp_pow_le (P.rho (P.inductionSplitCoord (m : G))) r
    have he : Real.exp (-(x (P.inductionSplitCoord (m : G))).re -
        P.rho (P.inductionSplitCoord (m : G))) ≤
        Real.exp (-A * P.rho (P.inductionSplitCoord (m : G))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hω' := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₄ hC₁) h₃
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity))
    calc _ ≤ Real.exp (-A * P.rho (P.inductionSplitCoord (m : G))) *
          (C₁ * (2 ^ r * Real.exp ((r : ℝ) *
            (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0))) * D) :=
          mul_le_mul he hω' (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [Real.exp_add]
          ring
  have hcont := continuous_integrand hσ hω hχc F
  refine (integrable_norm_iff hcont.aestronglyMeasurable).mp ?_
  refine integrable_of_exp_cover hK hcont.norm
    (fun j => (map_continuous (domainConj c hopp)).measurable.iterate (j + 1)) a (A' * δ / 2)
    (K₀ + A' * Bsh + 2 * r * |Bsh|) hrate ha ?_
  intro z
  let m : N̄ := ⟨_, conj_inv_mem c hopp z⟩
  have hex := exists_oppositeRay_mem_logBall P m
  have henter := Nat.find_spec hex
  rcases hj : Nat.find hex with _ | j
  · rw [hj, Nat.cast_zero] at henter
    have he : oppositeRayConj P 0 m = m :=
      Subtype.ext (P.splitFlow_zero P.regularElement (m : G))
    rw [he] at henter
    exact Or.inl (hmem z m rfl henter)
  · rw [hj] at henter
    have hprev := Nat.find_min hex (show j < Nat.find hex by rw [hj]; exact Nat.lt_succ_self _)
    have henter' : oppositeRayConj P ((j : ℝ) + 1) m ∈ oppositeLogBall P := by
      rwa [Nat.cast_succ] at henter
    refine Or.inr ⟨j, hmem _ _ (domainConj_iterate c hopp (j + 1) z m rfl) henter, ?_⟩
    rw [norm_norm]
    refine (hpt z m rfl).trans ?_
    have hexp := exponent_le (A := A) (r := (r : ℝ)) (by positivity) (hAeq ▸ hA'.le) hδ
      (hlower j m henter' hprev)
    rw [hAeq] at hexp
    calc K₀ * Real.exp (-A * P.rho (P.inductionSplitCoord (m : G)) +
          (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0)) ≤
        Real.exp K₀ * Real.exp (-A * P.rho (P.inductionSplitCoord (m : G)) +
          (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K₀]) (Real.exp_pos _).le
      _ = Real.exp (K₀ + (-A * P.rho (P.inductionSplitCoord (m : G)) +
          (r : ℝ) * (2 * max (P.rho (P.inductionSplitCoord (m : G))) 0))) :=
          (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Convergence

/-- **Absolute convergence of Jacquet integrals for discrete series inducing data**
(Wallach 1992, Theorem 15.4.1, convergence part; §15.4.2). -/
theorem cuspidalJacquetConvergence : CuspidalJacquetConvergence.{u, v, b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω hgen _ hσ _ hω
  exact exists_integrable_integrand hgen.opposite hgen.continuous hgen.unitary hσ hω

end Endoscopy.GenericIntertwining.SmoothModel

end Langlands
