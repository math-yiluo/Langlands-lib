import Langlands.Covering.KazhdanPatterson.KPIntegralIwasawa

/-!
# The spherical line of a genuine unramified principal series

Kazhdan–Patterson, §I.1 and Lemma I.1.3. Let `J` be the intersection of the lifted integral
subgroup `K*` with the covered torus. This module proves:

* the torus representations of two inducing data with the same central character are
  isomorphic (Stone–von Neumann), so their `J`-fixed vectors have the same dimension;
* for the canonical tame inducing datum, evaluation at the identity is a linear isomorphism
  from the `J`-fixed vectors of the torus representation onto `ℂ`;
* consequently the `K*`-fixed vectors of every genuine principal series with the central
  character of a canonical datum form a line, and for a canonical datum exactly one of them has
  scalar value `1` at the identity.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section Transfer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Kazhdan–Patterson §I.1, with the Stone–von Neumann theorem: the genuine torus representations
of two inducing data with the same central character are isomorphic. -/
theorem KPPrincipalSeriesCharacter.nonempty_torusRepresentation_equiv (hn : (n : F) ≠ 0)
    (P P' : KPPrincipalSeriesCharacter σ D ε) (h : P.centralCharacter = P'.centralCharacter) :
    letI := D.topology
    Nonempty ((P.torusRepresentation).obj.representation.Equiv
      (P'.torusRepresentation).obj.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (singletons r) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag := isLagrangian_of_isMaximalCommutative σ P.maximal
  have hLag' := isLagrangian_of_isMaximalCommutative σ P'.maximal
  have hθ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
    P.character P.coefficient (hN.le_of_isLagrangian hLag)
  have hθ' := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => P'.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
    P'.character P'.coefficient (hN.le_of_isLagrangian hLag')
  obtain ⟨f⟩ := nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian hN hLag'
    P'.character hθ' hLag P.character (fun z hz => DFunLike.congr_fun h ⟨z, hz⟩)
  exact ⟨(smoothInducedLagrangianEquiv hN hLag P.character hθ P.continuous_character).trans
    (f.trans (smoothInducedLagrangianEquiv hN hLag' P'.character hθ'
      P'.continuous_character).symm)⟩

/-- The fixed vectors of the torus representations of two inducing data with the same central
character have the same dimension. -/
theorem KPPrincipalSeriesCharacter.rank_fixedVectors_torusRepresentation_eq (hn : (n : F) ≠ 0)
    (P P' : KPPrincipalSeriesCharacter σ D ε) (h : P.centralCharacter = P'.centralCharacter)
    (J : Subgroup (leviPreimage (singletons r) σ)) :
    letI := D.topology
    Module.rank ℂ (fixedVectors (P.torusRepresentation).obj.representation J) =
      Module.rank ℂ (fixedVectors (P'.torusRepresentation).obj.representation J) := by
  let : TopologicalSpace σ.Extension := D.topology
  obtain ⟨e⟩ := P.nonempty_torusRepresentation_equiv hn P' h
  exact (fixedVectorsEquiv e J).rank_eq

end Transfer

section Canonical

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hskew : ∀ a b, H b a = (H a b)⁻¹)

/-- An element of the covered torus lying in the lifted integral subgroup lies in the tame
inducing subgroup. -/
theorem mem_kpTameInducingSubgroup_of_mem_range (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {x : leviPreimage (singletons r) σ} (hx : (x : σ.Extension) ∈ D.lift.range) :
    x ∈ kpTameInducingSubgroup σ c := by
  change torusUnits σ x ∈ kpTameDiagonalSubgroup n r c
  exact ⟨1, Subgroup.one_mem _, fun j => by
    rw [div_one]
    exact Subgroup.mem_sup_left (torusUnits_mem_unitGroup_of_mem_range σ D hn hD hx j)⟩

variable {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Evaluation at the identity on the vectors of the torus representation fixed by the
intersection of the lifted integral subgroup with the covered torus. -/
def KPPrincipalSeriesCharacter.torusFixedEval (P : KPPrincipalSeriesCharacter σ D ε) :
    letI := D.topology
    fixedVectors (P.torusRepresentation).obj.representation (kpTorusIntegralSubgroup σ D) →ₗ[ℂ]
      ℂ :=
  letI := D.topology
  { toFun := fun w => w.val.val.val 1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem KPPrincipalSeriesCharacter.torusFixedEval_apply (P : KPPrincipalSeriesCharacter σ D ε)
    (w : letI := D.topology
      fixedVectors (P.torusRepresentation).obj.representation (kpTorusIntegralSubgroup σ D)) :
    P.torusFixedEval σ D w = w.val.val.val 1 :=
  rfl

/-- A vector of the torus representation fixed by the integral part of the covered torus is a
function invariant under right translation by that part. -/
theorem KPPrincipalSeriesCharacter.torusFixed_apply_mul_of_mem
    (P : KPPrincipalSeriesCharacter σ D ε)
    (w : letI := D.topology
      fixedVectors (P.torusRepresentation).obj.representation (kpTorusIntegralSubgroup σ D))
    (k : leviPreimage (singletons r) σ) (hk : (k : σ.Extension) ∈ D.lift.range)
    (x : leviPreimage (singletons r) σ) : w.val.val.val (x * k) = w.val.val.val x :=
  letI := D.topology
  congrArg (fun F : (P.torusRepresentation).obj => F.val.val x) (w.property ⟨k, hk⟩)

/-- A vector of the torus representation transforms on the left under the inducing subgroup by the
inducing character. -/
theorem KPPrincipalSeriesCharacter.torusFixed_mul_apply
    (P : KPPrincipalSeriesCharacter σ D ε)
    (w : letI := D.topology
      fixedVectors (P.torusRepresentation).obj.representation (kpTorusIntegralSubgroup σ D))
    (y : P.subgroup) (x : leviPreimage (singletons r) σ) :
    w.val.val.val ((y : leviPreimage (singletons r) σ) * x) =
      (P.character y : ℂ) * w.val.val.val x :=
  w.val.val.property y x

include hA hσ hskew in
/-- Kazhdan–Patterson §I.1: for a canonical tame inducing datum, a function on the covered torus
that transforms on the left by the inducing character and is invariant on the right under the
integral part of the torus vanishes as soon as it vanishes at the identity. Off the tame inducing
subgroup it vanishes because some integral element of that subgroup fails to commute with the
argument, and therefore acts there through a nontrivial coefficient. -/
theorem KPPrincipalSeriesCharacter.eq_zero_of_isCanonicalTame
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : P.IsCanonicalTame σ D c) (φ : leviPreimage (singletons r) σ → ℂ)
    (hfix : ∀ k : leviPreimage (singletons r) σ, (k : σ.Extension) ∈ D.lift.range →
      ∀ x, φ (x * k) = φ x)
    (hcov : ∀ (y : P.subgroup) (x : leviPreimage (singletons r) σ),
      φ ((y : leviPreimage (singletons r) σ) * x) = (P.character y : ℂ) * φ x)
    (h1 : φ 1 = 0) (x : leviPreimage (singletons r) σ) : φ x = 0 := by
  by_cases hx : x ∈ P.subgroup
  · have h := hcov ⟨x, hx⟩ 1
    rw [mul_one, h1, mul_zero] at h
    exact h
  · have hxc : x ∉ Subgroup.centralizer (P.subgroup : Set (leviPreimage (singletons r) σ)) := by
      rwa [(isMaximalCommutative_iff_centralizer_eq _).mp P.maximal]
    rw [Subgroup.mem_centralizer_iff] at hxc
    push Not at hxc
    obtain ⟨y, hy, hyx⟩ := hxc
    have hy' : y ∈ kpTameInducingSubgroup σ c := hP.1 ▸ hy
    obtain ⟨z, hz, u, hu, rfl⟩ := exists_mem_center_mul_torusSection σ H c hA hσ hskew hy'
    set j := torusSection σ u with hj_def
    have hjx : j * x ≠ x * j := by
      intro h
      apply hyx
      rw [mul_assoc, h, ← mul_assoc, ← Subgroup.mem_center_iff.mp hz x, mul_assoc]
    have hjJ : (j : σ.Extension) ∈ D.lift.range :=
      sectionMap_diagonalUnits_mem_range σ D hn hD hu
    have hjΩ : j ∈ P.subgroup := hP.1 ▸ torusSection_mem_kpTameInducingSubgroup σ c hu
    have hθj : P.character ⟨j, hjΩ⟩ = 1 := hP.2 ⟨j, hjΩ⟩ hjJ
    obtain ⟨a, ha⟩ := commutatorElement_mem_range_leviCoefficientInclusion σ x j
    have haΩ : leviCoefficientInclusion σ (singletons r) a ∈ P.subgroup :=
      P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a)
    have hεa : ((ε.val a : ℂˣ) : ℂ) ≠ 1 := by
      intro h1
      have ha1 : a = 1 := ε.property ((Units.ext h1).trans (map_one ε.val).symm)
      apply hjx
      rw [ha1, map_one] at ha
      exact (commutatorElement_eq_one_iff_mul_comm.mp ha.symm).symm
    have hprod : leviCoefficientInclusion σ (singletons r) a * j ∈ P.subgroup :=
      mul_mem haΩ hjΩ
    have key : φ x = ((ε.val a : ℂˣ) : ℂ) * φ x := by
      calc φ x = φ (x * j) := (hfix j hjJ x).symm
        _ = φ ((leviCoefficientInclusion σ (singletons r) a * j) * x) := by
          congr 1
          rw [ha, commutatorElement_def]
          group
        _ = (P.character ⟨_, hprod⟩ : ℂ) * φ x := hcov ⟨_, hprod⟩ x
        _ = ((ε.val a : ℂˣ) : ℂ) * φ x := by
          have hca : P.character ⟨_, haΩ⟩ = ε.val a := P.coefficient a
          rw [show (⟨_, hprod⟩ : P.subgroup) = ⟨_, haΩ⟩ * ⟨j, hjΩ⟩ from rfl, map_mul, hθj,
            mul_one, hca]
    have h2 : (((ε.val a : ℂˣ) : ℂ) - 1) * φ x = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hεa)

include hA hσ hskew in
/-- Kazhdan–Patterson §I.1: for a canonical tame inducing datum, a vector of the torus
representation fixed by the integral part of the covered torus is determined by its value at
the identity. -/
theorem KPPrincipalSeriesCharacter.torusFixedEval_injective
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : P.IsCanonicalTame σ D c) : Function.Injective (P.torusFixedEval σ D) := by
  intro w₁ w₂ h
  have h₁ : w₁.val.val.val 1 = w₂.val.val.val 1 := h
  have heq (x : leviPreimage (singletons r) σ) : w₁.val.val.val x = w₂.val.val.val x := by
    have h0 := P.eq_zero_of_isCanonicalTame σ D hn H c hA hσ hskew hD hP
      (fun x => w₁.val.val.val x - w₂.val.val.val x)
      (fun k hk x => by
        simp only [P.torusFixed_apply_mul_of_mem σ D w₁ k hk x,
          P.torusFixed_apply_mul_of_mem σ D w₂ k hk x])
      (fun y x => by
        simp only [P.torusFixed_mul_apply σ D w₁ y x, P.torusFixed_mul_apply σ D w₂ y x]
        ring)
      (sub_eq_zero.mpr h₁) x
    exact sub_eq_zero.mp h0
  exact Subtype.ext (Subtype.ext (Subtype.ext (funext heq)))

/-- Kazhdan–Patterson §I.1: for a canonical tame inducing datum, the function supported on the
tame inducing subgroup and equal to the inducing character there is a vector of the torus
representation fixed by the integral part of the covered torus, with value `1` at the identity. -/
theorem KPPrincipalSeriesCharacter.exists_torusFixedEval_eq_one
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : P.IsCanonicalTame σ D c) : ∃ w, P.torusFixedEval σ D w = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let M := leviPreimage (singletons r) σ
  let θ := P.character
  have hJΩ (k : M) (hk : (k : σ.Extension) ∈ D.lift.range) : k ∈ P.subgroup :=
    hP.1 ▸ mem_kpTameInducingSubgroup_of_mem_range σ D hn c hD hk
  have hδ (k : M) (hk : (k : σ.Extension) ∈ D.lift.range) (y : M) :
      (lagrangianDelta θ).1 (y * k) = (lagrangianDelta θ).1 y := by
    have hkΩ := hJΩ k hk
    have hθk : θ ⟨k, hkΩ⟩ = 1 := hP.2 ⟨k, hkΩ⟩ hk
    by_cases hy : y ∈ P.subgroup
    · have hyk : y * k ∈ P.subgroup := mul_mem hy hkΩ
      rw [lagrangianDelta_apply_of_mem θ hyk, lagrangianDelta_apply_of_mem θ hy,
        show (⟨y * k, hyk⟩ : P.subgroup) = ⟨y, hy⟩ * ⟨k, hkΩ⟩ from rfl, map_mul, hθk, mul_one]
    · have hyk : y * k ∉ P.subgroup := fun h => hy (by simpa using mul_mem h (inv_mem hkΩ))
      rw [lagrangianDelta_apply_of_not_mem θ hyk, lagrangianDelta_apply_of_not_mem θ hy]
  let JO : OpenSubgroup M :=
    { toSubgroup := kpTorusIntegralSubgroup σ D
      isOpen' := D.isOpenEmbedding_lift.isOpen_range.preimage continuous_subtype_val }
  let f : Induction.SmoothFunctions P.subgroup (characterRepresentation θ) :=
    Induction.smoothFunctionOf P.subgroup (characterRepresentation θ) (lagrangianDelta θ).1
      (lagrangianDelta θ).2 JO (fun k x => hδ k k.property x)
  let w : fixedVectors (P.torusRepresentation).obj.representation (kpTorusIntegralSubgroup σ D) :=
    ⟨f, fun k => Subtype.ext (Subtype.ext (funext fun x => hδ k k.property x))⟩
  refine ⟨w, ?_⟩
  change (lagrangianDelta θ).1 1 = 1
  rw [lagrangianDelta_apply_of_mem θ (Subgroup.one_mem _)]
  change ((θ 1 : ℂˣ) : ℂ) = 1
  rw [map_one, Units.val_one]

include hA hσ hskew in
/-- Kazhdan–Patterson §I.1: for a canonical tame inducing datum, evaluation at the identity is a
linear isomorphism from the vectors of the torus representation fixed by the integral part of the
covered torus onto `ℂ`. -/
theorem KPPrincipalSeriesCharacter.torusFixedEval_bijective
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : P.IsCanonicalTame σ D c) : Function.Bijective (P.torusFixedEval σ D) := by
  refine ⟨P.torusFixedEval_injective σ D hn H c hA hσ hskew hD hP, fun t => ?_⟩
  obtain ⟨w, hw⟩ := P.exists_torusFixedEval_eq_one σ D hn c hD hP
  exact ⟨t • w, by rw [map_smul, hw, smul_eq_mul, mul_one]⟩

variable (hr : 0 < r)

include hA hσ hskew hr in
/-- Kazhdan–Patterson, Lemma I.1.3: the vectors fixed by the lifted integral subgroup in a
genuine principal series whose central character is that of a canonical tame inducing datum form
a line. -/
theorem KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P₀ P : KPPrincipalSeriesCharacter σ D ε)
    (hP₀ : P₀.IsCanonicalTame σ D c) (h : P.centralCharacter = P₀.centralCharacter) :
    letI := D.topology
    Module.rank ℂ (fixedVectors (P.principalSeries hn).obj.representation D.lift.range) = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  have h₀ := (LinearEquiv.ofBijective _
    (P₀.torusFixedEval_bijective σ D hn H c hA hσ hskew hD hP₀)).lift_rank_eq
  rw [Module.rank_self, Cardinal.lift_one, Cardinal.lift_eq_one] at h₀
  rw [(kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD hr P).rank_eq,
    P.rank_fixedVectors_torusRepresentation_eq hn P₀ h, h₀]

include hA hσ hskew hr in
/-- Kazhdan–Patterson, Lemma I.1.3: for a canonical tame inducing datum, exactly one vector fixed
by the lifted integral subgroup has scalar value `1` at the identity. -/
theorem KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : P.IsCanonicalTame σ D c) :
    letI := D.topology
    ∃! v : fixedVectors (P.principalSeries hn).obj.representation D.lift.range,
      P.scalarValue hn v.val 1 = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let e := kpPrincipalSeriesFixedVectorsEquiv σ D hn ε hD hr P
  have hb := P.torusFixedEval_bijective σ D hn H c hA hσ hskew hD hP
  have hval (v : fixedVectors (P.principalSeries hn).obj.representation D.lift.range) :
      P.scalarValue hn v.val 1 = P.torusFixedEval σ D (e v) :=
    rfl
  obtain ⟨w, hw⟩ := hb.2 1
  refine ⟨e.symm w, ?_, fun v hv => ?_⟩
  · change P.scalarValue hn (e.symm w).val 1 = 1
    rw [hval, e.apply_symm_apply, hw]
  · apply e.injective
    apply hb.1
    exact ((hval v).symm.trans hv).trans
      (hw.symm.trans (congrArg (P.torusFixedEval σ D) (e.apply_symm_apply w).symm))

end Canonical

end Langlands.KazhdanPatterson
