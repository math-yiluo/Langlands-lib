import Langlands.Representation.Archimedean.GKCompositionSeries
import Langlands.Representation.Archimedean.RealSmoothComparisonExtension
import Langlands.Representation.Archimedean.StandardQuotientDensity
import Langlands.Representation.Archimedean.StandardQuotientFactorization

/-! # Smooth comparison from irreducible subquotients -/

noncomputable section

open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV uE uF

variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- Smooth comparison is invariant under an algebraic compact and Lie equivalence. -/
theorem realSmoothComparison_of_equiv
    {U : Type uV} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ K U} {ψ : L →ₗ⁅ℂ⁆ Module.End ℂ U}
    (q : V ≃ₗ[ℂ] U) (hK : ∀ k v, q (ρ k v) = σ k (q v))
    (hL : ∀ X v, q (π (1 ⊗ₜ X) v) = ψ (1 ⊗ₜ X) (q v))
    (h : RealSmoothComparison.{uV, uE, uF} ρ π) : RealSmoothComparison.{uV, uE, uF} σ ψ := by
  intro E _ _ _ F _ _ _ R S hR hS e hei her he
  let a := e.comp q.toLinearMap
  have har : a.range = smoothKFinite ℝ n R := by
    change (e.comp q.toLinearMap).range = _
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, her]
  have ha : IsSmoothGKIntertwiner ℝ n R ρ π a := by
    constructor
    · intro k v
      change e (q (ρ k v)) = _
      rw [hK]
      exact he.1 k (q v)
    · intro X v
      change e (q (π (1 ⊗ₜ X) v)) = _
      rw [hL]
      exact he.2 X (q v)
  exact h E F R S hR hS a (hei.comp q.injective) har ha

/-- Compact-finite surjectivity from a realization of the zero module forces a zero target. -/
theorem realSmoothComparison_subsingleton (hV : Subsingleton V) : RealSmoothComparison.{uV, uE, uF} ρ π := by
  intro E _ _ _ F _ _ _ R S _ hS e _ her _ T _ _ hT y
  have hzero (x : DerivativeSmoothVectors (matrixModel ℝ n) R) (hx : x ∈ smoothKFinite ℝ n R) : x = 0 := by
    obtain ⟨v, rfl⟩ : x ∈ e.range := her.symm ▸ hx
    rw [hV.elim v 0, map_zero]
  have hf : (smoothKFinite ℝ n S : Set (DerivativeSmoothVectors (matrixModel ℝ n) S)) ⊆ {0} := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hT z hz
    simp [hzero x hx]
  have hall := closure_minimal hf isClosed_singleton
  rw [(realSmoothCompactFiniteDensity n F S hS).closure_eq] at hall
  exact ⟨0, (map_zero T).trans (Set.mem_singleton_iff.mp (hall (Set.mem_univ y))).symm⟩

private abbrev subCompact (b : GKStableSubspaces ρ π) : Representation ℂ K b.val :=
  (⟨b.val, b.prop.1⟩ : Subrepresentation ρ).toRepresentation

private abbrev subLie (b : GKStableSubspaces ρ π) : L →ₗ⁅ℂ⁆ Module.End ℂ b.val :=
  BGChase.restrictLie π b.val b.prop.2

private theorem stable_comap (c b : GKStableSubspaces ρ π) :
    IsGKSubmodule (subCompact b) (subLie b) (c.val.comap b.val.subtype) :=
  ⟨fun k v hv => c.prop.1 k v.val hv, fun X v hv => c.prop.2 X v.val hv⟩

private theorem irreducible_cover_quotient (c b : GKStableSubspaces ρ π) (hcb : c ⋖ b) :
    let U := c.val.comap b.val.subtype
    let hU := stable_comap c b
    IsIrreducibleGKModule ((subCompact b).quotient U hU.1) (RealLeviDuality.quotLie (subLie b) U hU.2) := by
  intro U hU
  have hn : ¬ b.val ≤ c.val := fun h => hcb.lt.not_ge h
  obtain ⟨x, hxb, hxc⟩ := Set.not_subset.mp hn
  have hnonzero : (Submodule.Quotient.mk (⟨x, hxb⟩ : b.val) : b.val ⧸ U) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    exact hxc h
  refine ⟨⟨⟨_, 0, hnonzero⟩⟩, ?_⟩
  intro W hWK hWL
  let W₀ := W.comap U.mkQ
  have hW₀ : IsGKSubmodule (subCompact b) (subLie b) W₀ :=
    ⟨fun k v hv => hWK k (U.mkQ v) hv, fun X v hv => hWL X (U.mkQ v) hv⟩
  let W' : GKStableSubspaces ρ π := ⟨W₀.map b.val.subtype,
    ⟨fun k v hv => by
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨subCompact b k w, hW₀.1 k w hw, rfl⟩, fun X v hv => by
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨subLie b X w, hW₀.2 X w hw, rfl⟩⟩⟩
  have hcW : c ≤ W' := by
    intro v hv
    let w : b.val := ⟨v, hcb.le hv⟩
    have hw : w ∈ U := hv
    have he : U.mkQ w = 0 := by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨w, show U.mkQ w ∈ W by rw [he]; exact W.zero_mem, rfl⟩
  have hWb : W' ≤ b := by
    rintro v ⟨w, _, rfl⟩
    exact w.property
  rcases eq_or_lt_of_le hcW with he | hlt
  · left
    apply le_antisymm _ bot_le
    intro q hq
    obtain ⟨v, rfl⟩ := U.mkQ_surjective q
    have hv : v.val ∈ W'.val := ⟨v, hq, rfl⟩
    have hu : v ∈ U := by
      change v.val ∈ c.val
      rwa [he]
    rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · right
    have he : W' = b := hWb.eq_of_not_lt (hcb.2 hlt)
    apply le_antisymm le_top
    intro q _
    obtain ⟨v, rfl⟩ := U.mkQ_surjective q
    have hv : v.val ∈ W'.val := he.symm ▸ v.property
    obtain ⟨w, hw, hwv⟩ := hv
    exact Subtype.ext (show w.val = v.val from hwv) ▸ hw

/-- For an admissible real Harish-Chandra module with both chain conditions,
smooth comparison follows from comparison for all its irreducible subquotients. -/
def RealSmoothComparisonFiniteLengthStatement : Prop :=
  IsRealGKModule n ρ π → IsAdmissibleGKModule ρ →
  WellFoundedLT (GKStableSubspaces ρ π) → WellFoundedGT (GKStableSubspaces ρ π) →
  (∀ (U : Type uV) [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ K U) (ψ : L →ₗ⁅ℂ⁆ Module.End ℂ U),
      IsRealGKModule n σ ψ → IsAdmissibleGKModule σ → IsIrreducibleGKModule σ ψ →
      (∃ (W : Submodule ℂ V) (hW : IsGKSubmodule ρ π W) (q : W →ₗ[ℂ] U),
        IsGKSubquotientMap σ ψ hW q) → RealSmoothComparison.{uV, uE, uF} σ ψ) →
  RealSmoothComparison.{uV, uE, uF} ρ π

set_option maxHeartbeats 1800000 in
theorem realSmoothComparisonFiniteLength :
    RealSmoothComparisonFiniteLengthStatement.{uV, uE, uF} (ρ := ρ) (π := π) := by
  classical
  intro hGK hadm hAscending hDescending hSimple
  have hb (b : GKStableSubspaces ρ π) : RealSmoothComparison.{uV, uE, uF} (subCompact b) (subLie b) := by
    induction b using hAscending.induction with
    | ind b ih =>
      rcases eq_or_ne b ⊥ with rfl | hne
      · exact realSmoothComparison_subsingleton (inferInstance : Subsingleton (⊥ : Submodule ℂ V))
      obtain ⟨c, hc, hmax⟩ := hDescending.has_min {c : GKStableSubspaces ρ π | c < b}
        ⟨⊥, bot_lt_iff_ne_bot.mpr hne⟩
      have hcb : c ⋖ b := ⟨hc, fun d hcd hdb => hmax d hdb hcd⟩
      let U := c.val.comap b.val.subtype
      have hU : IsGKSubmodule (subCompact b) (subLie b) U := stable_comap c b
      have hB := realGKSubmodule hGK hadm b.val b.prop
      apply realSmoothComparisonExtension hB.1 hB.2 U hU
      · let q := (Submodule.comapSubtypeEquivOfLe (show c.val ≤ b.val from hcb.le)).symm
        exact realSmoothComparison_of_equiv q (fun _ _ => rfl) (fun _ _ => rfl) (ih c hcb.lt)
      · let p := compactQuotientProjection (subCompact b) U hU.1
        have hqGK := (show IsRealGKModule n (subCompact b) (subLie b) from hB.1).of_surjective
          p U.mkQ_surjective (ψ := RealLeviDuality.quotLie (subLie b) U hU.2) (fun _ _ => rfl)
        have hqAdm := (show IsAdmissibleGKModule (subCompact b) from hB.2).of_surjective
          (show IsRealGKModule n (subCompact b) (subLie b) from hB.1).1 hB.1.2.1 p U.mkQ_surjective
        exact hSimple _ _ _ hqGK hqAdm (irreducible_cover_quotient c b hcb)
          ⟨b.val, b.prop, U.mkQ, U.mkQ_surjective, fun _ _ => rfl, fun _ _ => rfl⟩
  let b : GKStableSubspaces ρ π := ⊤
  exact realSmoothComparison_of_equiv (Submodule.topEquiv : b.val ≃ₗ[ℂ] V)
    (fun _ _ => rfl) (fun _ _ => rfl) (hb b)

/-- An admissible module embedded into a finite-length module has smooth
comparison when all irreducible subquotients in its algebraic image do. -/
theorem realSmoothComparison_of_injective
    {U : Type uV} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ K U} {ψ : L →ₗ⁅ℂ⁆ Module.End ℂ U}
    (hGK : IsRealGKModule n ρ π) (ha : IsAdmissibleGKModule ρ)
    (a : V →ₗ[ℂ] U) (hai : Function.Injective a)
    (hK : ∀ k v, a (ρ k v) = σ k (a v)) (hL : ∀ X v, a (π X v) = ψ X (a v))
    (hlt : WellFoundedLT (GKStableSubspaces σ ψ)) (hgt : WellFoundedGT (GKStableSubspaces σ ψ))
    (h : ∀ (J : Type uV) [AddCommGroup J] [Module ℂ J]
        (η : Representation ℂ K J) (θ : L →ₗ⁅ℂ⁆ Module.End ℂ J),
      IsRealGKModule n η θ → IsAdmissibleGKModule η → IsIrreducibleGKModule η θ →
      (∃ (W : Submodule ℂ U) (hW : IsGKSubmodule σ ψ W) (q : W →ₗ[ℂ] J),
        W ≤ a.range ∧ IsGKSubquotientMap η θ hW q) → RealSmoothComparison.{uV, uE, uF} η θ) :
    RealSmoothComparison.{uV, uE, uF} ρ π := by
  let A (W : GKStableSubspaces ρ π) : GKStableSubspaces σ ψ :=
    ⟨W.val.map a, isGKSubmodule_map_of_intertwine hK hL W.prop⟩
  have hA (W W' : GKStableSubspaces ρ π) (h : W < W') : A W < A W' :=
    (Submodule.map_lt_map_iff_of_injective hai).mpr (show W.val < W'.val from h)
  have hlt' : WellFoundedLT (GKStableSubspaces ρ π) :=
    Subrelation.wf (fun {W W'} h => hA W W' h) (InvImage.wf A hlt)
  have hgt' : WellFoundedGT (GKStableSubspaces ρ π) :=
    Subrelation.wf (fun {W W'} h => hA W' W h) (InvImage.wf A hgt)
  apply realSmoothComparisonFiniteLength.{uV, uE, uF} hGK ha hlt' hgt'
  intro J _ _ η θ hJ haJ hiJ ⟨W, hW, q, hq⟩
  let i := Submodule.equivMapOfInjective a hai W
  let W' := W.map a
  have hW' : IsGKSubmodule σ ψ W' := isGKSubmodule_map_of_intertwine hK hL hW
  let q' := q.comp i.symm.toLinearMap
  have hq' (w : W) : q' (i w) = q w := by
    change q (i.symm (i w)) = q w
    rw [LinearEquiv.symm_apply_apply]
  apply h J η θ hJ haJ hiJ
  refine ⟨W', hW', q', ?_, hq.1.comp i.symm.surjective, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact a.mem_range_self x
  · intro k w
    obtain ⟨v, rfl⟩ := i.surjective w
    have e : (⟨σ k (i v), hW'.1 k _ (i v).property⟩ : W') = i ⟨ρ k v, hW.1 k _ v.property⟩ :=
      Subtype.ext (hK k v).symm
    rw [e, hq', hq', hq.2.1]
  · intro X w
    obtain ⟨v, rfl⟩ := i.surjective w
    have e : (⟨ψ X (i v), hW'.2 X _ (i v).property⟩ : W') = i ⟨π X v, hW.2 X _ v.property⟩ :=
      Subtype.ext (hL X v).symm
    rw [e, hq', hq', hq.2.2]

end Langlands.Archimedean
