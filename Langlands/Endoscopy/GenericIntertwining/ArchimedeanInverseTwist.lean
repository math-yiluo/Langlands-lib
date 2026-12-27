import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRaySum

/-! # Split coordinates and restricted roots under an inverse involution -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Shimura Langlands.LinearLieGroup Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R}

/-- A twist given on the ambient units by the inverse of a real algebra involution,
carrying the chosen split space into the target split space with the indicated chamber. -/
structure InverseTwist (τ : G ≃* G) (s : AlgebraInvolution ℝ 𝔸)
    (θ : S.splitPart ≃ₗ[ℝ] T.splitPart) : Prop where
  units : ∀ g, R.toUnits (τ g) = (s.units (R.toUnits g))⁻¹
  split : ∀ X, (θ X : 𝔸) = -s (X : 𝔸)
  positive : ∀ β ∈ S.positiveRoots, 0 < β (θ.symm T.regularElement)

namespace InverseTwist

variable {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸} {θ : S.splitPart ≃ₗ[ℝ] T.splitPart}
  (h : InverseTwist τ s θ)

private def linear (s : AlgebraInvolution ℝ 𝔸) : 𝔸 ≃ₗ[ℝ] 𝔸 where
  toLinearMap := s.linear
  invFun := s
  left_inv := s.involutive
  right_inv := s.involutive

include h

theorem lie {X : 𝔸} (hX : X ∈ R.lieAlgebra) : s X ∈ R.lieAlgebra := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  rw [R.mem_lieAlgebra] at hX ⊢
  intro t
  obtain ⟨g,hg⟩ := hX t
  refine ⟨(τ g)⁻¹, ?_⟩
  rw [map_inv, h.units, inv_inv, AlgebraInvolution.units_val, hg, involution_apply_exp,
    AlgebraInvolution.apply_smul]

theorem trace (X Y : S.splitPart) :
    traceForm (θ X : 𝔸) (θ Y : 𝔸) = traceForm (X : 𝔸) (Y : 𝔸) := by
  let e := (linear R.dagger).trans (linear s)
  have hm (x y : 𝔸) : e (x * y) = e x * e y := by
    change s (R.dagger (x * y)) = s (R.dagger x) * s (R.dagger y)
    rw [R.dagger.apply_mul, s.apply_mul]
  have he : e.conj (LinearMap.mulLeft ℝ ((X : 𝔸) * Y)) =
      LinearMap.mulLeft ℝ ((θ X : 𝔸) * θ Y) := by
    ext Z
    change e ((X : 𝔸) * Y * e.symm Z) = (θ X : 𝔸) * θ Y * Z
    rw [hm, hm, e.apply_symm_apply, h.split, h.split, neg_mul_neg]
    change s (R.dagger (X : 𝔸)) * s (R.dagger (Y : 𝔸)) * Z = _
    rw [S.dagger_eq _ X.2, S.dagger_eq _ Y.2]
  rw [traceForm, ← he, LinearMap.trace_conj', traceForm]

theorem traceDual {β : Dual ℝ S.splitPart} {H : S.splitPart} (hh : S.IsTraceDual β H) :
    T.IsTraceDual (θ.symm.dualMap β) (θ H) := by
  intro Z
  obtain ⟨X,rfl⟩ := θ.surjective Z
  rw [h.trace, hh, LinearEquiv.dualMap_apply, θ.symm_apply_apply]

theorem mem_rootSpace (β : Dual ℝ S.splitPart) (X : 𝔸) :
    s X ∈ T.rootSpace (θ.symm.dualMap β) ↔ X ∈ S.rootSpace β := by
  rw [T.mem_rootSpace, S.mem_rootSpace]
  have he (H : S.splitPart) :
      (θ H : 𝔸) * s X - s X * θ H = (θ.symm.dualMap β) (θ H) • s X ↔
        (H : 𝔸) * X - X * H = β H • X := by
    have ei : s ((H : 𝔸) * X - X * H) = s (β H • X) ↔ (H : 𝔸) * X - X * H = β H • X :=
      s.involutive.injective.eq_iff
    rw [← ei, map_sub,
      s.apply_mul, s.apply_mul, s.apply_smul, LinearEquiv.dualMap_apply, θ.symm_apply_apply,
      h.split, neg_mul, mul_neg, neg_sub_neg]
  constructor
  · rintro ⟨hx,hb⟩
    exact ⟨by simpa only [s.apply_apply] using h.lie hx, fun H => (he H).mp (hb _)⟩
  · rintro ⟨hx,hb⟩
    exact ⟨h.lie hx, θ.surjective.forall.mpr fun H => (he H).mpr (hb _)⟩

theorem rootSpace_map (β : Dual ℝ S.splitPart) :
    (S.rootSpace β).map s.linear = T.rootSpace (θ.symm.dualMap β) := by
  ext Y
  obtain ⟨X, rfl⟩ := s.involutive.surjective Y
  rw [h.mem_rootSpace]
  constructor
  · rintro ⟨Z,hZ,he⟩
    exact s.involutive.injective he ▸ hZ
  · exact fun hx => ⟨X,hx,rfl⟩

theorem root_iff (β : Dual ℝ S.splitPart) :
    T.IsRoot (θ.symm.dualMap β) ↔ S.IsRoot β := by
  rw [IsRoot, IsRoot, ← h.rootSpace_map, map_ne_zero_iff _ θ.symm.dualMap.injective]
  change (_ ∧ (S.rootSpace β).map (linear s).toLinearMap ≠ ⊥) ↔ _
  simp only [ne_eq, Submodule.map_eq_bot_iff]

theorem positive_iff (β : Dual ℝ S.splitPart) : (S.IsRoot β ∧ 0 < β S.regularElement) ↔
    T.IsRoot (θ.symm.dualMap β) ∧ 0 < θ.symm.dualMap β T.regularElement := by
  rw [h.root_iff, LinearEquiv.dualMap_apply]
  constructor
  · exact fun hb => ⟨hb.1,h.positive _ hb⟩
  · rintro ⟨hr,hb⟩
    refine ⟨hr, ?_⟩
    rcases lt_or_gt_of_ne (S.isRoot_apply_regularElement_ne_zero hr) with ht | ht
    · have hn := h.positive (-β) ⟨S.isRoot_neg hr, neg_pos.mpr ht⟩
      exact (hb.not_gt (neg_pos.mp hn)).elim
    · exact ht

theorem multiplicity (β : Dual ℝ S.splitPart) :
    finrank ℝ (S.rootSpace β) = finrank ℝ (T.rootSpace (θ.symm.dualMap β)) :=
  ((linear s).ofSubmodules _ _ (h.rootSpace_map β)).finrank_eq

theorem raySum {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) (X : S.splitPart) :
    S.raySum α X = T.raySum (S.mapDirection T θ α) (θ X) := by
  rw [S.raySum_apply, T.raySum_apply]
  apply Finset.sum_bij (fun β _ => θ.symm.dualMap β)
  · intro β hβ
    obtain ⟨hr,rfl⟩ := S.mem_rayRoots.mp hβ
    exact T.mem_rayRoots.mpr ⟨(h.root_iff β).mpr hr, (mapDirection_rootRay θ hr).symm⟩
  · exact fun _ _ _ _ e => θ.symm.dualMap.injective e
  · intro γ hγ
    obtain ⟨hr,he⟩ := T.mem_rayRoots.mp hγ
    have hid : θ.symm.dualMap (θ.dualMap γ) = γ := by
      ext Y
      rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply, θ.apply_symm_apply]
    have hp : S.IsRoot (θ.dualMap γ) := (h.root_iff _).mp (hid.symm ▸ hr)
    refine ⟨θ.dualMap γ, S.mem_rayRoots.mpr ⟨hp,?_⟩, hid⟩
    obtain ⟨β,hβ,rfl⟩ := ha
    have hx := congrArg (T.mapDirection S θ.symm) he
    rw [mapDirection_rootRay _ hr, mapDirection_inverse _ hβ ((h.root_iff β).mpr hβ)] at hx
    exact hx
  · intro β _
    rw [h.multiplicity, LinearEquiv.dualMap_apply, θ.symm_apply_apply]

end InverseTwist
end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum

open Langlands.RealReductive Langlands.Shimura WeylLift WeylLift.CompactLabel Module

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {D : RootSpectrum S} {j : CompactLabel S}
  {τ : G ≃* G} {s : AlgebraInvolution ℝ 𝔸} {θ : S.splitPart ≃ₗ[ℝ] j.pair.splitPart}

/-- Transport first by the inverse involution and then by the Weyl representative. -/
theorem NormalizedAxes.twist (h : D.NormalizedAxes) (hd : D.TraceAxes)
    (ht : ParabolicPair.InverseTwist τ s θ) {α : Dual ℝ S.splitPart}
    (ha : α ∈ S.rootDirections.roots) :
    D.axisAt j (j.pair.mapDirection S j.lift.split (S.mapDirection j.pair θ α)) = θ (D.axis α) := by
  obtain ⟨β,hβ,rfl⟩ := ha
  have hu := (ht.root_iff β).mpr hβ
  have hv := j.lift.isRoot_split hu
  let δ := j.lift.split.symm.dualMap (θ.symm.dualMap β)
  have hs : S.rootRay β ∈ S.rootDirections.roots := ⟨_,hβ,rfl⟩
  have hm : j.pair.rootRay (θ.symm.dualMap β) ∈ j.pair.rootDirections.roots := ⟨_,hu,rfl⟩
  have he : S.rootRay δ ∈ S.rootDirections.roots := ⟨_,hv,rfl⟩
  rw [ParabolicPair.mapDirection_rootRay _ hβ, ParabolicPair.mapDirection_rootRay _ hu,
    axisAt, LinearEquiv.symm_apply_eq]
  obtain ⟨c,hc,hc'⟩ := hd _ he
  obtain ⟨d,_,hd'⟩ := hd _ hs
  have hx := j.lift.traceDual_split (ht.traceDual hd')
  have eq : j.lift.split.symm.dualMap (θ.symm.dualMap (d • S.rootRay β)) =
      (d * |β S.regularElement|⁻¹ * |δ S.regularElement|) • S.rootRay δ := by
    simp only [ParabolicPair.rootRay, map_smul, smul_smul, mul_assoc]
    rw [mul_inv_cancel₀ (abs_ne_zero.mpr (S.isRoot_apply_regularElement_ne_zero hv)), mul_one]
  rw [eq] at hx
  apply ParabolicPair.raySum_unique hc' hx hc (h _ he)
  have hy := ht.raySum hs (D.axis (S.rootRay β))
  rw [ParabolicPair.mapDirection_rootRay _ hβ, j.lift.raySum_split hm,
    ParabolicPair.mapDirection_rootRay _ hu, h _ hs] at hy
  exact hy.symm

theorem stable_of_inverseTwist (h : D.NormalizedAxes) (hd : D.TraceAxes)
    (ht : ParabolicPair.InverseTwist τ s θ) {t : S.ComplexDual}
    (he : ∀ X, j.lift.parameter t (θ X) = t X)
    (hg : D.GradedTransport (j.pair.mapDirection S j.lift.split ∘ S.mapDirection j.pair θ)) :
    D.StableAt (baseLabel S) j t :=
  D.stable_of_twist j t θ ht.positive_iff he hg fun _ ha =>
    h.twist hd ht (((labeling S).chamber _).subset ha)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum
