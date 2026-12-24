import Langlands.Endoscopy.Weighted.CoverJordan
import Langlands.Endoscopy.Weighted.AuxiliarySupport
import Langlands.Endoscopy.Weighted.HyperspecialClassSupport
import Langlands.Endoscopy.Weighted.PinnedLogarithmProof
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawaUnramified

/-! # The unit position and logarithm in a finite pinned chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField FixedLeviCentralizerProof Langlands.Endoscopy.Weighted.Unramified

universe u v a b d e l

attribute [local instance] twistedLeviTopology
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} (T : TwistedLeviModel B U m)

include T in
/-- A stable radical with the compact factor on the left and integral
projection to the Levi. -/
theorem TwistedLeviModel.unit_radical :
    ∃ N : Subgroup (rationalPoints G),
      (∀ u ∈ N, B.ad U.origin u ∈ N) ∧
      (∀ x u, u ∈ N → rationalPoints.map m x * u * (rationalPoints.map m x)⁻¹ ∈ N) ∧
      (∀ g, ∃ k ∈ U.K, ∃ u ∈ N, ∃ x, g = k * u * rationalPoints.map m x) ∧
      ∀ u ∈ N, ∀ x, u * rationalPoints.map m x ∈ U.K → rationalPoints.map m x ∈ U.K := by
  obtain ⟨χ, hδ, hχ⟩ := T.exists_fixed_cocharacter
  have hr : (Dynamic.centralizer χ).IsRepresentedBy m := ⟨T.mono_hom, hχ.symm⟩
  let ν := hr.liftOfLE χ (range_le_centralizer χ)
  have hν : ν ≫ m = χ := hr.liftOfLE_comp χ _
  have hI := leviCocharacterIwasawa T.ambient T.levi m T.redG T.redM ⟨T.inclusion⟩
    (by rw [← T.level, T.levelM]) ν (by rw [hν]; exact hr)
  rw [hν, ← T.level, ← T.levelM] at hI
  let N := (Dynamic.unipotent χ).rationalPoints
  have hn (x : rationalPoints M) (u : rationalPoints G) (hu : u ∈ N) :
      rationalPoints.map m x * u * (rationalPoints.map m x)⁻¹ ∈ N := by
    apply Dynamic.conj_mem_unipotent χ _ hu
    apply Dynamic.centralizer_le_parabolic χ
    rw [hχ]
    exact SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
  refine ⟨N, ?_, hn, ?_, hI.2⟩
  · intro u hu
    rw [← T.origin]
    have h := Dynamic.unipotent_le_comap χ T.δ.hom _ hu
    rw [hδ] at h
    exact h
  · intro g
    obtain ⟨x, u, hu, k, hk, he⟩ := hI.1 g⁻¹
    refine ⟨k⁻¹, U.K.inv_mem hk, _, hn x⁻¹ _ (N.inv_mem hu), x⁻¹, ?_⟩
    rw [inv_eq_iff_eq_inv.mp he, map_inv]
    group

namespace CentralizerArrangement.CoverCells.Heights.Measures.TwistChart

variable {Q : InducedRegular.{a,b,d,u,e,l} F}
  {V : TwistedUnit Q.R.space} (E : TwistChart U V)
  (h₀ : E.space U.origin = Q.R.point)
  (hK : V.K = Q.R.measure.K)
  (hM : Q.M = (E.ambient.toMonoidHom.comp (rationalPoints.map m)).range)
  (n : ℕ) (hb : ChartOrderBound T n) (L : PinnedField T)

attribute [local instance] PinnedField.topology

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem unit_test : U.test B U.origin ≠ 0 := by
  classical
  have h : U.origin ∈ (fun g => B.left g U.origin) '' (U.K : Set (rationalPoints G)) :=
    ⟨1, U.K.one_mem, B.one_left _⟩
  rw [TwistedUnit.test, Set.indicator_of_mem h]
  exact one_ne_zero

include h₀ hb in
/-- Transport the finite pinned chart over the ambient isomorphism. -/
def pinnedOrigin : CompactOrigin Q.R L.Overgroup where
  i := L.incl.comp E.ambient.symm.toMonoidHom
  x := L.chart ∘ E.space.symm
  compatible := by
    have h := (pinnedDecomposition T n hb L).realization
    refine ⟨h.embedding.comp E.ambient.symm.toHomeomorph.isClosedEmbedding, ?_, ?_⟩
    · intro g ξ
      obtain ⟨x, rfl⟩ := E.ambient.surjective g
      obtain ⟨y, rfl⟩ := E.space.surjective ξ
      change L.chart (E.space.symm _) = L.incl (E.ambient.symm _) * L.chart (E.space.symm _)
      rw [← E.left, E.space.symm_apply_apply, E.space.symm_apply_apply,
        E.ambient.symm_apply_apply, h.left]
    · intro ξ g
      obtain ⟨x, rfl⟩ := E.ambient.surjective g
      obtain ⟨y, rfl⟩ := E.space.surjective ξ
      change L.chart (E.space.symm _) = L.chart (E.space.symm _) * L.incl (E.ambient.symm _)
      rw [← E.right, E.space.symm_apply_apply, E.space.symm_apply_apply,
        E.ambient.symm_apply_apply, h.right]
  compact := by
    rw [Function.comp_apply, ← h₀, E.space.symm_apply_apply]
    exact ((pinnedDecomposition T n hb L).unit _ unit_test).1

include hK hM in
/-- The power condition comes from the torsion part of the unit origin.
The Levi and radical restrictions come from the same integral model. -/
theorem pinned_position :
    let R := E.pinnedOrigin T h₀ n hb L
    Nonempty (AmbientUnitPosition Q R.i R.x) ∧
      HasExponentialDecomposition T (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space) := by
  let R := E.pinnedOrigin T h₀ n hb L
  have hi : R.i.comp E.ambient.toMonoidHom = L.incl := by
    apply MonoidHom.ext
    intro x
    change L.incl (E.ambient.symm (E.ambient x)) = L.incl x
    rw [E.ambient.symm_apply_apply]
  have hj : R.x ∘ E.space = L.chart := by
    funext y
    exact congrArg L.chart (E.space.symm_apply_apply y)
  refine ⟨?_, by rw [hi, hj]; exact pinnedLogarithm T n hb L⟩
  have hk (x : rationalPoints G) : E.ambient x ∈ Q.R.measure.K ↔ x ∈ U.K := by
    rw [← hK, E.mem]
  obtain ⟨N, hs, hn, hf, hp⟩ := T.unit_radical
  let W := N.map E.ambient.toMonoidHom
  refine ⟨R.compatible, ?_, W, ?_, ?_, ?_, ?_, ?_⟩
  · have h := pinnedDecomposition T n hb L
    obtain ⟨hc, hu⟩ := h.unit _ unit_test
    obtain ⟨ξ, g, hξ⟩ := h.exists_factors _ hc
    obtain ⟨r, hr, hr', he⟩ := hξ.finite
    refine ⟨E.space ξ, ?_, r, hr, hr', ?_⟩
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ U.K, B.left x U.origin = ξ := by
        classical
        simpa [TwistedUnit.test, Set.indicator] using (hu ξ g hξ).2
      exact ⟨E.ambient x, (hk x).mpr hx, by
        change Q.R.space.left _ _ = _
        rw [E.left, h₀]⟩
    · change (R.x ∘ E.space) ξ ^ r ∈ _
      rw [hj, he]
      exact Subgroup.one_mem _
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨E.ambient (B.ad U.origin u), ⟨_, hs u hu, rfl⟩, ?_⟩
    change Q.R.space.left _ _ = Q.R.space.right _ (E.ambient u)
    rw [← h₀, ← E.left, ← E.right, B.right_eq_left_ad]
  · rw [hM]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨_, ⟨T.leviAction x, rfl⟩, ?_⟩
    change Q.R.space.left (E.ambient _) _ = Q.R.space.right _ (E.ambient _)
    rw [← h₀, ← E.left, ← E.right, T.twist, B.right_eq_left_ad]
  · rw [hM]
    rintro _ ⟨x, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨_, hn x u hu, by simp only [map_mul, map_inv, MonoidHom.comp_apply]⟩
  · intro g
    obtain ⟨y, rfl⟩ := E.ambient.surjective g
    obtain ⟨k, h₁, u, h₂, x, rfl⟩ := hf y
    rw [hM]
    exact ⟨_, (hk k).mpr h₁, _, ⟨u, h₂, rfl⟩, _, ⟨x, rfl⟩, by simp only [map_mul]; rfl⟩
  · rw [hM]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨x, rfl⟩ h
    apply (hk _).mpr
    apply hp u hu x
    apply (hk _).mp
    rw [map_mul]
    exact h

include h₀ hK hM hb in
/-- Choose a finite field for the pinning correction and use it for
both the support test and the logarithm. -/
theorem exists_pinned_origin :
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H), IsTopologicalGroup H ∧ T2Space H ∧
      ∃ R : CompactOrigin Q.R H, Nonempty (AmbientUnitPosition Q R.i R.x) ∧
        HasExponentialDecomposition T (R.i.comp E.ambient.toMonoidHom) (R.x ∘ E.space) := by
  obtain ⟨L₀⟩ := (finitePinnedChart T).1
  have h := pinnedDecomposition T n hb L₀
  exact ⟨L₀.Overgroup, inferInstance, L₀.topology, h.topological, h.separated,
    E.pinnedOrigin T h₀ n hb L₀, E.pinned_position T h₀ hK hM n hb L₀⟩

end CentralizerArrangement.CoverCells.Heights.Measures.TwistChart
end Langlands.Endoscopy.Weighted
