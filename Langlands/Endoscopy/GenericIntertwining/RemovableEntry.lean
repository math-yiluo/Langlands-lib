import Langlands.Endoscopy.GenericIntertwining.FlatPicture

/-! # Removing poles of a family of normalized entries on one complex line -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

namespace CompactTesting

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- For each input the scalar tests bounded on accumulating sets separate
the target vectors. The test and the accumulating set may depend on both
the input and the vector to be detected. -/
def BoundedTests (A : ℂ → U →ₗ[ℂ] V) : Prop :=
  ∀ x : U, ∀ y : V, y ≠ 0 → ∃ ℓ : Module.Dual ℂ V, ℓ y ≠ 0 ∧
    ∃ C : ℝ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖ℓ (A z x)‖ ≤ C

theorem BoundedTests.extend {A : ℂ → U →ₗ[ℂ] V} (hb : BoundedTests A)
    (hm : ∀ x, ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (v : Fin n → V),
      (∀ i, MeromorphicAt (a i) 0) ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), A z x = ∑ i, a i z • v i) :
    ∃ B : ℂ → U →ₗ[ℂ] V, (∀ x, Regular (fun z => B z x)) ∧ ∀ z, z ≠ 0 → B z = A z := by
  apply extend_linear
  intro x
  obtain ⟨n, a, v, ha, he⟩ := hm x
  let W := Submodule.span ℂ (Set.range v)
  refine ⟨W, FiniteDimensional.span_of_finite ℂ (Set.finite_range v), ?_, ?_⟩
  · filter_upwards [he] with z hz
    rw [hz]
    exact Submodule.sum_mem _ fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  intro y _ hy
  obtain ⟨ℓ, hℓ, hbound⟩ := hb x y hy
  refine ⟨ℓ, hℓ, ?_, hbound⟩
  have ht : MeromorphicAt (fun z => ∑ i, a i z * ℓ (v i)) 0 :=
    MeromorphicAt.fun_sum fun i _ => (ha i).mul analyticAt_const.meromorphicAt
  apply ht.congr
  filter_upwards [he] with z hz
  simp only [hz, map_sum, map_smul, smul_eq_mul]

end CompactTesting

open CompactTesting

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {π : ℂ → Representation ℂ M V} {P Q : LeviParabolic M}

namespace LeviParabolic.FlatPicture

variable (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)
    (J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)))
    (B : ℂ → P.toParabolic.sections (π 0) →ₗ[ℂ] Q.toParabolic.sections (π 0))

/-- Transport equivariance back to the varying induced representations. -/
def onFibers (h : ∀ g z f, B z (X.action g z f) = Y.action g z (B z f)) (z : ℂ) :
    (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)) where
  toLinearMap := (Y.fiber z).toLinearMap.comp ((B z).comp (X.fiber z).symm.toLinearMap)
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    have he := congrArg (Y.fiber z) (h g z ((X.fiber z).symm f))
    simp only [action, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at he
    exact he

private theorem push_sum {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (e : U ≃ₗ[ℂ] W) {n : ℕ}
    {x : U} {a : Fin n → ℂ} {v : Fin n → U} (h : x = ∑ i, a i • v i) :
    e x = ∑ i, a i • e (v i) := by simp only [h, map_sum, map_smul]

theorem regularize (hX : X.RegularAction) (hY : Y.RegularAction)
    (hJ : P.MeromorphicEntry Q K π J) {r : ℂ → ℂ} (hr : MeromorphicAt r 0)
    (hb : BoundedTests (fun z => (r z)⁻¹ • X.operator Y J z)) :
    ∃ R : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)),
      (∀ z, z ≠ 0 → R z = (r z)⁻¹ • J z) ∧
      ∀ f : ∀ z, P.toParabolic.sections (π z), P.Flat K π f →
        ∃ (n : ℕ) (a : Fin n → ℂ → ℂ) (g : Fin n → ∀ z, Q.toParabolic.sections (π z)),
          (∀ i, AnalyticAt ℂ (a i) 0) ∧ (∀ i, Q.Flat K π (g i)) ∧
          ∀ᶠ z in 𝓝 (0 : ℂ), R z (f z) = ∑ i, a i z • g i z := by
  obtain ⟨T, ht, he⟩ := hb.extend (X.expansion Y J hJ hr)
  have hi (g : G) (z : ℂ) (hz : z ≠ 0) (f : P.toParabolic.sections (π 0)) :
      T z (X.action g z f) = Y.action g z (T z f) := by
    rw [he z hz, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, X.equivariant Y J]
  have hi' (g : G) (z : ℂ) (f : P.toParabolic.sections (π 0)) :
      T z (X.action g z f) = Y.action g z (T z f) := by
    by_cases hz : z = 0
    · subst z
      exact intertwines_zero T (X.action g) (Y.action g) ht (hX g) (hY g) (hi g) f
    exact hi g z hz f
  refine ⟨X.onFibers Y T hi', ?_, ?_⟩
  · intro z hz
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change Y.fiber z (T z ((X.fiber z).symm f)) = (r z)⁻¹ • J z f
    rw [he z hz, LinearMap.smul_apply, map_smul]
    simp only [operator, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rfl
  intro f hf
  obtain ⟨n, a, v, ha, hv⟩ := ht (f 0)
  refine ⟨n, a, fun i z => Y.fiber z (v i), ha, fun i => Y.flat _, ?_⟩
  filter_upwards [hv] with z hz
  change Y.fiber z (T z ((X.fiber z).symm (f z))) = _
  rw [X.symm_apply hf]
  exact push_sum (Y.fiber z) (a := fun i => a i z) hz

end LeviParabolic.FlatPicture

namespace SameLeviFamily

/-- On one complex line a meromorphic same-Levi family with meromorphic
normalizers admits a normalized value under the compact boundedness test. -/
theorem exists_normalizedValue_of_boundedTests {S : Set (LeviParabolic M)}
    {J : ∀ z, SameLeviFamily M (π z)}
    {r : ℂ → LeviParabolic M → LeviParabolic M → ℂ}
    (X : ∀ P ∈ S, P.FlatPicture K π) (hX : ∀ P hP, (X P hP).RegularAction)
    (hJ : SameLeviFamily.MeromorphicOn K S π J)
    (hr : ∀ P ∈ S, ∀ Q ∈ S, MeromorphicAt (fun z => r z P Q) 0)
    (hb : ∀ P hP Q hQ, BoundedTests (fun z =>
      (r z P Q)⁻¹ • (X P hP).operator (X Q hQ) (fun t => J t P Q) z)) :
    ∃ R, IsNormalizedValue K S π J r 0 R := by
  classical
  have h (P : LeviParabolic M) (hP : P ∈ S) (Q : LeviParabolic M) (hQ : Q ∈ S) :=
    (X P hP).regularize (X Q hQ) (fun z => J z P Q) (hX P hP) (hX Q hQ)
      (hJ P hP Q hQ) (hr P hP Q hQ) (hb P hP Q hQ)
  choose A hA ha using h
  let R (z : ℂ) : SameLeviFamily M (π z) := fun P Q =>
    if hP : P ∈ S then if hQ : Q ∈ S then A P hP Q hQ z else 0 else 0
  refine ⟨R 0, R, ?_, fun _ _ _ _ => rfl, Set.univ, univ_mem, {0}ᶜ,
    isClosed_singleton.isOpen_compl, Set.subset_univ _, ?_, ?_⟩
  · intro P hP Q hQ f hf
    simpa only [R, dite_eq_left hP, dite_eq_left hQ] using ha P hP Q hQ f hf
  · intro z _
    by_cases hz : z = 0
    · subst z
      exact mem_closure_iff_nhdsWithin_neBot.mpr inferInstance
    exact subset_closure hz
  intro z hz P hP Q hQ
  simpa only [R, dite_eq_left hP, dite_eq_left hQ] using hA P hP Q hQ z hz

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
