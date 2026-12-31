import Langlands.Endoscopy.GenericIntertwining.TransverseEntry
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction

/-! # Joint analyticity of right translations via Iwasawa heights -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic.HeightData

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P : LeviParabolic M} {ι : Type*} [Fintype ι]
    {H : M →* Multiplicative (ι → ℤ)}

/-- The source Iwasawa height, normalized to be trivial on the compact subgroup. -/
def level (d : P.HeightData K H) : G → Multiplicative (ι → ℤ) :=
  (P.exists_unramifiedHeight H d.iwasawa d.trivial).choose

variable (d : P.HeightData K H)

omit [Fintype ι] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem level_mul (p : P.P) {k : G} (hk : k ∈ K) :
    d.level (p.val * k) = H (P.toParabolic.split.projection p) := by
  obtain ⟨hm, _, hk'⟩ := (P.exists_unramifiedHeight H d.iwasawa d.trivial).choose_spec
  rw [level, hm p k, hk' _ hk, mul_one]

omit [Fintype ι] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem level_right (x : G) {k : G} (hk : k ∈ K) : d.level (x * k) = d.level x :=
  (P.exists_unramifiedHeight H d.iwasawa d.trivial).choose_spec.2.1 x k hk

omit [Fintype ι] [LocallyCompactSpace G] in
theorem finite_levels (x : G) : (Set.range (fun k : K => d.level (k.val * x))).Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp d.compact
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k
  have ht : Continuous (fun y : K => (k.val * x)⁻¹ * (y.val * x)) := by fun_prop
  have h : (k.val * x)⁻¹ * (k.val * x) ∈ K := by rw [inv_mul_cancel]; exact K.one_mem
  filter_upwards [ht.continuousAt (x := k) (d.isOpen.mem_nhds h)] with y hy
  simpa only [mul_inv_cancel_left] using d.level_right (k.val * x) hy

variable {π : Representation ℂ M V} {q : ℝ}

theorem eval_level {f : ∀ s, P.toParabolic.sections (unramifiedTwist π H q s)}
    (hf : P.Flat K (unramifiedTwist π H q) f) (s t : ι → ℂ) (x : G) :
    P.toParabolic.eval _ (f s) x =
      (unramifiedCharacter (MonoidHom.id _) q (s - t) (d.level x) : ℂ) •
        P.toParabolic.eval _ (f t) x := by
  obtain ⟨p, hp, k, hk, rfl⟩ := d.iwasawa x
  rw [d.level_mul ⟨p, hp⟩ hk]
  exact hf.eval_mul_unramified s t ⟨p, hp⟩ hk

private theorem analytic_level (t : ι → ℂ) (b : Multiplicative (ι → ℤ)) :
    AnalyticAt ℂ (fun s => (unramifiedCharacter (MonoidHom.id _) q (s - t) b : ℂ)) t := by
  change AnalyticAt ℂ (fun s : ι → ℂ => Complex.exp
    (-(∑ i, (s i - t i) * ((b.toAdd i : ℤ) : ℂ)) * (Real.log q : ℂ))) t
  apply AnalyticAt.cexp
  refine AnalyticAt.mul (AnalyticAt.neg (Finset.analyticAt_fun_sum _ ?_)) analyticAt_const
  exact fun i _ => (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt t).sub
    analyticAt_const).mul analyticAt_const

include d in
/-- Each level gives one vector in a finite expansion on the full parameter space. -/
theorem regularTranslations (π : Representation ℂ M V) (q : ℝ) :
    P.RegularTranslations K (unramifiedTwist π H q) := by
  intro x t f hf
  let τ := unramifiedTwist π H q
  let r (s : ι → ℂ) := P.toParabolic.restrictTo K (τ s)
  let l (k : K) := d.level (k.val * x)
  let := (d.finite_levels x).fintype
  let n := Fintype.card (Set.range l)
  let e : Set.range l ≃ Fin n := Fintype.equivFin _
  let j (k : K) := e ⟨l k, k, rfl⟩
  let a (i : Fin n) (s : ι → ℂ) := (unramifiedCharacter (MonoidHom.id _) q (s - t) (e.symm i).val : ℂ)
  let b (i : Fin n) (k : K) := if j k = i then P.toParabolic.eval _ (f t) (k.val * x) else 0
  have hi : ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val := (d.picture π q (fun _ => t)).iwasawa
  choose v hv hv₀ using fun i => unramifiedFlat P K π H q d.isOpen d.iwasawa d.trivial t
    ((r t).leftInverse (b i))
  refine ⟨n, a, v, fun i => analytic_level t _, hv, Eventually.of_forall ?_⟩
  intro s
  let w := P.toParabolic.ind (τ s) x (f s)
  have hr : r s w = ∑ i, a i s • b i := by
    funext k
    change P.toParabolic.eval _ (f s) (k.val * x) = _
    rw [d.eval_level hf s t, Finset.sum_apply, Finset.sum_eq_single (j k)]
    · simp only [Pi.smul_apply, b, ite_true, a, j, Equiv.symm_apply_apply, l]
    · intro i _ h
      simp only [Pi.smul_apply, b, ite_eq_right (Ne.symm h), smul_zero]
    · simp
  obtain ⟨F, hF, hFs⟩ := unramifiedFlat P K π H q d.isOpen d.iwasawa d.trivial s w
  have hFt : F t = ∑ i, a i s • v i t := by
    have h : P.flatMove K τ s t w = F t := by
      rw [← hFs]
      exact flatMove_eq hi (funext fun k => hF _ _ _ k.2)
    rw [← h, flatMove, LinearMap.comp_apply, hr, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hv₀ i]
  have hst : P.flatMove K τ t s (F t) = w := by
    rw [← hFs]
    exact flatMove_eq hi (funext fun k => hF _ _ _ k.2)
  change w = _
  rw [← hst, hFt, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (a i s • ·) (flatMove_eq hi (funext fun k => hv i t s _ k.2))

end Langlands.Endoscopy.GenericIntertwining.LeviParabolic.HeightData
