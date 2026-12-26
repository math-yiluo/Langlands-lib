import Langlands.Endoscopy.GenericIntertwining.FlatPicture
import Langlands.Endoscopy.GenericIntertwining.UnramifiedFlatProof

/-! # The induced action on a line of unramified twists -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

namespace CompactTesting

/-- Scalar variation through finitely many levels of a function suffices
for regularity of the vector from which it was obtained by restriction. -/
theorem regular_of_levels {U V α β : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (R : U →ₗ[ℂ] (α → V)) (hR : Function.Injective R)
    (level : α → β) (hlevel : (Set.range level).Finite)
    (c : β → ℂ → ℂ) (hc : ∀ b, AnalyticAt ℂ (c b) 0)
    (v : α → V) {F : ℂ → U} (he : ∀ z k, R (F z) k = c (level k) z • v k) :
    Regular F := by
  classical
  let := hlevel.fintype
  let n := Fintype.card (Set.range level)
  let e : Set.range level ≃ Fin n := Fintype.equivFin _
  let j (k : α) := e ⟨level k, k, rfl⟩
  let a (i : Fin n) := c (e.symm i).val
  let b (i : Fin n) (k : α) := if j k = i then v k else 0
  refine ⟨n, a, fun i => R.leftInverse (b i), fun i => hc _, Eventually.of_forall ?_⟩
  intro z
  have hr : R (F z) = ∑ i, a i z • b i := by
    funext k
    rw [he, Finset.sum_apply, Finset.sum_eq_single (j k)]
    · simp only [Pi.smul_apply, b, ite_true, a, j, Equiv.symm_apply_apply]
    · intro i _ hi
      simp only [Pi.smul_apply, b, ite_eq_right (Ne.symm hi), smul_zero]
    · simp
  rw [← LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hR) (F z), hr,
    map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

end CompactTesting

namespace LeviParabolic

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P : LeviParabolic M} {ι : Type*} [Fintype ι]
    {H : M →* Multiplicative (ι → ℤ)}

/-- Iwasawa data for the height of an unramified twist. -/
structure HeightData (P : LeviParabolic M) (K : Subgroup G)
    (H : M →* Multiplicative (ι → ℤ)) : Prop where
  compact : IsCompact (K : Set G)
  isOpen : IsOpen (K : Set G)
  iwasawa : ∀ g : G, ∃ p ∈ P.P, ∃ k ∈ K, g = p * k
  trivial : ∀ p : P.P, (p : G) ∈ K → H (P.toParabolic.split.projection p) = 1

namespace HeightData

variable (d : P.HeightData K H) (π : Representation ℂ M V) (q : ℝ) (s : ℂ → ι → ℂ)

/-- Restrict flat extensions for all unramified parameters to the line. -/
theorem picture (d : P.HeightData K H) :
    P.FlatPicture K (fun z => unramifiedTwist π H q (s z)) where
  iwasawa g := by
    obtain ⟨p, hp, k, hk, h⟩ := d.iwasawa g
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, h⟩
  extensions z f := by
    obtain ⟨F, hF, he⟩ := unramifiedFlat P K π H q d.isOpen d.iwasawa d.trivial (s z) f
    exact ⟨fun t => F (s t), fun t u => hF (s t) (s u), he⟩

omit [LocallyCompactSpace G] [Fintype ι] in
private theorem finite_height (d : P.HeightData K H) (h : G → Multiplicative (ι → ℤ))
    (hr : ∀ g k : G, k ∈ K → h (g * k) = h g) (g : G) :
    (Set.range (fun k : K => h (k.val * g))).Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp d.compact
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k
  have hm : (k.val * g)⁻¹ * (k.val * g) ∈ K := by
    rw [inv_mul_cancel]
    exact K.one_mem
  have ht : Continuous (fun x : K => (k.val * g)⁻¹ * (x.val * g)) :=
    continuous_const.mul (continuous_subtype_val.mul continuous_const)
  filter_upwards [ht.continuousAt (x := k) (d.isOpen.mem_nhds hm)] with x hx
  simpa only [mul_inv_cancel_left] using hr (k.val * g) _ hx

private theorem analytic_character (hs : ∀ i, AnalyticAt ℂ (fun z => s z i) 0)
    (b : Multiplicative (ι → ℤ)) :
    AnalyticAt ℂ (fun z => (unramifiedCharacter (MonoidHom.id _) q (s z - s 0) b : ℂ)) 0 := by
  change AnalyticAt ℂ (fun z => Complex.exp
    (-(∑ i, (s z i - s 0 i) * ((b.toAdd i : ℤ) : ℂ)) * (Real.log q : ℂ))) 0
  apply AnalyticAt.cexp
  refine AnalyticAt.mul (AnalyticAt.neg (Finset.analyticAt_fun_sum _ ?_)) analyticAt_const
  exact fun i _ => ((hs i).sub analyticAt_const).mul analyticAt_const

include d in
/-- Each translate of `K` sees only finitely many Iwasawa heights. The
induced right action therefore has finite analytic expansions at zero. -/
theorem regular (hs : ∀ i, AnalyticAt ℂ (fun z => s z i) 0) :
    (d.picture π q s).RegularAction := by
  let X := d.picture π q s
  intro g f
  obtain ⟨h, hm, hr, h₁⟩ := P.exists_unramifiedHeight H d.iwasawa d.trivial
  obtain ⟨F, hf, he⟩ := unramifiedFlat P K π H q d.isOpen d.iwasawa d.trivial (s 0) f
  have hx (z : ℂ) : X.fiber z f = F (s z) := by
    rw [← he]
    exact X.fiber_apply (f := fun t => F (s t)) (fun t u => hf (s t) (s u)) z
  let R := P.toParabolic.restrictTo K (unramifiedTwist π H q (s 0))
  refine CompactTesting.regular_of_levels R
    (P.toParabolic.restrictTo_injective K X.iwasawa _)
    (fun k => h (k.val * g)) (d.finite_height h hr g) _
    (analytic_character q s hs) (fun k => P.toParabolic.eval _ f (k.val * g)) ?_
  intro z k
  have hflat := X.flat (X.action g z f) z 0 k.val k.property
  have hz : X.fiber z (X.action g z f) = P.toParabolic.ind _ g (X.fiber z f) :=
    (X.fiber z).apply_symm_apply _
  have hzero (v : P.toParabolic.sections (unramifiedTwist π H q (s 0))) :
      X.fiber 0 v = v := by
    obtain ⟨u, hu, rfl⟩ := X.extensions 0 v
    exact X.fiber_apply hu 0
  dsimp only at hflat
  rw [hzero, hz, hx] at hflat
  refine hflat.symm.trans ?_
  change P.toParabolic.eval _ (F (s z)) (k.val * g) = _
  obtain ⟨p, hp, t, ht, ht'⟩ := d.iwasawa (k.val * g)
  have hl : h (k.val * g) = H (P.toParabolic.split.projection ⟨p, hp⟩) := by
    rw [ht', hm ⟨p, hp⟩ t, h₁ t ht, mul_one]
  rw [hl, ht', ← he]
  exact hf.eval_mul_unramified (s z) (s 0) ⟨p, hp⟩ ht

end HeightData
end LeviParabolic
end Langlands.Endoscopy.GenericIntertwining
