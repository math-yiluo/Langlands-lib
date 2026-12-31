import Langlands.Endoscopy.CoTempered.FlagQuotients
import Langlands.Endoscopy.CoTempered.FlagFactors

/-! # The two reordering products on a line through the marked point -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Filter _root_.Topology
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k

namespace Mixed.SourceQuotients
open private restrict_value from Langlands.Endoscopy.CoTempered.FlagQuotients
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K M : Subgroup G} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {S T : Set (LeviParabolic M)} {π : Parameters b k → Representation ℂ M V}
  {I : ∀ p, SameLeviFamily M (π p)} {R : Parameters b k → LeviParabolic M → LeviParabolic M → ℂ}

/-- A single exceptional set works simultaneously for every section of
one source. There is no admissibility or uniform bound on expansion lengths. -/
private theorem continue_inverse (hI : SameLeviFamily.MeromorphicOn K T π I)
    {P Q : LeviParabolic M} (hP : P ∈ T) (hQ : Q ∈ T)
    (iw : ∀ g : G, ∃ a ∈ P.P, ∃ k ∈ K, g = a * k)
    (flat : P.HasFlatExtensions K π)
    (hi : OffZeros (fun p => (∀ i, (p i).re = 0) → ∀ f, I p Q P (I p P Q f) = f)) :
    OffZeros (fun p => ∀ f, I p Q P (I p P Q f) = f) := by
  obtain ⟨d,hd,nd,ed⟩ := hI P hP Q hQ
  obtain ⟨e,he,ne,ee⟩ := hI Q hQ P hP
  have h : OffZeros (fun z => d z ≠ 0) := ⟨d,hd,nd,fun _ h => h⟩
  have h' : OffZeros (fun z => e z ≠ 0) := ⟨e,he,ne,fun _ h => h⟩
  have hh := h.and h'
  obtain ⟨c,hc,nc,ec⟩ := hh.and hi
  apply hh.imp
  intro p hp x
  obtain ⟨f,hf,rfl⟩ := flat p x
  obtain ⟨n,a,u,ha,hu,eu⟩ := ed f hf
  choose m t v ht hv ev using fun i => ee (u i) (hu i)
  apply P.sections_ext_of_eval_eq iw
  intro g hg
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let L (z : Λ) : P.toParabolic.sections (π z) →ₗ[ℂ] ℂ :=
    ℓ.comp ({ toFun := fun y => P.toParabolic.eval (π z) y g
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl } : P.toParabolic.sections (π z) →ₗ[ℂ] _)
  let A (z : Λ) := ∑ i, a i z * ∑ j, t i j z * L p (v i j p)
  have hA : AnalyticOnNhd ℂ A Set.univ := fun z _ => Finset.analyticAt_fun_sum _ fun i _ =>
    (ha i z trivial).mul (Finset.analyticAt_fun_sum _ fun j _ => (ht i j z trivial).mul analyticAt_const)
  have hval (z : Λ) (hz : d z ≠ 0 ∧ e z ≠ 0) :
      (e z * d z) * L z (I z Q P (I z P Q (f z))) = A z := by
    rw [← smul_eq_mul, ← map_smul (L z), mul_smul, ← map_smul (I z Q P),
      eu z hz.1, map_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul (I z Q P), smul_comm (e z) (a i z), ev i z hz.2, map_smul, smul_eq_mul,
      map_sum]
    refine congrArg (a i z * ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul,smul_eq_mul]
    exact congrArg (fun y => t i j z * ℓ y) (hv i j z p g hg)
  have hz : A p - (e p * d p) * L p (f p) = 0 := by
    refine eq_zero_of_imaginary (hA.sub ((he.mul hd).mul analyticOnNhd_const)) hc nc ?_ p
    intro z him hcz
    obtain ⟨hde,hinv⟩ := ec z hcz
    change A z - e z * d z * L p (f p) = 0
    rw [← hval z hde,hinv him,sub_eq_zero]
    exact congrArg (fun y => e z * d z * ℓ y) (hf z p g hg)
  rw [map_sub,sub_eq_zero]
  exact mul_left_cancel₀ (mul_ne_zero hp.2 hp.1) ((hval p hp).trans (sub_eq_zero.mp hz))

variable (X : SourceQuotients K T π I R) (fin : T.Finite) (sub : T ⊆ S)
  (iw : ∀ P ∈ T, ∀ g : G, ∃ a ∈ P.P, ∃ k ∈ K, g = a * k)
  (flat : ∀ P ∈ T, P.HasFlatExtensions K π)
  (axis : SameLeviFamily.SourceAxisLaws K S π I R)

include X fin sub iw flat axis in
private theorem diagonal {P : LeviParabolic M} (hP : P ∈ T) :
    OffZeros (fun p => (∀ i, (p i).re = 0) → ∀ f, (I p).normalize (R p) P P f = f) := by
  classical
  apply (X.regular fin).imp
  intro p hp hi f
  have h := (axis p hi).1 P (sub hP) f
  by_cases hv : ∃ J, SameLeviFamily.IsNormalizedValue K S π I R p J
  · rw [SameLeviFamily.normalizedValue,dite_eq_left hv,SameLeviFamily.extendByZero,
      ite_eq_left ⟨sub hP,sub hP⟩] at h
    rw [hp.eq_of_isNormalizedValue iw flat (restrict_value sub hv.choose_spec) P hP P hP]
    exact h
  · rw [SameLeviFamily.normalizedValue,dite_eq_right hv] at h
    have hf : f = 0 := h.symm
    rw [hf,map_zero]

include X fin sub iw flat axis in
/-- Plancherel identities for the raw operators and simultaneous
nonvanishing of the factors on the full parameter space off zeros. -/
theorem inversions : OffZeros (fun p => ∀ P ∈ T, ∀ Q ∈ T,
    R p P Q ≠ 0 ∧ ∀ f, I p Q P (I p P Q f) = (R p Q P * R p P Q) • f) := by
  refine OffZeros.forall_mem fin ?_
  intro P hP
  refine OffZeros.forall_mem fin ?_
  intro Q hQ
  have hi := (X.products fin sub iw flat axis).and (X.diagonal fin sub iw flat axis hP)
  have h := continue_inverse X.normalized hP hQ (iw P hP) (flat P hP) (hi.imp (by
    intro p hp him f
    exact (DFunLike.congr_fun (hp.1 him P hP Q hQ P hP) f).trans (hp.2 him f)))
  refine (h.and ((X.ratio P hP Q hQ).nonzero.and (X.ratio Q hQ P hP).nonzero)).imp ?_
  rintro p ⟨inv,hpq,hqp⟩
  refine ⟨hpq,fun f => ?_⟩
  have hv : (R p Q P)⁻¹ • I p Q P ((R p P Q)⁻¹ • I p P Q f) = f := inv f
  rw [map_smul,← mul_smul,← mul_inv] at hv
  exact (inv_smul_eq_iff₀ (mul_ne_zero hqp hpq)).mp hv

end Mixed.SourceQuotients

namespace Series.WeylChange
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  {A B : Series.{g,r,0} (Parameters b k) K}

private theorem line_exists {P : Λ → Prop} (h : OffZeros P) (m : Λ) :
    ∃ q : Λ, P q ∧ Tendsto (fun z : ℂ => m + z • (q - m)) (𝓝 0) (𝓝 m) ∧
      ∃ O : Set ℂ, IsOpen O ∧ Dense O ∧ ∀ z ∈ O, P (m + z • (q - m)) := by
  obtain ⟨d,hd,⟨q,hq⟩,he⟩ := h
  let l := fun z : ℂ => m + z • (q - m)
  have hl : AnalyticOnNhd ℂ l Set.univ :=
    fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ha := hd.comp hl (Set.mapsTo_univ _ _)
  refine ⟨q,he q hq,?_,{z | d (l z) ≠ 0},?_,?_,fun z hz => he _ hz⟩
  · have ht := (hl 0 trivial).continuousAt.tendsto
    rwa [show l 0 = m by simp [l]] at ht
  · exact isOpen_ne_fun (continuous_iff_continuousAt.mpr fun z => (ha z trivial).continuousAt)
      continuous_const
  · intro z
    rw [mem_closure_iff_frequently]
    intro hn
    have hv : d ∘ l =ᶠ[𝓝 z] 0 := by
      filter_upwards [hn] with w hw
      exact not_not.mp hw
    have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) hv (Set.mem_univ 1)
    exact hq (by simpa [Function.comp_apply,l] using hz)

/-- Interpolate affinely to an exponent where the raw products satisfy the
inverse formula and the normalizing factors are nonzero. Both properties
hold on a dense open set of interpolation parameters. -/
def comparisonOfSource (D : A.WeylChange B) (m : Λ)
    {S T : Set (LeviParabolic A.D.M)}
    {I : ∀ p, SameLeviFamily A.D.M (A.mixedRep p)}
    {R : Λ → LeviParabolic A.D.M → LeviParabolic A.D.M → ℂ}
    (X : SourceQuotients K.toSubgroup T A.mixedRep I R)
    (fin : T.Finite) (sub : T ⊆ S) (src : A.D.toLevi ∈ T) (tgt : D.w.pullback ∈ T)
    (iw : ∀ P ∈ T, ∀ g : G, ∃ a ∈ P.P, ∃ k ∈ K, g = a * k)
    (flat : ∀ P ∈ T, P.HasFlatExtensions K.toSubgroup A.mixedRep)
    (axis : SameLeviFamily.SourceAxisLaws K.toSubgroup S A.mixedRep I R) : D.Comparison m := by
  let hl := line_exists (X.inversions fin sub iw flat axis) m
  let l := fun z : ℂ => m + z • (hl.choose - m)
  refine ⟨l,hl.choose_spec.2.1,T,src,tgt,fun z => I (l z),fun z => R (l z),?_,?_⟩
  · obtain ⟨O,ho,hD,hv⟩ := hl.choose_spec.2.2
    exact fun P hp Q hq => ⟨O,ho,hD,fun z hz => (hv z hz P hp Q hq).2⟩
  · obtain ⟨O,ho,hD,hv⟩ := hl.choose_spec.2.2
    exact hD.mono fun z hz => mul_ne_zero (hv z hz _ src _ tgt).1 (hv z hz _ tgt _ src).1

end Series.WeylChange
end Langlands.Endoscopy.CoTempered.MainDiagram
