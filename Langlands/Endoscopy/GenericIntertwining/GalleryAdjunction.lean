import Langlands.Endoscopy.GenericIntertwining.ReflectedEntry
import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # Opposite products and reflected adjunction along minimal galleries -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining

namespace CompactTesting

/-- A separate dense open locus for each identity. -/
def OnDense (p : ℂ → Prop) : Prop := ∃ O : Set ℂ, IsOpen O ∧ Dense O ∧ ∀ z ∈ O, p z

variable {p q : ℂ → Prop}

theorem OnDense.and (hp : OnDense p) (hq : OnDense q) : OnDense (fun z => p z ∧ q z) := by
  obtain ⟨O, ho, hd, he⟩ := hp
  obtain ⟨U, hu, hf, hg⟩ := hq
  exact ⟨O ∩ U, ho.inter hu, hd.inter_of_isOpen_right hf hu,
    fun z hz => ⟨he z hz.1, hg z hz.2⟩⟩

theorem OnDense.mono (hp : OnDense p) (h : ∀ z, p z → q z) : OnDense q := by
  obtain ⟨O, ho, hd, he⟩ := hp
  exact ⟨O, ho, hd, fun z hz => h z (he z hz)⟩

private def reflection : ℂ ≃ₜ ℂ where
  toFun z := -conj z
  invFun z := -conj z
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem OnDense.reflect (hp : OnDense p) : OnDense (fun z => p (-conj z)) := by
  obtain ⟨O, ho, hd, he⟩ := hp
  exact ⟨reflection ⁻¹' O, ho.preimage reflection.continuous, hd.preimage reflection.isOpenMap,
    fun z hz => he _ hz⟩

theorem OnDense.frequent (hp : OnDense p) : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p z := by
  obtain ⟨O, ho, hd, he⟩ := hp
  exact (RationalWeyl.frequent_open (U := Set.univ) univ_mem ho (fun z _ => hd z)).mono he

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : ℂ → U →ₗ[ℂ] V} {B : ℂ → V →ₗ[ℂ] U}

/-- Extend to one punctured neighborhood for all inputs and tests. This
permits composing adjunctions originally checked on disjoint sets. -/
theorem WeakContinuation.reflected_germ (hA : WeakContinuation A) (hB : WeakContinuation B)
    {e : U →ₗ[ℂ] E} {f : V →ₗ[ℂ] F} {a : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] a, ∀ x y,
      ⟪f (A z x), f y⟫_ℂ = ⟪e x, e (B (-conj z) y)⟫_ℂ) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x y,
      ⟪f (A z x), f y⟫_ℂ = ⟪e x, e (B (-conj z) y)⟫_ℂ := by
  have ht : Tendsto reflection (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) := by
    have hr : reflection 0 = 0 := by change -conj (0 : ℂ) = 0; simp
    apply tendsto_nhdsWithin_iff.mpr
    have ht := reflection.continuous.tendsto (0 : ℂ)
    rw [hr] at ht
    refine ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun h0 => hz (reflection.injective (h0.trans hr.symm))
  filter_upwards [hA.regular, ht.eventually hB.regular] with z hz hw
  intro x y
  let l := (innerSL ℂ (f y)).toLinearMap.comp f
  let m := (innerSL ℂ (e x)).toLinearMap.comp e
  let p (u : ℂ) := l (A u x)
  let q (u : ℂ) := m (B u y)
  have h₁ : ∀ u, MeromorphicAt p u := hA.meromorphic x l
  have h₂ : ∀ u, MeromorphicAt q u := hB.meromorphic y m
  have he : ∀ᶠ u in 𝓝[≠] a, p u = conj (q (-conj u)) := by
    apply ((h₁ a).frequently_eq_iff_eventuallyEq
      (SmoothModel.Wall.meromorphic_reflect (x := a) (h₂ _))).mp
    refine h.mono fun u hu => ?_
    change ⟪f y, f (A u x)⟫_ℂ = conj ⟪e x, e (B (-conj u) y)⟫_ℂ
    rw [← hu, inner_conj_symm]
  have hv := SmoothModel.Wall.eq_reflect_of_meromorphic h₁ h₂ he (hz x l) (hw y m)
  change ⟪f y, f (A z x)⟫_ℂ = conj ⟪e x, e (B (-conj z) y)⟫_ℂ at hv
  simpa only [inner_conj_symm] using congrArg conj hv

end CompactTesting

open CompactTesting
namespace SameLeviFamily

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {π : ℂ → Representation ℂ M V} {S : Set (LeviParabolic M)}
    {d : LeviParabolic M → LeviParabolic M → ℕ} {J : ∀ z, SameLeviFamily M (π z)}

/-- For a shortest path, peel off a first step in either orientation.
Only these length-additive products and the diagonal are required. -/
structure GalleryProducts (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (π : ℂ → Representation ℂ M V) (J : ∀ z, SameLeviFamily M (π z)) : Prop where
  distance : ChamberDistance S d
  diagonal : ∀ P ∈ S, OnDense (fun z => ∀ f, J z P P f = f)
  split : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d Q R + 1 →
    OnDense (fun z => ∀ f, J z P R f = J z Q R (J z P Q f)) ∧
    OnDense (fun z => ∀ f, J z R P f = J z Q P (J z R Q f))

namespace GalleryProducts

/-- The Plancherel product reduces to adjacent pairs. The four dense
open sets at a step can be chosen independently. -/
theorem plancherel (g : GalleryProducts S d π J) {r : ℂ → LeviParabolic M → LeviParabolic M → ℂ}
    (h₀ : ∀ P ∈ S, ∀ z, r z P P = 1)
    (hs : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d Q R + 1 →
      ∀ z, r z R P * r z P R = (r z R Q * r z Q R) * (r z Q P * r z P Q))
    (ha : ∀ P ∈ S, ∀ Q ∈ S, d P Q = 1 → OnDense (fun z => ∀ f,
      J z Q P (J z P Q f) = (r z Q P * r z P Q) • f)) : PlancherelOn S π J r := by
  intro P hP R hR
  change OnDense (fun z => ∀ f, J z R P (J z P R f) = (r z R P * r z P R) • f)
  generalize hn : d P R = n
  induction n generalizing P with
  | zero =>
    obtain rfl := g.distance.eq_of_eq_zero P hP R hR hn
    exact (g.diagonal P hP).mono fun z hz f => by rw [hz, hz, h₀ P hP z, one_mul, one_smul]
  | succ k ih =>
    obtain ⟨Q, hQ, hpq, hqr⟩ := g.distance.exists_adjacent P hP R hR k hn
    have he : d P R = d Q R + 1 := by rw [hqr, hn]
    obtain ⟨hf, hb⟩ := g.split P hP Q hQ R hR hpq he
    refine ((hf.and hb).and ((ih Q hQ hqr).and (ha P hP Q hQ hpq))).mono ?_
    rintro z ⟨⟨hu, hv⟩, hx, hy⟩ f
    rw [hu, hv, hx, map_smul, hy, smul_smul, hs P hP Q hQ R hR hpq he]

variable {B : LeviParabolic M → Type*} [∀ P, NormedAddCommGroup (B P)] [∀ P, InnerProductSpace ℂ (B P)]
    (X : ∀ P ∈ S, P.FlatPicture K π)
    (e : ∀ P ∈ S, P.toParabolic.sections (π 0) →ₗ[ℂ] B P)

/-- Reflected adjunction for an ordered pair in the fixed pictures. -/
def Pairing (J : ∀ z, SameLeviFamily M (π z)) (P : LeviParabolic M) (hP : P ∈ S)
    (R : LeviParabolic M) (hR : R ∈ S) (z : ℂ) : Prop :=
  ∀ x y, ⟪e R hR ((X P hP).operator (X R hR) (fun t => J t P R) z x), e R hR y⟫_ℂ =
    ⟪e P hP x, e P hP ((X R hR).operator (X P hP) (fun t => J t R P) (-conj z) y)⟫_ℂ

private theorem pairing_germ (hJ : SameLeviFamily.MeromorphicOn K S π J)
    {P R : LeviParabolic M} {hP : P ∈ S} {hR : R ∈ S} {a : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] a, Pairing X e J P hP R hR z) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Pairing X e J P hP R hR z :=
  ((X P hP).weakContinuation (X R hR) _ (hJ P hP R hR)).reflected_germ
    ((X R hR).weakContinuation (X P hP) _ (hJ R hR P hP)) (e := e P hP) (f := e R hR) h

private theorem operator_comp {P Q R : LeviParabolic M} (hP : P ∈ S) (hQ : Q ∈ S) (hR : R ∈ S)
    {z : ℂ} (h : ∀ f, J z P R f = J z Q R (J z P Q f)) (x : P.toParabolic.sections (π 0)) :
    (X P hP).operator (X R hR) (fun t => J t P R) z x =
      (X Q hQ).operator (X R hR) (fun t => J t Q R) z
        ((X P hP).operator (X Q hQ) (fun t => J t P Q) z x) := by
  change ((X R hR).fiber z).symm (J z P R ((X P hP).fiber z x)) =
    ((X R hR).fiber z).symm (J z Q R ((X Q hQ).fiber z (((X Q hQ).fiber z).symm
      (J z P Q ((X P hP).fiber z x)))))
  rw [LinearEquiv.apply_symm_apply, h]

private theorem operator_diagonal {P : LeviParabolic M} (hP : P ∈ S) {z : ℂ}
    (h : ∀ f, J z P P f = f) (x : P.toParabolic.sections (π 0)) :
    (X P hP).operator (X P hP) (fun t => J t P P) z x = x := by
  change ((X P hP).fiber z).symm (J z P P ((X P hP).fiber z x)) = x
  rw [h, LinearEquiv.symm_apply_apply]

/-- It suffices to test reflected adjunction on accumulating sets for
adjacent pairs. No intersection of those sets is assumed. -/
theorem reflected (g : GalleryProducts S d π J) (hJ : SameLeviFamily.MeromorphicOn K S π J)
    (ha : ∀ P hP Q hQ, d P Q = 1 → ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, Pairing X e J P hP Q hQ z)
    (P : LeviParabolic M) (hP : P ∈ S) (R : LeviParabolic M) (hR : R ∈ S) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), Pairing X e J P hP R hR z := by
  generalize hn : d P R = n
  induction n generalizing P with
  | zero =>
    obtain rfl := g.distance.eq_of_eq_zero P hP R hR hn
    apply pairing_germ X e hJ (a := 0)
    refine ((g.diagonal P hP).and (g.diagonal P hP).reflect).frequent.mono ?_
    rintro z ⟨hz, hw⟩ x y
    rw [operator_diagonal X (J := J) hP hz, operator_diagonal X (J := J) hP hw]
  | succ k ih =>
    obtain ⟨Q, hQ, hpq, hqr⟩ := g.distance.exists_adjacent P hP R hR k hn
    have he : d P R = d Q R + 1 := by rw [hqr, hn]
    obtain ⟨hf, hb⟩ := g.split P hP Q hQ R hR hpq he
    obtain ⟨a, had⟩ := ha P hP Q hQ hpq
    have hp := pairing_germ X e hJ had
    apply pairing_germ X e hJ (a := 0)
    refine (((hf.and hb.reflect).frequent.and_eventually hp).and_eventually (ih Q hQ hqr)).mono ?_
    rintro z ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ x y
    rw [operator_comp X (J := J) hP hQ hR hz, operator_comp X (J := J) hR hQ hP hw,
      hy _ _, hx _ _]

end GalleryProducts
end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
