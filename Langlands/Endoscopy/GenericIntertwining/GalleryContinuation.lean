import Langlands.Endoscopy.GenericIntertwining.GalleryAdjunction
import Langlands.Endoscopy.GenericIntertwining.EntryUniqueness

/-! # Continuing length-additive intertwining products from independent overlaps -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining

open CompactTesting

theorem CompactTesting.OnDense.of_punctured {p : ℂ → Prop}
    (h : ∀ t, ∀ᶠ z in 𝓝[≠] t, p z) : OnDense p := by
  refine ⟨{z | p z}, isOpen_iff_mem_nhds.mpr ?_, ?_, fun _ hz => hz⟩
  · intro t ht
    filter_upwards [eventually_nhdsWithin_iff.mp (h t)] with z hz
    by_cases he : z = t
    · exact he.symm ▸ (show p t from ht)
    · exact hz he
  · intro t
    apply mem_closure_iff_frequently.mpr
    exact (h t).frequently.filter_mono nhdsWithin_le_nhds

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P Q R : LeviParabolic M} {π : ℂ → Representation ℂ M V}

namespace LeviParabolic.MeromorphicEntry

theorem identity (P : LeviParabolic M) (K : Subgroup G) (π : ℂ → Representation ℂ M V) :
    P.MeromorphicEntry P K π (fun z => Representation.IntertwiningMap.id (P.toParabolic.ind (π z))) := by
  refine ⟨fun _ => 1, analyticOnNhd_const, ⟨0, one_ne_zero⟩, ?_⟩
  intro f hf
  refine ⟨1, fun _ _ => 1, fun _ => f, fun _ => analyticOnNhd_const, fun _ => hf, ?_⟩
  intro z _
  simp

/-- The global denominator of a composition can be taken to be the
product of the two denominators, independently of the test section. -/
theorem comp
    {A : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {B : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (R.toParabolic.ind (π z))}
    (hB : Q.MeromorphicEntry R K π B) (hA : P.MeromorphicEntry Q K π A) :
    P.MeromorphicEntry R K π (fun z => (B z).comp (A z)) := by
  obtain ⟨d, hd, ⟨s, hs⟩, h₁⟩ := hA
  obtain ⟨e, he, ⟨t, ht⟩, h₂⟩ := hB
  refine ⟨fun z => e z * d z, he.mul hd, ?_, ?_⟩
  · have hu : ∀ᶠ z in 𝓝[≠] s, e z ≠ 0 := by
      by_contra hn
      have hf : ∃ᶠ z in 𝓝[≠] s, e z = 0 := hn
      exact ht (congrFun (he.eq_of_frequently_eq (g := fun _ => (0 : ℂ)) analyticOnNhd_const hf) t)
    obtain ⟨z, hz, hw⟩ := (hu.and (((hd s trivial).continuousAt.eventually_ne hs).filter_mono
      nhdsWithin_le_nhds)).exists
    exact ⟨z, mul_ne_zero hz hw⟩
  intro f hf
  obtain ⟨n, a, g, ha, hg, hA⟩ := h₁ f hf
  choose m b v hb hv hB using fun i => h₂ (g i) (hg i)
  let I := Σ i : Fin n, Fin (m i)
  let u : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let c (j : I) (z : ℂ) := a j.1 z * b j.1 j.2 z
  let w (j : I) := v j.1 j.2
  refine ⟨_, fun i => c (u i), fun i => w (u i),
    fun i => (ha _).mul (hb _ _), fun i => hv _ _, ?_⟩
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := mul_ne_zero_iff.mp hz
  change (e z * d z) • B z (A z (f z)) = ∑ i, c (u i) z • w (u i) z
  rw [u.sum_comp (fun j => c j z • w j z), Fintype.sum_sigma,
    mul_smul, ← map_smul, hA z hz₂, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_comm, hB i z hz₁, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

theorem onDense
    {A B : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    (hA : P.MeromorphicEntry Q K π A) (hB : P.MeromorphicEntry Q K π B)
    (X : P.FlatPicture K π) (Y : Q.FlatPicture K π)
    {s : ℂ} (h : ∃ᶠ z in 𝓝[≠] s, ∀ f, A z f = B z f) :
    OnDense (fun z => ∀ f, A z f = B z f) := by
  have hh : ∃ᶠ z in 𝓝[≠] s, A z = B z := h.mono fun z hz =>
    Representation.IntertwiningMap.ext (LinearMap.ext hz)
  apply OnDense.of_punctured
  intro q
  filter_upwards [hA.eq_of_overlap hB X.extensions Y.iwasawa hh q] with z hz
  rw [hz]
  exact fun _ => rfl

end LeviParabolic.MeromorphicEntry

namespace SameLeviFamily

/-- The two directions of each split and the diagonal may all have
different sets of convergence and different accumulation points. -/
structure AccumulatingProducts (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (π : ℂ → Representation ℂ M V) (J : ∀ z, SameLeviFamily M (π z)) : Prop where
  distance : ChamberDistance S d
  diagonal : ∀ P ∈ S, ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s, ∀ f, J z P P f = f
  split : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, d P Q = 1 → d P R = d Q R + 1 →
    (∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s, ∀ f, J z P R f = J z Q R (J z P Q f)) ∧
    (∃ t : ℂ, ∃ᶠ z in 𝓝[≠] t, ∀ f, J z R P f = J z Q P (J z R Q f))

theorem AccumulatingProducts.toGalleryProducts {S : Set (LeviParabolic M)}
    {d : LeviParabolic M → LeviParabolic M → ℕ} {J : ∀ z, SameLeviFamily M (π z)}
    (a : AccumulatingProducts S d π J) (X : ∀ P ∈ S, P.FlatPicture K π)
    (hJ : SameLeviFamily.MeromorphicOn K S π J) : GalleryProducts S d π J where
  distance := a.distance
  diagonal P hp := by
    obtain ⟨s, hs⟩ := a.diagonal P hp
    exact (LeviParabolic.MeromorphicEntry.onDense (hJ P hp P hp)
      (LeviParabolic.MeromorphicEntry.identity P K π) (X P hp) (X P hp) (s := s) hs)
  split P hp Q hq R hr h₁ h₂ := by
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := a.split P hp Q hq R hr h₁ h₂
    exact ⟨LeviParabolic.MeromorphicEntry.onDense (hJ P hp R hr)
      (LeviParabolic.MeromorphicEntry.comp (hJ Q hq R hr) (hJ P hp Q hq))
      (X P hp) (X R hr) (s := s) hs,
      LeviParabolic.MeromorphicEntry.onDense (hJ R hr P hp)
        (LeviParabolic.MeromorphicEntry.comp (hJ Q hq P hp) (hJ R hr Q hq))
        (X R hr) (X P hp) (s := t) ht⟩

end SameLeviFamily
end Langlands.Endoscopy.GenericIntertwining
