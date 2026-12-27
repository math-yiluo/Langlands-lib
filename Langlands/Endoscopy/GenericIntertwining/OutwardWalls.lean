import Langlands.Endoscopy.GenericIntertwining.AdjacentFrame
import Langlands.Endoscopy.GenericIntertwining.CenteredDecomposition
import Langlands.Representation.Smooth.Schur.Proof

/-! # Testing one direction of each adjacent wall -/

noncomputable section
open Filter Topology
open scoped ComplexConjugate Classical InnerProductSpace
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne ConductorExponent
open Langlands.Endoscopy.LocalFactor
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization CompactTesting
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily
universe u v

theorem ArthurNormalization.ReflectedPair.symm {p : ℕ} [Fact p.Prime]
    {F : PadicField.{u} p} {E : Extension F} {C : Conventions.{u,v} F E}
    {A B : Pair.{u,v} F E} {ha : A.toFiniteRepresentation.IsContinuous}
    {hb : B.toFiniteRepresentation.IsContinuous} (h : ReflectedPair C A B ha hb) :
    ReflectedPair C B A hb ha where
  euler s := by simpa only [starRingEnd_self_apply] using (h.euler (conj s)).symm
  epsilon s := by simpa only [starRingEnd_self_apply] using (h.epsilon (conj s)).symm

section Schur
variable {G : Type*} [Group G] [TopologicalSpace G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- A single nonvanishing coefficient detects both orders of the composition.
The intertwiner and the prescribed scalar may vanish. -/
theorem compositions_of_coefficient (A : ρ.IntertwiningMap σ) (B : σ.IntertwiningMap ρ)
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (hj : σ.IsIrreducible)
    {c : ℂ} {x : V} {l : Module.Dual ℂ V} (hn : l x ≠ 0)
    (h : l (B (A x)) = c * l x) :
    (∀ v, B (A v) = c • v) ∧ (∀ w, A (B w) = c • w) := by
  obtain ⟨r, hr, _⟩ := admissibleSchur_scalarEndomorphism ρ ha hi (B.comp A)
  have he (v : V) : B (A v) = r • v := congrArg (fun T : ρ.IntertwiningMap ρ => T v) hr
  rw [he, map_smul, smul_eq_mul] at h
  obtain rfl := mul_right_cancel₀ hn h
  refine ⟨he, fun w => ?_⟩
  let := hj
  rcases Representation.IsIrreducible.surjective_or_eq_zero A with hs | hz
  · obtain ⟨v, rfl⟩ := hs w
    rw [he, map_smul]
  · have hx := congrArg l (he x)
    rw [hz, map_smul, smul_eq_mul] at hx
    change l (B 0) = r * l x at hx
    rw [map_zero, map_zero] at hx
    have hr₀ := (mul_eq_zero.mp hx.symm).resolve_right hn
    rw [hr₀, zero_smul, hz]
    rfl

end Schur

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem SameLeviFamily.GalleryProducts.pairing_reverse {M K : Subgroup G}
    {S : Set (LeviParabolic M)} {π : ℂ → Representation ℂ M V}
    {J : ∀ z, SameLeviFamily M (π z)} {X : ∀ Q ∈ S, Q.FlatPicture K π}
    {B : LeviParabolic M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]
    {e : ∀ Q ∈ S, Q.toParabolic.sections (π 0) →ₗ[ℂ] B Q}
    {Q R : LeviParabolic M} {hQ : Q ∈ S} {hR : R ∈ S} {s : ℂ}
    (h : ∃ᶠ z in 𝓝[≠] s, GalleryProducts.Pairing X e J Q hQ R hR z) :
    ∃ᶠ z in 𝓝[≠] (-conj s), GalleryProducts.Pairing X e J R hR Q hQ z := by
  have ht : Tendsto (fun z : ℂ => -conj z) (𝓝[≠] s) (𝓝[≠] (-conj s)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun z : ℂ => -conj z) := by fun_prop
    refine ⟨(hc.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun he => hz ((starRingEnd ℂ).injective (neg_injective he))
  apply ht.frequently
  refine h.mono fun z hz y x => ?_
  simpa only [inner_conj_symm, map_neg, neg_neg, starRingEnd_self_apply] using
    congrArg conj (hz x y).symm

namespace PairAssembly.WeylWeights

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {D P : Parabolic G} {w : Lift D P} {x : PairAssembly.{u,v} F (ConductorExponent.base F) m}
    {d : Direction m} {l : List (Root m)} {k : Type*} [Field k]
    {ι : Type*} [Fintype ι] {η : Type*} {W : x.WeylWeights w d l k ι η}

/-- Orient adjacent pairs by increasing distance from the original parabolic.
The tested section and the functional may vary with the parameter. -/
structure OutwardTests (W : x.WeylWeights w d l k ι η) (π : ℂ → Representation ℂ D.M V)
    (J : ∀ z, SameLeviFamily D.M (π z)) : Prop where
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  products : GalleryProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) π J
  centered : ∀ β ∈ positiveWeights W.L, Nonempty (CenteredDecomposition (W.pair β)) ∧
    Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β)))
  coefficient : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    OnDense (fun z => IsAdmissible (Q.toParabolic.ind (π z)) ∧
      (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible ∧
      ∃ (f : Q.toParabolic.sections (π z)) (u : Module.Dual ℂ (Q.toParabolic.sections (π z))),
        u f ≠ 0 ∧ u (J z R Q (J z Q R f)) = W.wallProduct Q R z * u f)

namespace OutwardTests
variable {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}

theorem toWallTests (a : W.OutwardTests π J) : W.WallTests π J where
  chambers := a.chambers
  products := a.products
  reflected Q hQ R _ _ β hβ := by
    have hp := (framed_membership w W.source W.target).1
    by_cases hb : β ∈ positiveWeights W.L
    · obtain ⟨⟨b⟩, ⟨i⟩⟩ := a.centered β hb
      exact ReflectedPair.of_centered _ _ i b
    have hop := W.opposite_of_signed (Q := Q) (R := D.toLevi) (a.chambers Q hQ) (a.chambers _ hp)
    have hn : β ∉ nilradicalWeights W.frame W.L D.P := W.source_weights.symm ▸ hb
    have hu := (Finset.mem_sdiff.mp ((hop β).mp
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hβ).1, hn⟩))).1
    change -β ∈ nilradicalWeights W.frame W.L D.P at hu
    rw [W.source_weights] at hu
    obtain ⟨⟨b⟩, ⟨i⟩⟩ := a.centered (-β) hu
    rw [neg_neg] at i
    exact (ReflectedPair.of_centered _ _ i b).symm
  adjacent Q hQ R hR hqr := by
    have hp := (framed_membership w W.source W.target).1
    rcases a.products.distance.adjacent _ hp Q hQ R hR hqr with h | h
    · apply (a.coefficient Q hQ R hR hqr h).mono
      rintro z ⟨ha, hi, hj, f, u, hn, he⟩
      exact (compositions_of_coefficient (J z Q R) (J z R Q) ha hi hj hn he).1
    · have hrq := (a.products.distance.symm Q hQ R hR).symm.trans hqr
      apply (a.coefficient R hR Q hQ hrq h).mono
      rintro z ⟨ha, hi, hj, f, u, hn, he⟩
      have hop := W.opposite_of_signed (Q := Q) (R := R) (a.chambers Q hQ) (a.chambers R hR)
      have hor := W.opposite_of_signed (Q := R) (R := Q) (a.chambers R hR) (a.chambers Q hQ)
      have hs : W.wallProduct Q R z = W.wallProduct R Q z := by
        unfold wallProduct
        rw [← W.paired_product hQ hR hop, ← W.paired_product hR hQ hor, mul_comm]
      rw [hs]
      exact (compositions_of_coefficient (J z R Q) (J z Q R) ha hi hj hn he).2

/-- Reflected adjunction also needs only the outward orientation. -/
def toReflectedLine {π₀ : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)}
    {q : ℝ} {K : Subgroup G} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (a : W.OutwardTests (W.twists π₀ A q) T) (hd : ∀ i, conj (W.direction i) = W.direction i)
    (height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π₀ A q) T)
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]
    (e : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.toParabolic.sections (W.twists π₀ A q 0) →ₗ[ℂ] B Q)
    (hi : ∀ Q hQ, Function.Injective (e Q hQ))
    (ha : ∀ Q hQ R hR, chamberDistance W.std D.M Q R = 1 →
      chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
      ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s,
        GalleryProducts.Pairing (fun P hP => (height P hP).picture π₀ q W.twist) e T Q hQ R hR z) :
    W.ReflectedLine K π₀ A q T B := by
  refine a.toWallTests.toReflectedLine hd height hm e hi ?_
  intro Q hQ R hR hqr
  have hp := (framed_membership w W.source W.target).1
  rcases a.products.distance.adjacent _ hp Q hQ R hR hqr with h | h
  · exact ha Q hQ R hR hqr h
  · obtain ⟨s, hs⟩ := ha R hR Q hQ ((a.products.distance.symm Q hQ R hR).symm.trans hqr) h
    exact ⟨-conj s, GalleryProducts.pairing_reverse hs⟩

end OutwardTests
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
