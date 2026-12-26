import Langlands.Endoscopy.GenericIntertwining.GalleryAdjunction
import Langlands.Endoscopy.GenericIntertwining.RegularFrame
import Langlands.Endoscopy.GenericIntertwining.SignedChambers

/-! # Reducing the analytic tests of a classical frame to adjacent pairs -/

noncomputable section
open Filter Topology
open scoped ComplexConjugate Classical
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization CompactTesting

section Geometry

variable {G : Type*} [Group G] [TopologicalSpace G] {η : Type*}
    {std : η → Parabolic G} {M : Subgroup G} {P Q R : LeviParabolic M}

/-- If a separating set were infinite, its natural cardinal would be zero,
forcing equal chambers and hence the empty separating set. -/
theorem separatingLevis_finite (c : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
    (hP : P ∈ parabolicsWithLevi std M) (hR : R ∈ parabolicsWithLevi std M) :
    (separatingLevis std M P R).Finite := by
  by_contra hi
  have hz := Set.Infinite.ncard hi
  have he := c.eq_of_eq_zero P hP R hR hz
  subst R
  exact hi (Set.finite_empty.subset fun _ h => h.2 rfl)

private theorem first_subset (c : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
    (hQ : Q ∈ parabolicsWithLevi std M) (hR : R ∈ parabolicsWithLevi std M)
    (h₁ : chamberDistance std M P Q = 1)
    (h₂ : chamberDistance std M P R = chamberDistance std M Q R + 1) :
    separatingLevis std M P Q ⊆ separatingLevis std M P R := by
  change (separatingLevis std M P Q).ncard = 1 at h₁
  obtain ⟨L, hL⟩ := Set.ncard_eq_one.mp h₁
  intro T ht
  by_contra hn
  have hsub : separatingLevis std M P R ⊆ separatingLevis std M Q R := by
    intro U hu
    refine ⟨hu.1, fun he => ?_⟩
    have hU : U ∈ separatingLevis std M P Q := ⟨hu.1, fun hh => hu.2 (hh.trans he)⟩
    have e : T = U := (Set.mem_singleton_iff.mp (hL ▸ ht : T ∈ ({L} : Set (Subgroup G)))).trans
      (Set.mem_singleton_iff.mp (hL ▸ hU : U ∈ ({L} : Set (Subgroup G)))).symm
    exact hn (e.symm ▸ hu)
  have hle : chamberDistance std M P R ≤ chamberDistance std M Q R :=
    Set.ncard_le_ncard hsub (separatingLevis_finite c hQ hR)
  exact (Nat.not_succ_le_self _) (h₂ ▸ hle)

variable {kind : Kind} {n : ℕ} {k : Type*} [Field k] {U : Frame kind n k G} {L : Levi kind n}

/-- Detect one weight by using the function which is zero there and one
elsewhere in the product identity of `WeightPartition`. -/
theorem ArthurNormalization.WeightPartition.mem_iff
    (h : WeightPartition std M U L) (hP : P ∈ parabolicsWithLevi std M)
    (hR : R ∈ parabolicsWithLevi std M) (hf : (separatingLevis std M P R).Finite) (β : Weight n) :
    β ∈ nilradicalWeights U L P.P \ nilradicalWeights U L R.P ↔
      ∃ T ∈ separatingLevis std M P R, β ∈ leviWeights U L T (P.P ⊓ T) := by
  let f (γ : Weight n) := if γ = β then (0 : ℂ) else 1
  have test (A : Finset (Weight n)) : (∏ γ ∈ A, f γ) = 0 ↔ β ∈ A := by
    simp [f]
  have he := h f P hP R hR
  rw [finprod_mem_eq_finite_toFinset_prod _ hf] at he
  rw [← test, ← he, Finset.prod_eq_zero_iff]
  simp only [hf.mem_toFinset, test]

theorem ArthurNormalization.WeightPartition.between (h : WeightPartition std M U L)
    (c : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
    (hP : P ∈ parabolicsWithLevi std M) (hQ : Q ∈ parabolicsWithLevi std M)
    (hR : R ∈ parabolicsWithLevi std M) (h₁ : chamberDistance std M P Q = 1)
    (h₂ : chamberDistance std M P R = chamberDistance std M Q R + 1) :
    nilradicalWeights U L P.P ∩ nilradicalWeights U L R.P ⊆ nilradicalWeights U L Q.P := by
  intro β hβ
  obtain ⟨hp, hr⟩ := Finset.mem_inter.mp hβ
  by_contra hq
  obtain ⟨T, ht, hw⟩ := (h.mem_iff hP hQ (separatingLevis_finite c hP hQ) β).mp
    (Finset.mem_sdiff.mpr ⟨hp, hq⟩)
  have he := (h.mem_iff hP hR (separatingLevis_finite c hP hR) β).mpr
    ⟨T, first_subset c hQ hR h₁ h₂ ht, hw⟩
  exact (Finset.mem_sdiff.mp he).2 hr

end Geometry

namespace PairAssembly.WeylWeights

open Langlands.LocalFactor.CommonClosure InversionProduct SignedPermutation ClassicalTable
open SameLeviFamily
universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {D P : Parabolic G} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {w : Lift D P} {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η}

/-- The expected scalar for one unnormalized opposite composition,
expressed on the forward set of separating weights. -/
def wallProduct (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M) (z : ℂ) : ℂ :=
  ∏ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
    rankOneFactor W.constants.conventions (W.pair (-β)) (W.cont (-β))
      (-blockExponent W.wt β (W.twist z)) *
    rankOneFactor W.constants.conventions (W.pair β) (W.cont β) (blockExponent W.wt β (W.twist z))

/-- Global geometric and additive data together with opposite products
and reflected scalar comparisons only for neighboring chambers. -/
structure WallTests (W : x.WeylWeights w d l k ι η) (π : ℂ → Representation ℂ D.M V)
    (J : ∀ z, SameLeviFamily D.M (π z)) : Prop where
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  products : GalleryProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) π J
  adjacent : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 → OnDense (fun z => ∀ f, J z R Q (J z Q R f) =
      W.wallProduct Q R z • f)
  reflected : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      ReflectedPair W.constants.conventions (W.pair β) (W.pair (-β)) (W.cont β) (W.cont (-β))

namespace WallTests

variable {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}

theorem plancherel (a : W.WallTests π J) :
    PlancherelOn (parabolicsWithLevi W.std D.M) π J W.normalizer := by
  apply a.products.plancherel
  · intro Q hQ z
    unfold normalizer
    rw [normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hQ, Finset.sdiff_self, Finset.prod_empty]
  · intro Q hQ R hR T hT h₁ h₂ z
    have hb := W.partition.between a.products.distance hQ hR hT h₁ h₂
    have u := a.chambers Q hQ
    have v := a.chambers R hR
    have t := a.chambers T hT
    rw [W.normalizer_between hQ hR hT u v t hb z,
      W.normalizer_between hT hR hQ t v u (by rw [Finset.inter_comm]; exact hb) z]
    ring
  · intro Q hQ R hR hd
    have h := W.opposite_of_signed (Q := Q) (R := R) (a.chambers Q hQ) (a.chambers R hR)
    exact (a.adjacent Q hQ R hR hd).mono fun z hz f => by rw [W.paired_product hQ hR h z]; exact hz f

theorem pairs (a : W.WallTests π J) (Q : LeviParabolic D.M) (hQ : Q ∈ parabolicsWithLevi W.std D.M)
    (R : LeviParabolic D.M) (hR : R ∈ parabolicsWithLevi W.std D.M)
    (β : Weight W.n) (hβ : β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P) :
    ReflectedPair W.constants.conventions (W.pair β) (W.pair (-β)) (W.cont β) (W.cont (-β)) := by
  generalize hn : chamberDistance W.std D.M Q R = n
  induction n generalizing Q with
  | zero =>
    obtain rfl := a.products.distance.eq_of_eq_zero Q hQ R hR hn
    simp at hβ
  | succ k ih =>
    obtain ⟨T, hT, hqt, htr⟩ := a.products.distance.exists_adjacent Q hQ R hR k hn
    obtain ⟨hp, hr⟩ := Finset.mem_sdiff.mp hβ
    by_cases ht : β ∈ nilradicalWeights W.frame W.L T.P
    · exact ih T hT (Finset.mem_sdiff.mpr ⟨ht, hr⟩) htr
    · exact a.reflected Q hQ T hT hqt β (Finset.mem_sdiff.mpr ⟨hp, ht⟩)

/-- Build the input to both Whittaker specializations from the adjacent
analytic tests of the unnormalized frame. -/
def toReflectedLine {π₀ : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)}
    {q : ℝ} {K : Subgroup G} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (a : W.WallTests (W.twists π₀ A q) T) (hd : ∀ i, conj (W.direction i) = W.direction i)
    (height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π₀ A q) T)
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]
    (e : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.toParabolic.sections (W.twists π₀ A q 0) →ₗ[ℂ] B Q)
    (hi : ∀ Q hQ, Function.Injective (e Q hQ))
    (ha : ∀ Q hQ R hR, chamberDistance W.std D.M Q R = 1 → ∃ s : ℂ, ∃ᶠ z in 𝓝[≠] s,
      GalleryProducts.Pairing (fun P hP => (height P hP).picture π₀ q W.twist) e T Q hQ R hR z) :
    W.ReflectedLine K π₀ A q T B where
  real := hd
  opposite Q hQ R hR := W.opposite_of_signed (a.chambers Q hQ) (a.chambers R hR)
  pairs := a.pairs
  height := height
  meromorphic := hm
  plancherel := a.plancherel
  embed := e
  injective := hi
  adjunction Q hQ R hR := ⟨0, (a.products.reflected
    (fun P hP => (height P hP).picture π₀ q W.twist) e hm ha Q hQ R hR).frequently⟩

end WallTests
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
