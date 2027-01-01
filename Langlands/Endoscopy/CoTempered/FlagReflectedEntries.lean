import Langlands.Endoscopy.CoTempered.FlagProductChart
import Langlands.Endoscopy.GenericIntertwining.ReflectedBlockPairs

/-! # Transfer of reflected integral tests to a common family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Aubert.General Plancherel Plancherel.StandardIntertwining MeasureTheory
open scoped ComplexConjugate

universe g r
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k

/-- The two twists paired by the compact inner product have parameters `s`
and `-conj s`. -/
def reflectedParameters (b : ℕ+) (k : ℕ) : Parameters b k ≃ₜ Parameters b k where
  toFun s i := -conj (s i)
  invFun s i := -conj (s i)
  left_inv := by intro x; ext i; simp
  right_inv := by intro x; ext i; simp
  continuous_toFun := continuous_pi fun i => (Complex.continuous_conj.comp (continuous_apply i)).neg
  continuous_invFun := continuous_pi fun i => (Complex.continuous_conj.comp (continuous_apply i)).neg

local notation "ρ₀" => reflectedParameters b k

theorem OffZeros.denseOpen {P : Λ → Prop} (h : OffZeros P) :
    ∃ U : Set Λ, IsOpen U ∧ Dense U ∧ ∀ z ∈ U, P z := by
  obtain ⟨d,hd,hn,he⟩ := h
  obtain ⟨ho,hD⟩ := isOpen_dense_ne_zero hd hn hd hn
  exact ⟨_,ho,hD,fun z hz => he z hz.1⟩

private theorem shrink {A B : Λ → Prop} (a : OffZeros A) (b' : OffZeros B)
    (f : Λ ≃ₜ Λ) {U : Set Λ} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V : Set Λ, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, z ∈ U ∧ A z ∧ B (f z) := by
  obtain ⟨X,hx,dx,ax⟩ := a.denseOpen
  obtain ⟨Y,hy,dy,by'⟩ := b'.denseOpen
  obtain ⟨x,ux,h⟩ := dense_iff_inter_open.mp dx U ho hu
  obtain ⟨_,⟨z,hz,rfl⟩,y⟩ := dense_iff_inter_open.mp dy (f '' (U ∩ X))
    (f.isOpenMap _ (ho.inter hx)) ⟨f x,x,⟨ux,h⟩,rfl⟩
  exact ⟨(U ∩ X) ∩ (f ⁻¹' Y),(ho.inter hx).inter (hy.preimage f.continuous),⟨z,hz,y⟩,
    fun t ht => ⟨ht.1.1,ax t ht.1.2,by' _ ht.2⟩⟩

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {S : Set (LeviParabolic M)} {P Q : LeviParabolic M}
  {σ : Parameters b k → Representation ℂ M V}
  {R : Parameters b k → LeviParabolic M → LeviParabolic M → ℂ}
attribute [local instance] pairMeasurable FlagLiftProducts.pairBorel
variable {ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1)}

/-- Two meromorphic entries for an ordered wall. The integral test uses
reflected arguments. The scalar product test uses equal arguments on a
possibly different open set. -/
structure WallEntry (K : Subgroup G) (P Q : LeviParabolic M)
    (σ : Λ → Representation ℂ M V)
    (ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1))
    (R : Λ → LeviParabolic M → LeviParabolic M → ℂ) where
  forward : ∀ z, (P.toParabolic.ind (σ z)).IntertwiningMap (Q.toParabolic.ind (σ z))
  backward : ∀ z, (Q.toParabolic.ind (σ z)).IntertwiningMap (P.toParabolic.ind (σ z))
  mer : MeromorphicPair K P Q σ forward
  reverse : MeromorphicPair K Q P σ backward
  reflected : ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
    P.Realizes Q (σ z) (ν P Q) (forward z) ∧
    Q.Realizes P (σ (ρ₀ z)) (ν Q P) (backward (ρ₀ z)) ∧
    PairedIntegrals K P Q (σ z) (σ (ρ₀ z)) (forward z) (backward (ρ₀ z))
  product : ∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
    ∀ x, backward z (forward z x) = (R z Q P * R z P Q) • x

namespace WallEntry
variable (T : WallEntry K P Q σ ν R)
  (D : Valuations M b k) (π : Representation ℂ M V) (ht : σ = unramifiedTwist π D.H D.q)
  (hs : IsSmooth π) (hc : IsClosed (M : Set G))
  (H : ∀ U ∈ S, U.HeightData K D.H) (hp : P ∈ S) (hq : Q ∈ S)
  {J : ∀ z, SameLeviFamily M (σ z)} (mer : SameLeviFamily.MeromorphicOn K S σ J)
  (integral : SameLeviFamily.RealizesOn S σ ν J)

include T ht hs hc H hp hq mer integral in
/-- Transfer both tests without any intersection assumption on the initial
integral regions of the common family. -/
theorem transfer :
    (∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
      PairedIntegrals K P Q (σ z) (σ (ρ₀ z)) (J z P Q) (J (ρ₀ z) Q P)) ∧
    (∃ U : Set Λ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
      ∀ x, J z Q P (J z P Q x) = (R z Q P * R z P Q) • x) := by
  obtain ⟨U,ho,hu,hU⟩ := T.reflected
  obtain ⟨V₁,o₁,v₁,h₁⟩ := integral P hp Q hq
  obtain ⟨V₂,o₂,v₂,h₂⟩ := integral Q hq P hp
  have a : OffZeros (fun z => J z P Q = T.forward z) :=
    MeromorphicPair.agree_twists (P := P) (Q := Q) (I := fun z => J z P Q) (J := T.forward)
      (μ := ν P Q) D π ht hs hc (H P hp).isOpen (H P hp).iwasawa (H Q hq).iwasawa
      (H P hp).trivial (mer P hp Q hq) T.mer o₁ v₁ ho hu h₁ (fun z hz => (hU z hz).1)
  have a' : OffZeros (fun z => J z Q P = T.backward z) := by
    refine MeromorphicPair.agree_twists (P := Q) (Q := P) (I := fun z => J z Q P) (J := T.backward)
      (μ := ν Q P) D π ht hs hc (H Q hq).isOpen (H Q hq).iwasawa (H P hp).iwasawa
      (H Q hq).trivial (mer Q hq P hp) T.reverse o₂ v₂ ((ρ₀).isOpenMap _ ho) (hu.image _) h₂ ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (hU z hz).2.1
  constructor
  · obtain ⟨W,ow,hw,r⟩ := shrink a a' ρ₀ ho hu
    refine ⟨W,ow,hw,?_⟩
    intro z hz
    obtain ⟨h,e,e'⟩ := r z hz
    rw [e,e']
    exact (hU z h).2.2
  · obtain ⟨U',o',h',t⟩ := T.product
    obtain ⟨W,ow,hw,r⟩ := shrink a a' (Homeomorph.refl _) o' h'
    refine ⟨W,ow,hw,?_⟩
    intro z hz
    obtain ⟨h,e,e'⟩ := r z hz
    change J z Q P = T.backward z at e'
    rw [e,e']
    exact t z h

end WallEntry
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
