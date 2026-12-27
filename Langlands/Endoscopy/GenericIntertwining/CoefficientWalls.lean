import Langlands.Endoscopy.GenericIntertwining.WallGamma
import Langlands.Endoscopy.GenericIntertwining.CoefficientGallery

/-! # Wall comparisons from accumulating local coefficient tests -/

noncomputable section
open Filter Topology
open scoped Classical ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne CommonClosureGammaAnalytic
open CommonClosureSpectral ConductorExponent
open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization CompactTesting
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {D P : Parabolic G} {w : Lift D P} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G}
    {π : ℂ → Representation ℂ D.M V} {J : ∀ z, SameLeviFamily D.M (π z)}
    {Q R : LeviParabolic D.M}

section General
variable {E : Extension F} {x : PairAssembly.{u,v} F E m} {W : x.WeylWeights w d l k ι η}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem wallGamma_meromorphic (W : x.WeylWeights w d l k ι η)
    (C : Conventions.{u,v} F E) (Q R : LeviParabolic D.M) (s : ℂ) :
    MeromorphicAt (W.wallGamma C Q R) s := by
  refine MeromorphicAt.fun_prod fun β _ => ?_
  have he : AnalyticAt ℂ (fun z => blockExponent W.wt β (W.twist z)) s :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact (gammaExpression_meromorphicAt F C.e C.ε C.hε E C.ψ C.μ.val (W.pair β) (W.cont β) C.Φ _
    (commonClosureSpectralAnalytic F C.e C.ε C.hε E C.ψ C.μ.val _ _)).comp_analyticAt he

/-- The two coefficient equations share tests and use reciprocal scales.
Each flat input can have its own comparison locus in the indicated domain. -/
structure GammaTests (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z))
    (Q R : LeviParabolic D.M) where
  u : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))
  v : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))
  scale : ℂˣ
  S : Set ℂ
  T : Set ℂ
  left : S ∈ 𝓝 (0 : ℂ)
  right : T ∈ 𝓝 (0 : ℂ)
  connected : IsPreconnected S
  reverseConnected : IsPreconnected T
  source : ∀ t ∈ S ∪ T, Q.AnalyticTestAt K π u t
  target : ∀ t ∈ S ∪ T, R.AnalyticTestAt K π v t
  forward : ∀ f : ∀ z, Q.toParabolic.sections (π z), Q.Flat K π f →
    ∃ s ∈ S, ∃ᶠ z in 𝓝[≠] s, ((scale : ℂ) * W.wallGamma W.constants.conventions Q R z) *
      v z (J z Q R (f z)) = u z (f z)
  backward : ∀ f : ∀ z, R.toParabolic.sections (π z), R.Flat K π f →
    ∃ s ∈ T, ∃ᶠ z in 𝓝[≠] s, ((↑(scale⁻¹) : ℂ) * W.wallGamma W.constants.conventions.opposite R Q z) *
      u z (J z R Q (f z)) = v z (f z)
  nonzero : ∃ f, u 0 f ≠ 0
  generic : ∃ᶠ z in 𝓝[≠] (0 : ℂ), IsAdmissible (Q.toParabolic.ind (π z)) ∧
    (Q.toParabolic.ind (π z)).IsIrreducible ∧ (R.toParabolic.ind (π z)).IsIrreducible

def GammaTests.oppositeCoefficients (b : W.GammaTests K π J Q R) (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      blockExponent W.wt β W.direction ≠ 0 ∧
        Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β)))) :
    Q.OppositeCoefficients R K π (fun z => J z Q R) (fun z => J z R Q) (W.wallProduct Q R) where
  u := b.u
  v := b.v
  a z := (b.scale : ℂ) * W.wallGamma W.constants.conventions Q R z
  b z := (↑(b.scale⁻¹) : ℂ) * W.wallGamma W.constants.conventions.opposite R Q z
  S := b.S
  T := b.T
  left := b.left
  right := b.right
  forward := ⟨b.connected, fun t ht => b.source t (.inl ht), fun t ht => b.target t (.inl ht),
    fun t _ => analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ t), b.forward⟩
  backward := ⟨b.reverseConnected, fun t ht => b.target t (.inr ht), fun t ht => b.source t (.inr ht),
    fun t _ => analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ t), b.backward⟩
  nonzero := b.nonzero
  scalar := (W.wallGamma_product h hd b.scale).frequently
  generic := b.generic

theorem GammaTests.products (b : W.GammaTests K π J Q R)
    (hQ : Q ∈ parabolicsWithLevi W.std D.M) (hR : R ∈ parabolicsWithLevi W.std D.M)
    (h : W.OppositeWeights Q R)
    (hd : ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      blockExponent W.wt β W.direction ≠ 0 ∧
        Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))))
    (X : Q.FlatPicture K π) (Y : R.FlatPicture K π)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) π J) :
    OnDense (fun z => (∀ f, J z R Q (J z Q R f) = W.wallProduct Q R z • f) ∧
      (∀ g, J z Q R (J z R Q g) = W.wallProduct Q R z • g)) := by
  apply (b.oppositeCoefficients h hd).products X Y (hm Q hQ R hR) (hm R hR Q hQ)
  intro z _
  have he : W.wallProduct Q R = fun t => W.normalizer t R Q * W.normalizer t Q R :=
    funext fun t => (W.paired_product hQ hR h t).symm
  rw [he]
  exact (W.meromorphic_normalizer R hR Q hQ z).mul (W.meromorphic_normalizer Q hQ R hR z)

end General

variable {x : PairAssembly.{u,v} F (ConductorExponent.base F) m} {W : x.WeylWeights w d l k ι η}

/-- Positive weight input and one comparison per unoriented edge,
oriented by distance from the inducing parabolic. -/
structure CoefficientWalls (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z)) : Prop where
  chambers : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P
  overlaps : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) π J
  centered : ∀ β ∈ positiveWeights W.L, blockExponent W.wt β W.direction ≠ 0 ∧
    Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
    Nonempty (CenteredDecomposition (W.pair β))
  edge : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    chamberDistance W.std D.M Q R = 1 →
    chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1 →
    Nonempty (W.GammaTests K π J Q R)

namespace CoefficientWalls

theorem weight (a : W.CoefficientWalls K π J) (hQ : Q ∈ parabolicsWithLevi W.std D.M)
    (β : Weight W.n) (hβ : β ∈ nilradicalWeights W.frame W.L Q.P) :
    blockExponent W.wt β W.direction ≠ 0 ∧
      Nonempty (WeilDeligneRepresentation.Equiv (W.pair β).dual (W.pair (-β))) ∧
      ReflectedPair W.constants.conventions (W.pair β) (W.pair (-β)) (W.cont β) (W.cont (-β)) := by
  by_cases hb : β ∈ positiveWeights W.L
  · obtain ⟨hs, ⟨i⟩, ⟨b⟩⟩ := a.centered β hb
    exact ⟨hs, ⟨i⟩, ReflectedPair.of_centered _ _ i b⟩
  have hp := (framed_membership w W.source W.target).1
  have hop := W.opposite_of_signed (Q := Q) (R := D.toLevi) (a.chambers Q hQ) (a.chambers _ hp)
  have hn : β ∉ nilradicalWeights W.frame W.L D.P := W.source_weights.symm ▸ hb
  have hu := (Finset.mem_sdiff.mp ((hop β).mp (Finset.mem_sdiff.mpr ⟨hβ, hn⟩))).1
  change -β ∈ nilradicalWeights W.frame W.L D.P at hu
  rw [W.source_weights] at hu
  obtain ⟨hs, ⟨i⟩, ⟨b⟩⟩ := a.centered (-β) hu
  rw [neg_neg] at i
  simp only [blockExponent, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    ne_eq, neg_eq_zero] at hs
  exact ⟨hs, ⟨Conventions.oppositeDual i⟩, (ReflectedPair.of_centered _ _ i b).symm⟩

theorem toWallTests (a : W.CoefficientWalls K π J)
    (X : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.FlatPicture K π)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) π J) : W.WallTests π J where
  chambers := a.chambers
  products := a.overlaps.toGalleryProducts X hm
  reflected _ hQ _ _ _ β hb := (a.weight hQ β (Finset.mem_sdiff.mp hb).1).2.2
  adjacent Q hQ R hR hqr := by
    have hp := (framed_membership w W.source W.target).1
    have hop := W.opposite_of_signed (Q := Q) (R := R) (a.chambers Q hQ) (a.chambers R hR)
    rcases a.overlaps.distance.adjacent _ hp Q hQ R hR hqr with h | h
    · obtain ⟨b⟩ := a.edge Q hQ R hR hqr h
      refine (b.products hQ hR hop ?_ (X Q hQ) (X R hR) hm).mono fun z hz => hz.1
      intro β hb
      have he := a.weight hQ β (Finset.mem_sdiff.mp hb).1
      exact ⟨he.1, he.2.1⟩
    · have hor := W.opposite_of_signed (Q := R) (R := Q) (a.chambers R hR) (a.chambers Q hQ)
      obtain ⟨b⟩ := a.edge R hR Q hQ ((a.overlaps.distance.symm Q hQ R hR).symm.trans hqr) h
      refine (b.products hR hQ hor ?_ (X R hR) (X Q hQ) hm).mono ?_
      · intro β hb
        have he := a.weight hR β (Finset.mem_sdiff.mp hb).1
        exact ⟨he.1, he.2.1⟩
      · intro z hz f
        have hs : W.wallProduct Q R z = W.wallProduct R Q z := by
          unfold wallProduct
          rw [← W.paired_product hQ hR hop, ← W.paired_product hR hQ hor, mul_comm]
        rw [hs]
        exact hz.2 f

def toReflectedLine {π₀ : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)}
    {q : ℝ} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (a : W.CoefficientWalls K (W.twists π₀ A q) T) (hd : ∀ i, conj (W.direction i) = W.direction i)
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
  have b := a.toWallTests (fun P hP => (height P hP).picture π₀ q W.twist) hm
  refine b.toReflectedLine hd height hm e hi ?_
  intro Q hQ R hR hqr
  have hp := (framed_membership w W.source W.target).1
  rcases a.overlaps.distance.adjacent _ hp Q hQ R hR hqr with h | h
  · exact ha Q hQ R hR hqr h
  · obtain ⟨s, hs⟩ := ha R hR Q hQ ((a.overlaps.distance.symm Q hQ R hR).symm.trans hqr) h
    exact ⟨-conj s, GalleryProducts.pairing_reverse hs⟩

end CoefficientWalls
end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
