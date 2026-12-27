import Langlands.Endoscopy.GenericIntertwining.OppositeCoefficients
import Langlands.Endoscopy.GenericIntertwining.SignedSteps

/-! # Local coefficient relations along signed galleries -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.CommonClosure Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily
universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M K : Subgroup G} {P Q R : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {m : ℕ} {σ : SignedPermutation m} {l : List (Root m)}

namespace SameLeviFamily

/-- A minimal gallery with the same intermediate tests for successive
entries. Each comparison has its own connected continuation domain. -/
inductive CoefficientGallery (S : Set (LeviParabolic M)) (δ : LeviParabolic M → LeviParabolic M → ℕ)
    (K : Subgroup G) (π : ℂ → Representation ℂ M V) (J : ∀ z, SameLeviFamily M (π z))
    (c : Root m → ℂ → ℂ) (P : LeviParabolic M)
    (u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))) :
    ∀ R : LeviParabolic M, SignedPermutation m → List (Root m) →
      (∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))) → Prop where
  | nil (hp : P ∈ S) : CoefficientGallery S δ K π J c P u P (initial m) [] u
  | snoc {Q R : LeviParabolic M} {s t : SignedPermutation m} {r : Root m} {l : List (Root m)}
      {v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
      {w : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))} {U : Set ℂ}
      (path : CoefficientGallery S δ K π J c P u Q s l v)
      (move : MaximalMove s t r) (hr : R ∈ S) (adj : δ Q R = 1) (add : δ P R = δ P Q + 1)
      (hu : U ∈ 𝓝 (0 : ℂ))
      (step : Q.CoefficientRelation R K π (fun z => J z Q R) v w (c r) U) :
      CoefficientGallery S δ K π J c P u R t (l ++ [r]) w

namespace CoefficientGallery
variable {S : Set (LeviParabolic M)} {δ : LeviParabolic M → LeviParabolic M → ℕ}
    {J : ∀ z, SameLeviFamily M (π z)} {c : Root m → ℂ → ℂ}
    {u : ∀ z, Module.Dual ℂ (P.toParabolic.sections (π z))}
    {w : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}

theorem reduced (a : CoefficientGallery S δ K π J c P u R σ l w) : ReducedPath σ l := by
  induction a with
  | nil => exact .nil
  | snoc _ h _ _ _ _ _ ih => exact .snoc ih h

theorem endpoints (a : CoefficientGallery S δ K π J c P u R σ l w) : P ∈ S ∧ R ∈ S := by
  induction a with
  | nil hp => exact ⟨hp, hp⟩
  | snoc _ _ hr _ _ _ _ ih => exact ⟨ih.1, hr⟩

/-- The entire path equation holds on one punctured neighborhood,
uniformly on all sections of the original induction. -/
theorem near (a : CoefficientGallery S δ K π J c P u R σ l w)
    (g : GalleryProducts S δ π J) (X : ∀ Q ∈ S, Q.FlatPicture K π)
    (hm : SameLeviFamily.MeromorphicOn K S π J) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, (l.map (fun r => c r z)).prod * w z (J z P R f) = u z f := by
  induction a with
  | nil hp =>
    have hd : ∃ᶠ z in 𝓝[≠] (0 : ℂ), J z P P = Representation.IntertwiningMap.id _ :=
      (g.diagonal P hp).frequent.mono fun _ h => Representation.IntertwiningMap.ext (LinearMap.ext h)
    filter_upwards [LeviParabolic.MeromorphicEntry.eq_of_overlap (hm P hp P hp)
      (LeviParabolic.MeromorphicEntry.identity P K π) (X P hp).extensions (X P hp).iwasawa hd 0]
      with z hz
    intro f
    simp [hz]
  | @snoc Q R s t r l v w U path _ hr adj add hu step ih =>
    obtain ⟨hp, hq⟩ := path.endpoints
    have d := g.distance
    have hrq := (d.symm Q hq R hr).symm.trans adj
    have hrp : δ R P = δ Q P + 1 := by rw [d.symm R hr P hp, d.symm Q hq P hp, add]
    have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), J z P R = (J z Q R).comp (J z P Q) :=
      (g.split R hr Q hq P hp hrq hrp).2.frequent.mono fun _ h =>
        Representation.IntertwiningMap.ext (LinearMap.ext h)
    have ht := LeviParabolic.MeromorphicEntry.eq_of_overlap (hm P hp R hr)
      (LeviParabolic.MeromorphicEntry.comp (hm Q hq R hr) (hm P hp Q hq))
      (X P hp).extensions (X R hr).iwasawa he 0
    filter_upwards [ih, ht, step.uniform (hm Q hq R hr) (X Q hq).extensions hu] with z h₁ h₂ h₃
    intro f
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, h₂,
      Representation.IntertwiningMap.comp_apply, mul_assoc, h₃, h₁]

end CoefficientGallery
end SameLeviFamily

namespace PairAssembly.WeylWeights.ReflectedLine
variable [MeasurableSpace G] {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {D D' : Parabolic G} {w : Lift D D'} {x : PairAssembly.{u,v} F E m}
    {d : Direction m} {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η}
    {π₀ : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

/-- The ordinary ambient equation from independent unnormalized maximal
comparisons, with the grade comparison only on the germ at zero. -/
theorem ordinary_of_gallery (b : W.ReflectedLine K π₀ A q T B)
    (y : w.JacquetLine K (W.twists π₀ A q)) (hw : w.rep ∈ K) (h : x.Transport σ)
    {g : Root m → List ShahidiGrade} (hg : x.MatchesGrades d l g 0)
    (products : GalleryProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (path : CoefficientGallery (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      K (W.twists π₀ A q) T (fun r z => (x.line d r).shahidi x.lam (g r) (slope d r) z)
      D.toLevi (fun z => (y.Ω z).val) w.pullback σ l y.pulledTarget) :
    w.WhittakerEquation (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨hl, he⟩ := path.reduced.enumerates
  have hp := path.near products (fun Q hQ => (b.height Q hQ).picture π₀ q W.twist) b.meromorphic
  refine b.ordinary y hw h hl he y.source.zero ((hp.and hg.coefficients).frequently.mono ?_)
  rintro z ⟨hz, ht⟩ f
  rw [← ht]
  let L := (w.transports_pullback.conjugator.left (W.twists π₀ A q z)).toIntertwiningMap.toLinearMap
  change (x.coefficients d g l z).prod *
    (y.Ωw z).val ((1 : ℂ) • L (T z D.toLevi w.pullback f)) = _
  rw [one_smul]
  exact hz f

/-- The original self-lift and its normalizer are retained. The source
of the gallery is the residual Jacquet functional pulled back by `L(ε)`. -/
theorem exceptional_of_gallery {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (b : W.ReflectedLine K π₀ A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π₀ A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K) (h : x.Transport σ)
    {g : Root m → List ShahidiGrade} (hg : x.MatchesGrades d l g 0)
    (products : GalleryProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (path : let hp := (framed_membership w₀ W.source W.target).1
            let hi := ((b.height _ hp).picture π₀ q W.twist).iwasawa
            let Y := ε.jacquetBack w₀ y hε hi
            CoefficientGallery (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
              K (W.twists π₀ A q) T (fun r z => (x.line d r).shahidi x.lam (g r) (slope d r) z)
              D.toLevi (fun z => (Y.Ω z).val) w₀.pullback σ l Y.pulledTarget) :
    w₀.ExceptionalEquation ε (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π₀ A q 0) (y.Ωw 0)) := by
  have hp := (framed_membership w₀ W.source W.target).1
  have hi := ((b.height _ hp).picture π₀ q W.twist).iwasawa
  exact ε.jacquetBack_equation w₀ y hε hi _
    (b.ordinary_of_gallery (ε.jacquetBack w₀ y hε hi) hw h hg products path)

end PairAssembly.WeylWeights.ReflectedLine
end Langlands.Endoscopy.GenericIntertwining
