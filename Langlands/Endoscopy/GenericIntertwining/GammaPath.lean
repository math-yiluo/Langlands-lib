import Langlands.Endoscopy.GenericIntertwining.CoefficientWalls
import Langlands.Endoscopy.GenericIntertwining.WeightGamma

/-! # Common-Levi gamma comparisons along an outward gallery -/

noncomputable section
open Filter Topology
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights

open Langlands.LocalFactor.CommonClosure Aubert.General ArthurNormalization
open ClassicalTits ClassicalWeight InversionProduct SignedPermutation ClassicalTable SameLeviFamily

universe u v
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : Subgroup G} {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    {W : x.WeylWeights w d l k ι η} {π : ℂ → Representation ℂ D.M V}
    {J : ∀ z, SameLeviFamily D.M (π z)} {s : ℂ}

/-- Fields belong to the reduced roots. The gamma factors use all the
separating weights, irrespective of the number of reduced roots. -/
def scaledGamma (W : x.WeylWeights w d l k ι η) (Q R : LeviParabolic D.M)
    (a : List (RankOneFields (InversionField F E))) (z : ℂ) : ℂ :=
  ((a.map (RankOneFields.factor x.lam)).prod : ℂˣ).val⁻¹ *
    W.wallGamma W.constants.conventions Q R z

/-- A chain of accumulating coefficient comparisons with matching tests
at each intermediate parabolic. The point `s` lies inside each domain. -/
inductive GammaPath (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V) (J : ∀ z, SameLeviFamily D.M (π z))
    (s : ℂ) (u : ∀ z, Module.Dual ℂ (D.sections (π z))) :
    ∀ R : LeviParabolic D.M, List (RankOneFields (InversionField F E)) →
      (∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))) → Prop where
  | nil : GammaPath W K π J s u D.toLevi [] u
  | snoc {Q R : LeviParabolic D.M} {a b : List (RankOneFields (InversionField F E))}
      {v : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
      {t : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))} {U : Set ℂ}
      (path : GammaPath W K π J s u Q a v) (hr : R ∈ parabolicsWithLevi W.std D.M)
      (adj : chamberDistance W.std D.M Q R = 1)
      (add : chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1)
      (hu : U ∈ 𝓝 s) (step : Q.CoefficientRelation R K π (fun z => J z Q R) v t
        (W.scaledGamma Q R b) U) : GammaPath W K π J s u R (a ++ b) t

namespace GammaPath

variable {Q R : LeviParabolic D.M} {a b : List (RankOneFields (InversionField F E))}
    {u : ∀ z, Module.Dual ℂ (D.sections (π z))}
    {t : ∀ z, Module.Dual ℂ (R.toParabolic.sections (π z))}

theorem endpoint (path : W.GammaPath K π J s u R a t) : R ∈ parabolicsWithLevi W.std D.M := by
  cases path with
  | nil => exact (framed_membership w W.source W.target).1
  | snoc _ hr => exact hr

/-- Reuse the forward half of the tests that give the wall composition. -/
theorem snoc_tests (g : W.GammaTests K π J Q R) (path : W.GammaPath K π J 0 u Q a g.u)
    (hr : R ∈ parabolicsWithLevi W.std D.M) (adj : chamberDistance W.std D.M Q R = 1)
    (add : chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1)
    (scale : (g.scale : ℂ) = ((b.map (RankOneFields.factor x.lam)).prod : ℂˣ).val⁻¹) :
    W.GammaPath K π J 0 u R (a ++ b) g.v := by
  refine path.snoc hr adj add g.left ⟨g.connected, fun z hz => g.source z (.inl hz),
    fun z hz => g.target z (.inl hz), ?_, ?_⟩
  · intro z _
    exact analyticAt_const.meromorphicAt.mul (W.wallGamma_meromorphic _ _ _ z)
  · intro f hf
    obtain ⟨z, hz, he⟩ := g.forward f hf
    rw [scale] at he
    exact ⟨z, hz, he⟩

theorem near (path : W.GammaPath K π J s u R a t)
    (ch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (g : GalleryProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) π J)
    (X : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.FlatPicture K π)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) π J) :
    ∀ᶠ z in 𝓝[≠] s, ∀ f, W.scaledGamma D.toLevi R a z * t z (J z D.toLevi R f) = u z f := by
  have hp := (framed_membership w W.source W.target).1
  induction path with
  | nil =>
    have hd : ∃ᶠ z in 𝓝[≠] (0 : ℂ), J z D.toLevi D.toLevi = Representation.IntertwiningMap.id _ :=
      (g.diagonal _ hp).frequent.mono fun _ h => Representation.IntertwiningMap.ext (LinearMap.ext h)
    filter_upwards [LeviParabolic.MeromorphicEntry.eq_of_overlap (hm _ hp _ hp)
      (LeviParabolic.MeromorphicEntry.identity D.toLevi K π) (X _ hp).extensions
      (X _ hp).iwasawa hd s] with z hz
    intro f
    simp [hz, scaledGamma, wallGamma]
  | @snoc Q R a b v t U p hr adj add hu step ih =>
    have hq := p.endpoint
    have hrq := (g.distance.symm Q hq R hr).symm.trans adj
    have hrp : chamberDistance W.std D.M R D.toLevi = chamberDistance W.std D.M Q D.toLevi + 1 := by
      rw [g.distance.symm _ hr _ hp, g.distance.symm _ hq _ hp, add]
    have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), J z D.toLevi R = (J z Q R).comp (J z D.toLevi Q) :=
      (g.split R hr Q hq _ hp hrq hrp).2.frequent.mono fun _ h =>
        Representation.IntertwiningMap.ext (LinearMap.ext h)
    have ht := LeviParabolic.MeromorphicEntry.eq_of_overlap (hm _ hp R hr)
      (LeviParabolic.MeromorphicEntry.comp (hm Q hq R hr) (hm _ hp Q hq))
      (X _ hp).extensions (X R hr).iwasawa he s
    have hb := W.partition.between g.distance hr hq hp hrq hrp
    rw [Finset.inter_comm] at hb
    filter_upwards [ih, ht, step.uniform (hm Q hq R hr) (X Q hq).extensions hu] with z h₁ h₂ h₃
    have hγ : W.scaledGamma D.toLevi R (a ++ b) z =
        W.scaledGamma D.toLevi Q a z * W.scaledGamma Q R b z := by
      unfold scaledGamma wallGamma
      rw [List.map_append, List.prod_append, Units.val_mul, mul_inv,
        SignedChamber.product W.faithful (ch _ hp) (ch _ hq) (ch _ hr) hb]
      ac_rfl
    intro f
    rw [hγ, h₂, Representation.IntertwiningMap.comp_apply, mul_assoc, h₃, h₁]

theorem coefficient {v : ∀ z, Module.Dual ℂ (w.pullback.toParabolic.sections (π z))}
    (path : W.GammaPath K π J s u w.pullback a v) (fields : a.Perm W.line.roots)
    (ch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (g : GalleryProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M) π J)
    (X : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.FlatPicture K π)
    (hm : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) π J) :
    ∀ᶠ z in 𝓝[≠] s, ∀ f, (x.factors.table.coefficients d l z).prod *
      v z (J z D.toLevi w.pullback f) = u z f := by
  filter_upwards [path.near ch g X hm] with z hz
  intro f
  rw [← x.coefficients_eq, ← W.wallGamma_shahidi, ArthurLine.weyl,
    ← (fields.map (RankOneFields.factor x.lam)).prod_eq]
  exact hz f

end GammaPath

namespace ReflectedLine
variable [MeasurableSpace G] {σ : SignedPermutation m} {a : List (RankOneFields (InversionField F E))}
    {π₀ : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]

theorem ordinary_of_gammaPath (b : W.ReflectedLine K π₀ A q T B)
    (y : w.JacquetLine K (W.twists π₀ A q)) (hw : w.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hs : s ∈ y.S)
    (ch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (g : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (path : W.GammaPath K (W.twists π₀ A q) T s (fun z => (y.Ω z).val) w.pullback a y.pulledTarget)
    (fields : a.Perm W.line.roots) :
    w.WhittakerEquation (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  let X := fun Q hQ => (b.height Q hQ).picture π₀ q W.twist
  have hc := path.coefficient fields ch (g.toGalleryProducts X b.meromorphic) X b.meromorphic
  refine b.ordinary y hw h hl he hs (hc.frequently.mono ?_)
  intro z hz f
  let L := (w.transports_pullback.conjugator.left (W.twists π₀ A q z)).toIntertwiningMap.toLinearMap
  change _ * (y.Ωw z).val ((1 : ℂ) • L (T z D.toLevi w.pullback f)) = _
  rw [one_smul]
  exact hz f

theorem exceptional_of_gammaPath {D' : Parabolic G} {ε : Conjugator D D'} {w₀ : Lift D D}
    {W : x.WeylWeights w₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π₀ A q z)}
    (b : W.ReflectedLine K π₀ A q T B)
    (y : (ε.residual w₀).JacquetLine K (fun z => ε.toLift.act (W.twists π₀ A q z)))
    (hε : ε.rep ∈ K) (hw : w₀.rep ∈ K) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) (hs : s ∈ y.S)
    (ch : ∀ Q ∈ parabolicsWithLevi W.std D.M, SignedChamber W.frame W.L Q.P)
    (g : AccumulatingProducts (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M)
      (W.twists π₀ A q) T)
    (path : let hp := (framed_membership w₀ W.source W.target).1
            let hi := ((b.height _ hp).picture π₀ q W.twist).iwasawa
            let Y := ε.jacquetBack w₀ y hε hi
            W.GammaPath K (W.twists π₀ A q) T s (fun z => (Y.Ω z).val) w₀.pullback a Y.pulledTarget)
    (fields : a.Perm W.line.roots) :
    w₀.ExceptionalEquation ε (W.twists π₀ A q 0) (W.ambientOperator K (W.twists π₀ A q) T)
      (y.Ω 0) (ε.target w₀ (W.twists π₀ A q 0) (y.Ωw 0)) := by
  have hp := (framed_membership w₀ W.source W.target).1
  have hi := ((b.height _ hp).picture π₀ q W.twist).iwasawa
  exact ε.jacquetBack_equation w₀ y hε hi _
    (b.ordinary_of_gammaPath (ε.jacquetBack w₀ y hε hi) hw h hl he hs ch g path fields)

end ReflectedLine
end Langlands.Endoscopy.GenericIntertwining.PairAssembly.WeylWeights
