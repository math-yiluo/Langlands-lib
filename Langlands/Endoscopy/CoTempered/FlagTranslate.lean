import Langlands.Endoscopy.CoTempered.PointFlags

/-! # The translated top series in rational character coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Aubert.General Induction Mixed

universe u v
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Series
variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ} (Y : Series.{u,v,0} (Parameters b k) K)

/-- The part of the series that changes when the same unramified twists
are written using another presentation of the indexed norms. -/
structure NormChart where
  ν : Fin Y.rank → (Y.D.M →* ℝ≥0ˣ)
  continuous : ∀ j, Continuous (ν j)
  χ : Parameters b k → unramifiedCharacters ν

def normChart : Y.NormChart := ⟨Y.ν, Y.continuous, Y.χ⟩

def withChart (T : Y.NormChart) : Series.{u,v,0} (Parameters b k) K :=
  { Y with ν := T.ν, continuous := T.continuous, χ := T.χ }

variable {Y}

omit [NonarchimedeanGroup G] in
theorem NormChart.ext {T S : Y.NormChart}
    (hν : ∀ j m, T.ν j m = S.ν j m)
    (hχ : ∀ p m, (T.χ p).val m = (S.χ p).val m) : T = S := by
  cases T with | mk ν h x =>
    cases S with | mk ν' h' x' =>
      have eq : ν = ν' := funext fun j => MonoidHom.ext (hν j)
      subst ν'
      have ex : x = x' := by
        funext p
        apply Subtype.ext
        ext m
        exact congrArg (fun u : ℂˣ => (u : ℂ)) (hχ p m)
      subst x'
      rfl

variable [LocallyCompactSpace G] {X Z : Series.{u,v,0} (Parameters b k) K}
  {T : Y.NormChart}

/-- Keep the underlying target parabolic and inducing module fixed
when identifying two character presentations. -/
def IntegralData.targetChart (h : T = Y.normChart) (I : X.IntegralData (Y.withChart T)) :
    X.IntegralData Y := by
  subst T
  exact I

/-- The corresponding identification on the source of the next arrow. -/
def IntegralData.sourceChart (h : T = Y.normChart) (I : (Y.withChart T).IntegralData Z) :
    Y.IntegralData Z := by
  subst T
  exact I

variable (h : T = Y.normChart)

theorem IntegralData.targetChart_lift (I : X.IntegralData (Y.withChart T)) :
    (I.targetChart h).change.w = I.change.w := by subst T; rfl

theorem IntegralData.targetChart_apply (I : X.IntegralData (Y.withChart T))
    (p : Parameters b k) (v : X.A) :
    (I.targetChart h).change.identify p v = I.change.identify p v := by subst T; rfl

theorem IntegralData.sourceChart_lift (I : (Y.withChart T).IntegralData Z) :
    (I.sourceChart h).change.w = I.change.w := by subst T; rfl

theorem IntegralData.sourceChart_apply (I : (Y.withChart T).IntegralData Z)
    (p : Parameters b k) (v : Y.A) :
    (I.sourceChart h).change.identify p v = I.change.identify p v := by subst T; rfl

end Series

namespace Mixed.IntegralDiagram
variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {P₂ P₁ P₀ wP₁ wP₀ : Series.{u,v,0} (Parameters b k) K}
  {w₂ : Lift P₂.D P₂.D} {T : (P₂.translate w₂).NormChart}
  (h : T = (P₂.translate w₂).normChart)
  (reorder : P₂.IntegralData P₁) (long : P₁.IntegralData P₀) (bottom : P₀.IntegralData wP₀)
  (sorted : P₂.IntegralData ((P₂.translate w₂).withChart T))
  (top : sorted.change.w = w₂) (topId : ∀ p (v : P₂.A), sorted.change.identify p v = v)
  (reorder' : ((P₂.translate w₂).withChart T).IntegralData wP₁)
  (long' : wP₁.IntegralData wP₀) (adm : P₂.A.IsAdmissible)

/-- Glue the adjacent arrows at the translated series, retaining the
lift and the identity on the sorted inducing representation. -/
def ofChart : IntegralDiagram.{u,v} b k K where
  P₂ := P₂
  w₂ := w₂
  P₁ := P₁
  P₀ := P₀
  wP₁ := wP₁
  wP₀ := wP₀
  reorder := reorder
  long := long
  bottom := bottom
  sorted := sorted.targetChart h
  top := (sorted.targetChart_lift h).trans top
  topId p v := (sorted.targetChart_apply h p v).trans (topId p v)
  reorder' := reorder'.sourceChart h
  long' := long'
  adm := adm

end Mixed.IntegralDiagram

namespace Mixed.FlagCompact

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) {b : ℕ+} {k : ℕ}
  (C : FlagCompact G) (g : rationalPoints G) (i : M ≅ M)
  (hi : i.hom ≫ l ≫ p = (l ≫ p) ≫ (G.innerIso g).hom)
  (δ δ' : Index b k → rationalCharacters M)
  (hδ : ∀ j, characterRestrict i.hom (δ' j) = δ j)
  (π : SmoothRep.{0,u,v} ℂ (parabolicLeviPointSubgroup p l))

local notation "u₀" => r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
local notation "w₀" => Valuations.pointLift (split r u₀) (radical_closed r u₀)
  (split r u₀) (radical_closed r u₀) g i hi
local notation "X₀" => series r C δ π
local notation "Y₀" => (X₀).translate w₀
local notation "T₀" => series r C δ' (Y₀).A

/-- View the character list on the transported inducing representation
as a chart on the literal Weyl translate. -/
def translatedChart : (Y₀).NormChart := ⟨(T₀).ν, (T₀).continuous, (T₀).χ⟩

local notation "R₀" => translatedChart r C g i hi δ δ' π

include hδ in
theorem translatedChart_eq : (R₀) = (Y₀).normChart := by
  apply Series.NormChart.ext
  · intro j m
    obtain ⟨x, rfl⟩ := (w₀).levi.surjective m
    let j' := finSumFinEquiv.symm j
    change (rationalNormCharacters M (δ' j')).toMul
      ((parabolicLeviPointHomeomorph r).symm ((w₀).levi x)) =
      parabolicLeviRationalNormCharacters r (δ j') ((w₀).levi.symm ((w₀).levi x))
    rw [ContinuousMulEquiv.symm_apply_apply,
      Valuations.pointLift_levi r r (split r u₀) (radical_closed r u₀)
        (split r u₀) (radical_closed r u₀) g i hi,
      ← rationalNormCharacters_characterRestrict, hδ]
    rfl
  · intro y m
    obtain ⟨x, rfl⟩ := (w₀).levi.surjective m
    change ((T₀).χ y).val ((w₀).levi x) = ((X₀).χ y).val ((w₀).levi.symm ((w₀).levi x))
    rw [ContinuousMulEquiv.symm_apply_apply]
    apply Units.ext
    rw [series_twist, series_twist]
    have hh := Valuations.pointLift_orders r r (split r u₀) (radical_closed r u₀)
      (split r u₀) (radical_closed r u₀) g i hi δ δ' hδ x
    change Valuations.orders r δ' ((w₀).levi x) = Valuations.orders r δ x at hh
    rw [hh]

include hδ in
theorem translate_eq : (Y₀) = (T₀) := by
  exact congrArg (Y₀).withChart (translatedChart_eq r C g i hi δ δ' hδ π).symm

end Mixed.FlagCompact
end Langlands.Endoscopy.CoTempered.MainDiagram
