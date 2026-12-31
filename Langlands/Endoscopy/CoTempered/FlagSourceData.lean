import Langlands.Endoscopy.CoTempered.FlagInversion
import Langlands.Endoscopy.CoTempered.FlagFromSource
import Langlands.Endoscopy.CoTempered.ValuationChange

/-! # The compact pictures of the visited flags and their source laws -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open GenericIntertwining Mixed Aubert.General
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  (A B : Series.{g,r,0} (Parameters b k) K)

theorem sourcePicture :
    (∀ g : G, ∃ a ∈ A.D.P, ∃ k ∈ K, g = a * k) ∧
      A.D.toLevi.HasFlatExtensions K.toSubgroup A.mixedRep := by
  constructor
  · intro g
    obtain ⟨a,k,h⟩ := A.iwasawa g
    exact ⟨a,a.property,k,k.property,h⟩
  · intro p f
    refine ⟨fun q => A.chart p q f,?_,A.chart_self p f⟩
    exact fun q t g hg => (A.chart_eval p q f ⟨g,hg⟩).trans (A.chart_eval p t f ⟨g,hg⟩).symm

/-- Replace the parabolic by the pullback without changing any twists. -/
def atLift (w : Lift A.D B.D) : Series.{g,r,0} (Parameters b k) K where
  D := w.pullback.toParabolic
  closed := isClosed_conjugateSubgroup w.rep⁻¹ B.closed
  projection := WeylChange.pullback_projection (A := A) (B := B) w
  compact := A.compact
  iwasawa := WeylChange.pullback_iwasawa (A := A) (B := B) w
  A := A.A
  rank := A.rank
  ν := A.ν
  continuous := A.continuous
  χ := A.χ

theorem pulledPicture (w : Lift A.D B.D) :
    (∀ g : G, ∃ a ∈ w.pullback.P, ∃ k ∈ K, g = a * k) ∧
      w.pullback.HasFlatExtensions K.toSubgroup A.mixedRep :=
  (A.atLift B w).sourcePicture

end Langlands.Endoscopy.CoTempered.MainDiagram.Series

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

open FlagLiftProducts
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "P₁" => (Y).P₁
local notation "P₀" => (Y).P₀
local notation "U₂" => (P₂).translate (Y).w₂
local notation "U₁" => (Y).wP₁
local notation "a₀" => (Y).reorder.change.w
local notation "b₀" => (Y).long.change.w
local notation "c₀" => (Y).bottom.change.w
local notation "s₀" => (Y).sorted.change.w
local notation "a₁" => (Y).reorder'.change.w
local notation "b₁" => (Y).long'.change.w
local notation "l₀" => FlagLiftProducts.join (a₀) (b₀)
local notation "l₁" => FlagLiftProducts.join (s₀) (a₁)
local notation "d₀" => FlagLiftProducts.join (l₀) (c₀)
local notation "d₁" => FlagLiftProducts.join (l₁) (b₁)
local notation "Λ" => Parameters X.b k

theorem visited_finite : H.visited.Finite := by
  have h : H.visited = {(P₂).D.toLevi,(a₀).pullback,(l₀).pullback,
      (s₀).pullback,(l₁).pullback,(d₀).pullback} := by
    ext Q
    simp only [visited,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [h]
  exact (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _

theorem visited_picture (Q : LeviParabolic (P₂).D.M) (hQ : Q ∈ H.visited) :
    (∀ g : rationalPoints G, ∃ a ∈ Q.P, ∃ k ∈ C.K, g = a * k) ∧
      Q.HasFlatExtensions C.K.toSubgroup H.sourceRep := by
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (P₂).sourcePicture
  · exact (P₂).pulledPicture (P₁) (a₀)
  · exact (P₂).pulledPicture (P₀) (l₀)
  · exact (P₂).pulledPicture (U₂) (s₀)
  · exact (P₂).pulledPicture (U₁) (l₁)
  · exact (P₂).pulledPicture (Y).wP₀ (d₀)

/-- Both uses of the source law have the same raw integral family and
normalizing factors. Only the visited parabolics need quotients. -/
def sourceComparison {S : Set (LeviParabolic (P₂).D.M)}
    {I : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)}
    {R : Λ → LeviParabolic (P₂).D.M → LeviParabolic (P₂).D.M → ℂ}
    (Z : SourceQuotients C.K.toSubgroup H.visited H.sourceRep I R)
    (sub : H.visited ⊆ S) (axis : SameLeviFamily.SourceAxisLaws C.K.toSubgroup S H.sourceRep I R) :
    (Y).reorder.change.Comparison (exponents X.b e 0) :=
  (Y).reorder.change.comparisonOfSource _ Z H.visited_finite sub (.inl rfl) (.inr (.inl rfl))
    (fun Q h => (H.visited_picture Q h).1) (fun Q h => (H.visited_picture Q h).2) axis

theorem sourceProducts {S : Set (LeviParabolic (P₂).D.M)}
    {I : ∀ p, SameLeviFamily (P₂).D.M (H.sourceRep p)}
    {R : Λ → LeviParabolic (P₂).D.M → LeviParabolic (P₂).D.M → ℂ}
    (Z : SourceQuotients C.K.toSubgroup H.visited H.sourceRep I R)
    (sub : H.visited ⊆ S) (axis : SameLeviFamily.SourceAxisLaws C.K.toSubgroup S H.sourceRep I R)
    {κ : Λ → ℂ} (E : H.Entries (fun p => (I p).normalize (R p)) κ)
    (hk : D.g ∈ C.K) (hκ : AnalyticOnNhd ℂ κ Set.univ) :
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) :=
  Entries.products H E hk hκ Z.normalized (Z.products H.visited_finite sub
    (fun Q h => (H.visited_picture Q h).1) (fun Q h => (H.visited_picture Q h).2) axis)

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
