import Langlands.Stabilization.Geometric.UnipotentRegularPaths

/-! # Original test comparison on a dense set of regular rows -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit
attribute [local instance] Component.pointTopology partTopology

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {ζ : W.Character} {V S : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

namespace DistributionBasis

/-- One pair in the common test space, at one fixed regular class.
Each pair can use its own product measures and matching matrices. -/
structure PathPair (D : DistributionBasis ζ V T) (δ : ζ.RegularStableClass V) where
  K : ArchCompact W V
  L : LeviMeasuredPlaces.{0,0} ζ K
  f : L.fullSpace
  g : L.fullSpace
  J : L.JointTest f
  J' : L.JointTest g
  hf : L.restrictHeight f ∈ T.space
  hg : L.restrictHeight g ∈ T.space
  A : L.FactorChoice δ
  coherent : A.Coherent
  common : D.CommonRatio (A.productLifts T.arch coherent)
  source : PlaceTests F
  target : PlaceTests F
  leftSource : PlaceTests F
  leftTarget : PlaceTests F
  rightSource : PlaceTests F
  rightTarget : PlaceTests F
  a : source.Source
  b : target.Target
  c : leftSource.Source
  d : leftTarget.Target
  e : rightSource.Source
  h : rightTarget.Target
  M : PlaceMatching a b
  N : PlaceMatching c d
  P : PlaceMatching e h
  paths : Factors.Paths N P M (J.integrals A) (J'.integrals A)
  normal : (∏ i, (paths.left i).J.r) * (∏ w, (paths.infLeft.J w).r) =
    (∏ i, (paths.right i).J.r) * (∏ w, (paths.infRight.J w).r)

variable {δ : ζ.RegularStableClass V}

def PathPair.difference (p : D.PathPair δ) : T.space := ⟨_,p.hf⟩ - ⟨_,p.hg⟩

theorem PathPair.vanish (p : D.PathPair δ) : D.regularStableSum δ p.difference = 0 := by
  rw [difference,map_sub,sub_eq_zero]
  exact p.J.stable_sum p.A p.coherent p.common p.J' p.hf p.hg (p.paths.match_of_product p.normal)

/-- Linear combinations and changes of the stable representatives are
allowed separately on each row. -/
def pathSpan (D : DistributionBasis ζ V T) (δ : ζ.RegularStableClass V) : Submodule ℂ T.space :=
  D.stablyNull ⊔ Submodule.span ℂ (Set.range (PathPair.difference (D := D) (δ := δ)))

theorem pathSpan_le (N : D.RegularNormalization) (δ : ζ.RegularStableClass V) :
    D.pathSpan δ ≤ LinearMap.ker (D.regularStableSum δ) := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rw [N.kernel,regularStableKernel]
    exact iInf_le _ δ
  · rintro _ ⟨p,rfl⟩
    exact p.vanish

/-- The value on a pure matched pair is needed only up to the row span.
This includes any stable error made in choosing representatives. -/
theorem pathSpan_of_finitePairs {A B : OrbitalFamily.{0,0,0} (Block F)}
    (M : MatchingFamily A B) (L : A.At (blocks V) →ₗ[ℂ] T.space)
    (R : B.At (blocks V) →ₗ[ℂ] T.space)
    (h : ∀ (x : ∀ i : ↥(blocks V), A.Local i) (y : ∀ i : ↥(blocks V), B.Local i),
      (∀ i : ↥(blocks V), M.MatchesLocal i (x i) (y i)) →
      L (PiTensorProduct.tprod ℂ x) - R (PiTensorProduct.tprod ℂ y) ∈ D.pathSpan δ)
    {f : A.At (blocks V)} {g : B.At (blocks V)} (hp : (f,g) ∈ M.finitePairs (blocks V)) :
    L f - R g ∈ D.pathSpan δ := by
  let φ := L.comp (LinearMap.fst ℂ _ (B.At (blocks V))) -
    R.comp (LinearMap.snd ℂ (A.At (blocks V)) _)
  have he : M.finitePairs (blocks V) ≤ (D.pathSpan δ).comap φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,y,hm,rfl⟩
    exact h x y hm
  exact he hp

/-- Rows can vary within a regular chart. The weight permits varying
choices of measures and must be nonzero at the specified point only. -/
structure Approximation (D : DistributionBasis ζ V T) (R : Set (ζ.RegularStableClass V))
    (δ : ζ.RegularStableClass V) where
  X : Type
  [topology : TopologicalSpace X]
  row : X → ζ.RegularStableClass V
  weight : X → ℂ
  point : X
  atPoint : row point = δ
  nonzero : weight point ≠ 0
  adherent : point ∈ closure (row ⁻¹' R)
  continuous : ∀ f : T.space, ContinuousWithinAt
    (fun x => weight x * D.regularStableSum (row x) f) (row ⁻¹' R) point

attribute [instance] Approximation.topology

variable {R : Set (ζ.RegularStableClass V)}

theorem Approximation.vanish (p : D.Approximation R δ) {f : T.space}
    (h : ∀ d ∈ R, D.regularStableSum d f = 0) : D.regularStableSum δ f = 0 := by
  have hz : p.weight p.point * D.regularStableSum (p.row p.point) f = 0 :=
    (p.continuous f).eq_const_of_mem_closure p.adherent fun x hx => by
      simp only [h (p.row x) hx,mul_zero]
  rw [p.atPoint] at hz
  exact (mul_eq_zero.mp hz).resolve_left p.nonzero

theorem null_of_paths (N : D.RegularNormalization)
    (dense : ∀ δ ∉ R, Nonempty (D.Approximation R δ)) {f : T.space}
    (h : ∀ δ ∈ R, f ∈ D.pathSpan δ) : f ∈ D.stablyNull := by
  rw [N.kernel,D.mem_regularStableKernel]
  have hz : ∀ δ ∈ R, D.regularStableSum δ f = 0 := fun d hd => pathSpan_le N d (h d hd)
  intro δ
  by_cases hd : δ ∈ R
  · exact hz δ hd
  · exact (dense δ hd).some.vanish hz

end DistributionBasis

namespace StableLeviLabel.OriginalTest

variable [DecidableEq (Place F)] {a b : StableLeviLabel.{0,0,0,0} F S}
    {s : a.OriginalTest V} {t : b.OriginalTest V}

theorem agree_of_paths {c : Presentation V S} (P : s.data.TensorChange c)
    (Q : t.data.TensorChange c) (N : c.D.RegularNormalization) {R : Set (c.ζ.RegularStableClass V)}
    (dense : ∀ δ ∉ R, Nonempty (c.D.Approximation R δ))
    (h : ∀ δ ∈ R, P.old.test s.test - Q.old.test t.test ∈ c.D.pathSpan δ) : s.Agree t :=
  ⟨c,P,Q,DistributionBasis.null_of_paths N dense h⟩

end StableLeviLabel.OriginalTest
end Langlands.Stabilization.Geometric
