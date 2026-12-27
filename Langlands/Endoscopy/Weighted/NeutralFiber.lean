import Langlands.Endoscopy.Weighted.HeightFiber
import Langlands.Endoscopy.Weighted.UniformOuterSupportProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction

/-! # The quotient by the neutral centralizer in a rational twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.Endoscopy.SimultaneousTransfer
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
open Langlands.Endoscopy.Weighted.LogGerm Langlands.AlgebraicGeometry.PointTopology
namespace Langlands.Endoscopy.Weighted.LeviRootRow
open GMFamily BasisRestriction ChamberWeight Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe t w z l m n
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {θ : G ≅ G} {C : Type t} [Group C] [TopologicalSpace C]

/-- Coordinates on the neutral centralizer and a point in it whose ordinary
conjugacy class in the ambient group accumulates at one. -/
structure NeutralSlice (θ : G ≅ G) (C : Type t) [Group C] [TopologicalSpace C] where
  s : rationalPoints G
  model : SemisimpleModel θ s
  q : C ≃ₜ* neutralPoints model.i
  u : C
  accumulates : 1 ∈ closure (Set.range (fun g : rationalPoints G => g⁻¹ * (q u).val * g))

namespace NeutralSlice
variable (D : NeutralSlice θ C)

def j : C →* rationalPoints G := (neutralPoints D.model.i).subtype.comp D.q.toMonoidHom

def embed (y : C) : rationalPoints G := D.j y * D.s

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
theorem fixes (x : C) : D.j x ∈ (rationalTwist θ).centralizer D.s :=
  (schemeCentralizer G θ D.s D.model.Z D.model.i D.model.represents).2.1 (D.q x).property

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
theorem equivariant (x y : C) :
    D.embed ((TwistedSpace.ofAut (MulEquiv.refl C)).conj x y) =
      (rationalTwist θ).conj (D.j x) (D.embed y) := by
  have hx := D.fixes x
  change (D.j x)⁻¹ * D.s * rationalPoints.mapEquiv θ (D.j x) = D.s at hx
  rw [mul_assoc] at hx
  change D.j (x⁻¹ * y * x) * D.s = (D.j x)⁻¹ * (D.j y * D.s) * rationalPoints.mapEquiv θ (D.j x)
  rw [map_mul, map_mul, map_inv, mul_assoc _ (D.j x) D.s, ← inv_mul_eq_iff_eq_mul.mp hx]
  group

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 1400000 in
theorem closed : IsClosed (neutralPoints D.model.i : Set (rationalPoints G)) := by
  have hi : IsClosedSubgroup D.model.i := by
    obtain ⟨_, _, hj, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt θ D.s).hom
    rw [← D.model.represents.isoOfIsRepresentedBy_hom_comp hj]
    exact (IsClosedSubgroup.of_iso _).comp hc
  let i := identityComponentι D.model.Z ≫ D.model.i
  have : IsClosedImmersion i.hom.hom.left :=
    (IdentityComponent.isClosedSubgroup_identityComponentι D.model.Z).comp hi
  have : IsAffine (identityComponent D.model.Z).X.left := isAffine_of_isAffineHom i.hom.hom.left
  let : TopologicalSpace (RationalPoint F D.model.Z.identityComponent.X) :=
    rationalPointTopology F D.model.Z.identityComponent.X
  exact (isClosedEmbedding_rationalPointMap F i.hom.hom).isClosed_range

omit [IsAffineHom G.X.hom] in
theorem closedEmbedding : IsClosedEmbedding D.embed :=
  (Homeomorph.mulRight D.s).isClosedEmbedding.comp
    (D.closed.isClosedEmbedding_subtypeVal.comp D.q.toHomeomorph.isClosedEmbedding)

variable [CharZero F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}

/-- The support bound is uniform over all representatives of each outer coset. -/
theorem support (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    (U : TwistedUnit (rationalTwist θ)) {p τ : Torus F I → rationalPoints G}
    (hτ : Tendsto τ (𝓝[positions F S] 1) (𝓝 1))
    (near : ∀ᶠ h in 𝓝[positions F S] 1,
      τ h ∈ (rationalTwist θ).centralizer D.s ∧ p h = τ h * D.embed D.u) :
    ∃ T : Set (LeftQuotient (neutralPoints D.model.i)), IsCompact T ∧
      ∀ᶠ h in 𝓝[positions F S] 1, ∀ g, U.test (rationalTwist θ) ((rationalTwist θ).conj g (p h)) ≠ 0 →
        leftQuotientMap (neutralPoints D.model.i) g ∈ T := by
  have hK := U.isCompact.image (continuous_id.mul (continuous_const (y := U.origin)))
  obtain ⟨T,hT,hv⟩ := uniformOuterSupport F G θ D.s D.model hG hθ _ (D.fixes D.u) D.accumulates _ hK
  have ht : Tendsto (fun h => τ h * D.j D.u) (𝓝[positions F S] 1) (𝓝 (D.j D.u)) := by
    simpa using hτ.mul (tendsto_const_nhds (x := D.j D.u))
  refine ⟨T, hT, ?_⟩
  filter_upwards [near, ht.eventually hv] with h hh hm g hg
  apply hm (Subgroup.mul_mem _ hh.1 (D.fixes D.u)) g
  rw [mul_assoc, ← show p h = τ h * (D.j D.u * D.s) from hh.2]
  rw [TwistedUnit.test] at hg
  exact Set.mem_of_indicator_ne_zero hg

end NeutralSlice

namespace HeightOrbit
variable {Λ : Type} [Fintype Λ] [SemilatticeSup Λ] [OrderBot Λ]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces Λ E} {H L : Λ} {T : LeviRootRow A H}
  {Ω I Δ : Type} [Fintype Ω] [Fintype I] [Fintype Δ] {S : Finset (I → ℤ)}
  {x : Ω → E} {χ : Ω → I → ℤ} {c : Ω → ℝ} {r : T.RootList L S x χ}
  {Z : Subgroup (rationalPoints G)} {dg : Measure (rationalPoints G)}
  {U : TwistedUnit (rationalTwist θ)} {M : OrbitMeasure dg Z}
  [IsTopologicalGroup C] [MeasurableSpace C] [BorelSpace C] [T2Space C] [LocallyCompactSpace C]
  [SecondCountableTopology C]

/-- The measures, relative heights, roots and face geometry of the neutral
centralizer. The compact support and the parabolic expansion are derived. -/
structure NeutralData (O : T.HeightOrbit L F I U M) (r : T.RootList L S x χ)
    (c : Ω → ℝ) (D : NeutralSlice θ C) (Δ : Type) [Fintype Δ] where
  J : Subgroup C
  dc : Measure C
  haar : dc.IsHaarMeasure
  outer : OrbitMeasure dg (neutralPoints D.model.i)
  inner : OrbitMeasure dc J
  measures : OuterMeasures outer D.q M inner
  R : Finset E
  a : Submodule ℝ E
  root : IsRootSet R
  levi : IsLeviSpace R a
  le : A.flat L ≤ a
  align : ∀ α ∈ R, restrictedRoot (A.flat L) α ≠ 0 →
    ∃ β ∈ T.R, ∃ t : ℝ, restrictedRoot (A.flat L) α = t • restrictedRoot (A.flat L) β
  K : RelativeHeights U D.j T.R R (A.flat L) a
  heights : O.height = K.K
  sub : J ≤ K.M
  unitary : ∀ x, ‖(O.ω x : ℂ)‖ = 1
  roots : r.FiberRoots c R Δ
  sections : FaceSections T.R R (A.flat L) a
  pieces : ∀ Q ∈ faces T.R (A.flat L), ∀ W ∈ sections.support Q,
    RelativeRaoFace.{t,w,t,t,t,z,l,m,n} S (O.orbit r c) K (TwistedSpace.ofAut (MulEquiv.refl C))
      D.embed inner.ν Q (sections.selected Q W) roots.α (parameters (χ ∘ roots.p) roots.d)

variable [CharZero F] {O : T.HeightOrbit L F I U M} {D : NeutralSlice θ C}

theorem NeutralData.chart (N : NeutralData.{t,w,z,l,m,n} O r c D Δ)
    (fiberLaw : RelativeFiberStatement.{t,w,t,t,t,z,l,m,n}) (hs : SeparatesConstants F S)
    (hG : IsConnectedReductive G) (hθ : FiniteGeometricOuterOrder θ)
    {τ : Torus F I → rationalPoints G} (hτ : Tendsto τ (𝓝[positions F S] 1) (𝓝 1))
    (near : ∀ᶠ h in 𝓝[positions F S] 1,
      τ h ∈ (rationalTwist θ).centralizer D.s ∧ O.p h = τ h * D.embed D.u) :
    ∃ V : Set (LeftQuotient (neutralPoints D.model.i)), IsCompact V ∧
      (∀ᶠ h in 𝓝[positions F S] 1, ∀ g, U.test (rationalTwist θ) ((rationalTwist θ).conj g (O.p h)) ≠ 0 →
        leftQuotientMap (neutralPoints D.model.i) g ∈ V) ∧
      ∀ g, leftQuotientMap (neutralPoints D.model.i) g ∈ V →
        ∃ f ∈ Submodule.span ℂ (parabolicTerms.{t,max t m,w,t,t,t,z} S N.J N.inner.ν (O.orbit r c).δ),
          ∀ᶠ h in 𝓝[positions F S] 1, outerFiber D.q ((O.orbit r c).integrand h) g = f h := by
  obtain ⟨V,hV,hb⟩ := D.support hG hθ U hτ near
  refine ⟨V,hV,hb,fun g _ => ?_⟩
  exact O.fiber fiberLaw N.roots (TwistedSpace.ofAut (MulEquiv.refl C)) N.K D.q D.embed N.inner.ν
    (fun _ => rfl) (rationalTwist_isTopological θ) D.closedEmbedding D.equivariant
    N.heights N.sub N.unitary hs N.root N.levi N.le N.align N.sections N.pieces g

end HeightOrbit

end Langlands.Endoscopy.Weighted.LeviRootRow
