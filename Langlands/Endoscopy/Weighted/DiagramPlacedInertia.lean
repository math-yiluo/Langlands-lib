import Langlands.Endoscopy.Weighted.DiagramBarredCoordinates
import Langlands.Endoscopy.Weighted.DiagramInducedInertia

/-! # Inertia of the induced group in the coordinates of an inner diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo ClassFieldTheory.Local LocalGalois LocalGalois.Separable Multiplicative
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

universe u
namespace DiagramInnerData

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  {m a h b g p : DiagramPinned F Ω} {X : DiagramLieData m a h b g}
  (I : DiagramInnerData X p)
  {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : EllipticRootBase D K B Γ V} (Y : EllipticRootFamily S) (L : S.Bar) (q : S.Lift)

/-- Identify the ambient, covering and induced root data with their placed
    versions. Only the action on the induced group has to be compared.
    The homomorphism to the finite group may have nontrivial inertia image. -/
structure Placed where
  ambient : X.D.Y ≃+ D.Y
  base : RootPairing.Equiv K.datum g.datum.datum
  cover : RootPairing.Equiv B.datum p.datum.datum
  induced : RootPairing.Equiv ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.datum h.datum.datum
  inclusion : ∀ y, ambient (X.C.g y) = S.i (base.coweightEquiv y)
  derived : ∀ y, base.coweightEquiv (I.lattice.e y) = S.j (cover.coweightEquiv y)
  placement : ∀ y, ((Y.bar L).P.Gs ((Y.proj L).project q)).placement.characters
    (cover.coweightEquiv (I.lattice.h y)) = induced.coweightEquiv y
  proj : (Ω ≃ₐ[F] Ω) →* Γ
  star : ∀ σ y, induced.coweightEquiv ((pinningStar h.pin σ).val.coweightEquiv y) =
    (((Y.bar L).P.Gs ((Y.proj L).project q)).action (proj σ)).val.coweightEquiv
      (induced.coweightEquiv y)

namespace Placed

private theorem coroot_image {U W : BasedDatum.{0,0,0}} (e : RootPairing.Equiv U.datum W.datum) :
    e.coweightEquiv.toAddEquiv '' Set.range W.datum.coroot = Set.range U.datum.coroot := by
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    exact ⟨i, (show e.coweightEquiv (W.datum.coroot (e.indexEquiv i)) = U.datum.coroot i by
      simp [RootPairing.Hom.coroot_coweightMap_apply]).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨_, ⟨e.indexEquiv i, rfl⟩, ?_⟩
    change e.coweightEquiv (W.datum.coroot (e.indexEquiv i)) = _
    simp [RootPairing.Hom.coroot_coweightMap_apply]

variable {I Y L q} (P : I.Placed Y L q)

include P in
/-- Recover surjectivity on coroot sets from the ambient root bijection. -/
theorem covers (full : Function.Surjective I.ambient) (i : K.I) :
    ∃ j, S.j (B.datum.coroot j) = K.datum.coroot i := by
  have hr (j : p.datum.I) (y : p.datum.Y) : p.datum.datum.root' j y =
      g.datum.datum.root' (I.ambient j) (I.lattice.e y) := by
    have he := I.ambientRoot j (I.inner.symm y)
    rw [LinearEquiv.apply_symm_apply] at he
    exact he
  have hc := DiagramLeviRoots.coroot_of_surjective I.lattice.e I.ambient I.lattice.cover hr full
  have hi : K.datum.coroot i ∈ Set.range K.datum.coroot := ⟨_, rfl⟩
  rw [← coroot_image P.base] at hi
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hi
  obtain ⟨j, rfl⟩ := full k
  have hj := Set.mem_image_of_mem P.cover.coweightEquiv.toAddEquiv
    (Set.mem_range_self (f := p.datum.datum.coroot) j)
  rw [coroot_image P.cover] at hj
  obtain ⟨l, hl⟩ := hj
  refine ⟨l, ?_⟩
  change B.datum.coroot l = P.cover.coweightEquiv (p.datum.datum.coroot j) at hl
  rw [hl, ← P.derived, hc]
  exact hk

/-- Move the placement to the cover coordinates before restriction to any face. -/
def coordinates (full : Function.Surjective I.ambient) : X.BarredCoordinates Y L q where
  ambient := P.ambient
  base := P.base.coweightEquiv.toAddEquiv
  cover := I.inner.toAddEquiv.trans P.cover.coweightEquiv.toAddEquiv
  barred := P.induced.coweightEquiv.toAddEquiv
  inclusion := P.inclusion
  derived y := by
    have he := P.derived (I.inner y)
    change P.base.coweightEquiv (X.C.e (I.inner.symm (I.inner y))) = _ at he
    rw [LinearEquiv.symm_apply_apply] at he
    exact he
  placement := P.placement
  ambientRoots := coroot_image P.base
  sc := P.covers full
  coroots := coroot_image P.induced
  star σ := ⟨P.proj σ, P.star σ⟩

/-- Detect the entire star automorphism, including its central directions. -/
theorem star_eq_one (σ : Ω ≃ₐ[F] Ω) : (pinningStar h.pin σ).val = 1 ↔
    (((Y.bar L).P.Gs ((Y.proj L).project q)).action (P.proj σ)).val = 1 := by
  constructor
  · intro hs
    apply RootPairing.Equiv.coweightHom_injective
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    obtain ⟨z, rfl⟩ := P.induced.coweightEquiv.surjective y
    have he := P.star σ z
    rw [hs] at he
    exact he.symm
  · intro hs
    apply RootPairing.Equiv.coweightHom_injective
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    apply P.induced.coweightEquiv.injective
    have he := P.star σ y
    rw [hs] at he
    exact he

end Placed
end DiagramInnerData

namespace DiagramInnerData.Placed

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [NormedField L] [Algebra F L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] [FiniteDimensional F L] [Algebra L (SeparableClosure F)]
  {m a h b g p r n : DiagramPinned F (SeparableClosure F)}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X p}
  {E : DiagramForwardEllipticFace I r}
  {S T₀ : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]
  {R : DiagramRootChart E.small.lattice L S}
  {t : DiagramTorusMatch R} {D : DiagramShiftData E.small n} {Y : m.lie}
  {x : r.lie} {D₀ K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] [Finite Γ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S₀ : EllipticRootBase D₀ K B Γ V} {Y₀ : EllipticRootFamily S₀} {L₀ : S₀.Bar} {q : S₀.Lift}
  (P : I.Placed Y₀ L₀ q)

/-- Inertia in the finite action of the selected induced group. -/
def Ramified : Prop := ∃ τ ∈ (separableInertia F).map P.proj,
  (((Y₀.bar L₀).P.Gs ((Y₀.proj L₀).project q)).action τ).val ≠ 1

omit [CharZero F] [Finite Γ] [FiniteDimensional ℝ V] in
theorem ramified_iff : P.Ramified ↔
    ∃ σ ∈ separableInertia F, (pinningStar h.pin σ).val ≠ 1 := by
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hn⟩
    exact ⟨σ, hσ, mt (P.star_eq_one σ).mp hn⟩
  · rintro ⟨σ, hσ, hn⟩
    exact ⟨P.proj σ, ⟨σ, hσ, rfl⟩, mt (P.star_eq_one σ).mpr hn⟩

/-- The two hypotheses for compact detection from a single placed diagram. -/
theorem criterion (full : Function.Surjective I.ambient) (A : t.FiniteShift D Y)
    (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
    (C : (A.shifted hx).PinnedChart T₀)
    (hs : QuotientGroup.mk ((P.coordinates full).point C.q.s) = q.val) (hr : P.Ramified) :
    C.target.NeutralRoots ∧
    ∃ σ ∈ separableInertia F, (pinningStar (A.shifted hx).h.pin σ).val ≠ 1 :=
  ⟨E.neutralRoots full A hx C ((P.coordinates full).liftAt C.q.s hs), P.ramified_iff.mp hr⟩

universe v w i j k

/-- The shifted Lie factor transforms on its entire stable toral class by
    a nontrivial character of the integral adjoint torus. -/
theorem transformation (full : Function.Surjective I.ambient) (A : t.FiniteShift D Y)
    (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
    (C : (A.shifted hx).PinnedChart T₀)
    (hs : QuotientGroup.mk ((P.coordinates full).point C.q.s) = q.val) (hr : P.Ramified)
    {N : DiagramPinned F (SeparableClosure F)} [IsAffine N.group.X.left] [IsAffine r.group.X.left]
    (W : LiePinnedCover r N) {O : LocalField.TopologicalData F C.L}
    {H : LocalFieldIntegralModel F N.group} (J : LiePinnedIntegral O N H) (face : W.Face) :
    HasRamifiedLieTransformation.{v,w,i,j,k} W H x
      (stableToralClass r.pin (E.small.point t.geometricBarred)) C.target.orbit.rationalFactor := by
  obtain ⟨hm, hn⟩ := P.criterion full A hx C hs hr
  exact C.ramified_of_neutral W J hm hn face

end DiagramInnerData.Placed
end Langlands.Endoscopy.Weighted
