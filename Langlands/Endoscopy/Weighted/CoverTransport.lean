import Langlands.Endoscopy.Weighted.CoverTorusMeasures

/-! # Transporting the torus normalization between covering charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RationalLie

open _root_.Topology LeviDescentActual

section Exponential

variable {V T T' : Type u} [Zero V] [Group T] [Group T']
  [TopologicalSpace V] [TopologicalSpace T] [TopologicalSpace T']
  [MeasurableSpace V] [MeasurableSpace T] [MeasurableSpace T'] [BorelSpace T] [BorelSpace T']
  {dv : Measure V} {dt : Measure T} {dt' : Measure T'}

/-- Transport a measured local chart along a measure preserving isomorphism. -/
def transportExp (E : MeasuredExponential dv dt) (e : T ≃ₜ* T')
    (h : dt.map e = dt') : MeasuredExponential dv dt' where
  exp := E.exp.transHomeomorph e.toHomeomorph
  zero_mem := E.zero_mem
  exp_zero := by change e (E.exp 0) = 1; rw [E.exp_zero, map_one]
  volume U ho hz hs := by
    change dt' ((e ∘ E.exp) '' U) = dv U
    have he : MeasurableEmbedding (e : T → T') := e.toHomeomorph.measurableEmbedding
    rw [← h, he.map_apply, Set.image_comp,
      Set.preimage_image_eq _ e.injective]
    exact E.volume U ho hz hs

theorem transportExp_source (E : MeasuredExponential dv dt) (e : T ≃ₜ* T')
    (h : dt.map e = dt') : (transportExp E e h).exp.source = E.exp.source := rfl

theorem transportExp_apply (E : MeasuredExponential dv dt) (e : T ≃ₜ* T')
    (h : dt.map e = dt') (v : V) : (transportExp E e h).exp v = e (E.exp v) := rfl

end Exponential

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {p : Space G →ₗ[F] Space H}

/-- An original toral orbit with its stabilizer measure and a representative
in the group for a chart of the cover. -/
structure OrbitChart (M : LocalFieldIntegralModel F G) where
  Y : Space G
  regular : RegularTorus Y
  m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) Y)
  a : rationalPoints G

namespace OrbitChart

variable (U V : OrbitChart M)

abbrev torus := stabilizer (rationalPoints G) U.Y

/-- Measure of the original stabilizer in the coordinates at the representative. -/
def volume : Measure (rationalPoints G) := U.m.dh.map (fun t : U.torus => U.a⁻¹ * t.val * U.a)

private def conjEquiv {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (a : L) : L ≃ₜ* L :=
  { MulAut.conj a with
    continuous_toFun := by change Continuous fun g => a * g * a⁻¹; fun_prop
    continuous_invFun := by change Continuous fun g => a⁻¹ * g * a; fun_prop }

private theorem embedding : MeasurableEmbedding (fun t : U.torus => U.a⁻¹ * t.val * U.a) := by
  have h := (conjEquiv U.a⁻¹).toHomeomorph.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe U.m.closed.measurableSet)
  change MeasurableEmbedding (fun t : U.torus => U.a⁻¹ * t.val * (U.a⁻¹)⁻¹) at h
  rwa [inv_inv] at h

omit [LocallyOfFiniteType H.X.hom] in
private theorem proj_congr (hp : IsCoverLieProjection i M N p)
    {Y Z : Space G} (he : p Y = p Z) (g : rationalPoints G) : p (g • Y) = p (g • Z) := by
  have hz : p (g • (Y - Z)) = 0 := by
    apply (hp.kernel _).mpr
    intro W
    obtain ⟨W, rfl⟩ := (conjugation G g).surjective W
    have h : ⁅Y - Z, W⁆ = 0 := (hp.kernel _).mp (by rw [map_sub, he, sub_self]) W
    change ⁅g • (Y - Z), g • W⁆ = 0
    rw [← smul_lie_rational, h, smul_zero_rational]
  change p (conjugation G g (Y - Z)) = 0 at hz
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz

variable (hp : IsCoverLieProjection i M N p) (he : p (U.a⁻¹ • U.Y) = p (V.a⁻¹ • V.Y))

omit [LocallyOfFiniteType H.X.hom] in
include hp he in
private theorem transfer_mem (t : U.torus) : V.a * (U.a⁻¹ * t.val * U.a) * V.a⁻¹ ∈ V.torus := by
  rw [mem_stabilizer_iff, mul_smul, mul_smul, ← eq_inv_smul_iff]
  apply hp.injOn (V.a⁻¹ • V.Y) (mem_orbit _ _) (mem_orbit_self _)
  rw [← proj_congr hp he, ← he, mul_smul, mul_smul, smul_inv_smul,
    show (t : rationalPoints G) • U.Y = U.Y from t.property]

/-- Conjugation identifies the source stabilizers of equal projected points. -/
def equiv (hp : IsCoverLieProjection i M N p) (he : p (U.a⁻¹ • U.Y) = p (V.a⁻¹ • V.Y)) :
    U.torus ≃ₜ* V.torus := by
  let f := conjEquiv (V.a * U.a⁻¹)
  apply subgroupEquiv f.toMonoidHom f.toHomeomorph.isEmbedding
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    change V.a * U.a⁻¹ * t * (V.a * U.a⁻¹)⁻¹ ∈ V.torus
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using U.transfer_mem V hp he ⟨t,ht⟩
  · intro hx
    refine ⟨U.a * (V.a⁻¹ * x * V.a) * U.a⁻¹, V.transfer_mem U hp he.symm ⟨x,hx⟩, ?_⟩
    change V.a * U.a⁻¹ * (U.a * (V.a⁻¹ * x * V.a) * U.a⁻¹) * (V.a * U.a⁻¹)⁻¹ = x
    group

omit [LocallyOfFiniteType H.X.hom] in
theorem equiv_apply (hp : IsCoverLieProjection i M N p)
    (he : p (U.a⁻¹ • U.Y) = p (V.a⁻¹ • V.Y)) (t : U.torus) :
    (U.equiv V hp he t).val = V.a * (U.a⁻¹ * t.val * U.a) * V.a⁻¹ := by
  change V.a * U.a⁻¹ * t.val * (V.a * U.a⁻¹)⁻¹ = _
  group

omit [LocallyOfFiniteType H.X.hom] in
include hp he in
theorem equiv_map (hv : U.volume = V.volume) : U.m.dh.map (U.equiv V hp he) = V.m.dh := by
  apply V.embedding.map_injective
  have hm : Measurable (U.equiv V hp he : U.torus → V.torus) :=
    (U.equiv V hp he).continuous.measurable
  rw [Measure.map_map V.embedding.measurable hm]
  have heq : (fun t : V.torus => V.a⁻¹ * t.val * V.a) ∘ U.equiv V hp he =
      fun t : U.torus => U.a⁻¹ * t.val * U.a := by
    funext t
    rw [Function.comp_apply, equiv_apply]
    group
  rw [heq]
  exact hv

private theorem conj_cancel {L : Type u} [Group L] (a b x : L) :
    b * (a⁻¹ * (a * x * a⁻¹) * a) * b⁻¹ = b * x * b⁻¹ := by group

set_option maxHeartbeats 1100000 in
/-- Changing the original representative preserves the two source charts
and transports the product chart by conjugation. -/
def transport {A : CoverReduction i M N} {X : Space H}
    {ds : Measure (stabilizer (rationalPoints H) X)}
    (hp : IsCoverLieProjection i M N p) (he : p (U.a⁻¹ • U.Y) = p (V.a⁻¹ • V.Y))
    (hv : U.volume = V.volume) (E : CoverTorusMeasures A U.Y X U.a U.m.dh ds) :
    CoverTorusMeasures A V.Y X V.a V.m.dh ds where
  dx := E.dx
  dy := E.dy
  hx := E.hx
  hy := E.hy
  ez := E.ez
  es := E.es
  et := transportExp E.et (U.equiv V hp he) (U.equiv_map V hp he hv)
  graphZ := E.graphZ
  graphS := E.graphS
  product b hb c hc hbc := by
    rw [transportExp_source] at hbc
    rw [transportExp_apply, equiv_apply, E.product b hb c hc hbc]
    exact conj_cancel U.a V.a _

set_option maxHeartbeats 800000 in
/-- A single choice of measure on the covering orbit works for every
presentation with the same projected point and transported original measure. -/
theorem common [CharZero F] [Smooth H.X.hom] (A : CoverReduction i M N)
    (h : CoverTorusMeasuresStatement.{u}) (hp : IsCoverLieProjection i M N p)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H) (hN : IsReductive N.group)
    (hb : WaldspurgerGroupBound F G) (X : Space H) (hx : RegularTorus X)
    (hu : X = p (U.a⁻¹ • U.Y)) :
    ∃ n : OrbitMeasure (groupHaar N) (stabilizer (rationalPoints H) X),
      ∀ V : OrbitChart M, X = p (V.a⁻¹ • V.Y) → U.volume = V.volume →
        NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map i) V.torus
          (stabilizer (rationalPoints H) X) V.a V.m.ν n.ν := by
  have hs := RefinedUnit.chartStabilizer (rationalPoints.map i) U.Y p hp.equivariant
    (hp.injOn U.Y) U.a X hu
  obtain ⟨n, ⟨E⟩⟩ := A.exists_orbit h hG hH hb U.Y X U.regular hx U.a hs U.m
  refine ⟨n, fun V hV hv => A.normalized hN V.Y X V.a V.m n ?_⟩
  exact U.transport V hp (hu.symm.trans hV) hv E

end OrbitChart
end RationalLie
end Langlands.Endoscopy.Weighted
