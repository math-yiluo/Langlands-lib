import Langlands.BaseChange.Unitary.UnramifiedSimilitudeInducedCenterModels
import Langlands.BaseChange.Unitary.MultiplierOrbitCoordinates
import Langlands.Group.GL.OneBlockShape

/-! # Rational Borel models for unramified unitary similitudes and their Levis -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
noncomputable section

open Topology
open scoped CategoryTheory.MonObj
universe r u v a b

namespace Langlands.BaseChange.Unitary

open PrincipalSeries CuspidalSupport.LeviAdmissibility

namespace MultiplierPresentation.Copies

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {S : Type (max a b)} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {D : MultiplierPresentation.{r,max a b,a,b} F S}
  {C : SimilitudeModel.{u,v} S n} [DecidableEq D.P.I] (X : Copies D C)

/-- The full shape has a single block at every coefficient index. -/
def fullShape {T : Type*} [CommRing T] [TopologicalSpace T] (C : SimilitudeModel.{u,v} T n) : StandardLeviShape C.unitary :=
  ⟨fun _ => oneBlock n (NeZero.pos n), fun _ => rfl⟩

/-- In the single-block case there is no support restriction. -/
def fullComparison : IntegralBlockProduct.Comparison (X.orbits (fullShape C))
    C.principalSeriesBorel := by
  let Y := X.coordinates (fullShape C)
  have hr : Y.hom.range = (MonoidHom.id C.G).range := by
    ext g
    constructor
    · exact fun _ => ⟨g,rfl⟩
    · intro _
      apply (Y.mem_range g).mpr
      intro i w p q hpq
      exact (hpq (Subsingleton.elim (α := Fin 1) _ _)).elim
  exact OrbitCoordinates.LocalComparison.comparison (X := Y) C.principalSeriesBorel (MonoidHom.id C.G)
    IsEmbedding.id hr (X.localComparison (fullShape C)) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- For the Levi the subgroup data are intersections in the ambient group. -/
def leviComparison (P : StandardLeviShape C.unitary) :
    IntegralBlockProduct.Comparison (X.orbits P) (C.standardLeviPrincipalSeriesBorel P) := by
  have hr :=
    ((X.coordinates P).range_levi P (fun _ _ => rfl)).trans (C.standardLevi P).range_subtype.symm
  exact OrbitCoordinates.LocalComparison.comparison (X := X.coordinates P) (C.standardLeviPrincipalSeriesBorel P)
    (C.standardLevi P).subtype IsEmbedding.subtypeVal hr (X.localComparison P)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

end MultiplierPresentation.Copies

/-- The two multiplier presentations yield the four asserted families of models. -/
theorem unramifiedSimilitudeInducedCenterModels
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) :
    UnramifiedSimilitudeInducedCenterModels D := by
  classical
  let X := (MultiplierPresentation.ground F).copies D.base
  let Y := (MultiplierPresentation.upper D.extension).copies D.upper
  refine ⟨⟨X.ground.K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩,
          ⟨Y.ground.K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩,
          fun P => ⟨X.ground.K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩,
          fun P => ⟨Y.ground.K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩⟩
  · exact X.fullComparison.exists_model
  · exact Y.fullComparison.exists_model
  · exact (X.leviComparison P).exists_model
  · exact (Y.leviComparison P).exists_model

end Langlands.BaseChange.Unitary
