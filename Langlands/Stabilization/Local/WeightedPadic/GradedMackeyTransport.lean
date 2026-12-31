import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.Classification.TemperedModCenterHaarProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport

/-! # Temperedness after a change of twisted Levi coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  {C : SourceLevi M L} {D : SourceLevi M N} {x : rationalPoints M.G}

private theorem cancel_pullback {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] {V : Type u} [AddCommGroup V] [Module ℂ V]
    (e : H ≃ₜ* G) (ρ : Representation ℂ G V) :
    (ρ.comp e.toMonoidHom).comp e.symm.toMonoidHom = ρ := by
  ext g v
  change ρ (e (e.symm g)) v = ρ g v
  rw [e.apply_symm_apply]

private theorem tempered_pullback (τ : TemperedOmega.{u} N)
    (e : rationalPoints L.G ≃ₜ* rationalPoints N.G) :
    TemperedConstituents L (SmoothRep.pullback e τ.π) := by
  let : MeasurableSpace (rationalPoints L.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints L.G ⧸ Subgroup.center _) := ⟨rfl⟩
  let : MeasurableSpace (rationalPoints N.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints N.G ⧸ Subgroup.center _) := ⟨rfl⟩
  intro B T i p hi hp hT
  let j := (equivOfRepresentationEq (cancel_pullback e τ.π.representation)).toIntertwiningMap.comp
    (SmoothRep.pullbackMap e.symm i)
  have ht := τ.tempered (SmoothRep.pullback e.symm B) (SmoothRep.pullback e.symm T) j
    (SmoothRep.pullbackMap e.symm p) hi hp
    ((isIrreducible_comp_continuousMulEquiv_iff T.representation e.symm).mpr hT)
  have ht' := isTemperedModCenter_comp_continuousMulEquiv
    (T.representation.comp e.symm.toMonoidHom) e Measure.haar
    ((isTemperedModCenter_iff_haar _ Measure.haar _).mp ht)
  rw [← cancel_pullback e.symm T.representation]
  exact ht'

private theorem origin_mul (C : SourceLevi M L) (m : rationalPoints L.G) :
    C.L.chart.i (rationalPoints.mapEquiv L.α m) * C.L.z =
      C.L.z * rationalPoints.mapEquiv M.α (C.L.chart.i m) := by
  have h := C.L.chart.right 1 m
  change C.L.chart.j (1 * rationalPoints.mapEquiv L.α m) =
    C.L.chart.j 1 * rationalPoints.mapEquiv M.α (C.L.chart.i m) at h
  rwa [one_mul, C.L.origin, C.L.origin, map_one, one_mul] at h

theorem Transport.twist (E : Transport C D x) (m : rationalPoints L.G) :
    E.f (rationalPoints.mapEquiv L.α m) * E.a = E.a * rationalPoints.mapEquiv N.α (E.f m) := by
  apply D.L.chart.inj
  rw [map_mul, map_mul]
  apply mul_right_cancel (b := D.L.z * rationalPoints.mapEquiv M.α x)
  have h := congrArg (rationalPoints.mapEquiv M.α) (E.conjugates m)
  rw [map_mul, map_mul] at h
  rw [mul_assoc, ← mul_assoc (D.L.chart.i E.a), ← E.origin,
    ← mul_assoc, ← E.conjugates, mul_assoc, origin_mul, ← mul_assoc, E.origin]
  simp only [mul_assoc, h]
  rw [← mul_assoc D.L.z, ← origin_mul D, mul_assoc]

theorem Transport.character (E : Transport C D x) (m : rationalPoints L.G) :
    N.D.ω (E.f m) = L.D.ω m := by
  have h := congrArg M.D.ω (E.conjugates m)
  rw [map_mul, map_mul, mul_comm] at h
  rw [C.measures.character, D.measures.character]
  exact (mul_right_cancel h).symm

private def shifted (τ : TemperedOmega.{u} N) (a : rationalPoints N.G) : τ.π ≃ₗ[ℂ] τ.π :=
  τ.A.trans { τ.π.representation a with
    invFun := τ.π.representation a⁻¹
    left_inv := τ.π.representation.inv_self_apply a
    right_inv := τ.π.representation.self_inv_apply a }

/-- Pull back the action, shifting the intertwiner by the new origin. -/
def Transport.pair (E : Transport C D x) (τ : TemperedOmega.{u} N) : TemperedOmega.{u} L where
  π := SmoothRep.pullback E.f τ.π
  admissible := isAdmissible_comp_continuousMulEquiv _ E.f τ.admissible
  length := SmoothRep.pullbackFunctor_preservesFiniteLength E.f τ.π τ.length
  A := shifted τ E.a
  intertwines m v := by
    change τ.π at v
    change τ.π.representation (E.f (rationalPoints.mapEquiv L.α m))
      (τ.π.representation E.a (τ.A v)) =
      (L.D.ω m : ℂ) • τ.π.representation E.a (τ.A (τ.π.representation (E.f m) v))
    rw [← Module.End.mul_apply, ← map_mul, E.twist, map_mul, Module.End.mul_apply,
      τ.intertwines (E.f m) v, E.character, map_smul]
  unitary := by
    obtain ⟨H,h⟩ := τ.unitary
    refine ⟨{ H with invariant := fun g => H.invariant (E.f g) }, ?_⟩
    intro v w
    exact (H.invariant E.a (τ.A v) (τ.A w)).trans (h v w)
  tempered := tempered_pullback τ E.f

theorem transported_mem_tempered (E : Transport C D x) (τ : TemperedOmega.{u} N) :
    transported C D x τ.π τ.A.toLinearMap E τ.admissible ∈ tempered.{u} L := by
  unfold transported
  rw [BaseChange.twistedDistribution_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨E.pair τ, rfl⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
