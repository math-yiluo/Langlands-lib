import Langlands.Stabilization.Ordinary.Spectral.MixedRegularity
import Langlands.TraceFormula.Ordinary.LevelHaar
import Langlands.TraceFormula.Ordinary.CentralQuotientMeasures
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! Topological and Haar measure consequences of having a level with measures. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 110000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.RealReductive Langlands.FiniteVectors
open Langlands.Archimedean

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open CentralFibre CentralDatum.Level
open private closed from Langlands.Stabilization.Ordinary.Spectral.PureLevelKernel
attribute [local instance] Measures.haar secondCountableDomain CentralDatum.invariant
  CentralDatum.finite

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}

local notation "B" => AdelicGroupPoints F G

omit [LocallyOfFiniteType G.X.hom] in
/-- The adelic domain agrees near one with the pullback of the level domain. -/
theorem domain_near_one (L : A.Level) :
    ∀ᶠ x : B in 𝓝 1, x ∈ domain A.Z ↔ atPlaces F G L.V x ∈ localDomain L.V A.Z := by
  let e := placesDecomposition F G L.V
  have h : ∀ᶠ x : B in 𝓝 1, (e.symm x).2 ∈ L.K := by
    apply (continuous_snd.comp e.symm.continuous).continuousAt.eventually
    exact L.isOpen.mem_nhds (by simp [e])
  filter_upwards [h] with x hx
  have he : characterLogHom F G x = placesHeight F G L.V (atPlaces F G L.V x) := by
    have hp := characterLogHom_placesDecomposition F G L.V (e.symm x)
    change characterLogHom F G (e (e.symm x)) =
      placesHeight F G L.V (atPlaces F G L.V x) * awayHeight F G L.V (e.symm x).2 at hp
    rwa [e.apply_symm_apply, awayHeight_eq_one_of_compact F G L.V L.K L.compact hx, mul_one] at hp
  change characterLogHom F G x ∈ A.Z.map (characterLogHom F G).toMonoidHom ↔
    placesHeight F G L.V (atPlaces F G L.V x) ∈ A.Z.map (characterLogHom F G).toMonoidHom
  rw [he]

theorem domain_closed (m : L.Measures) : IsClosed (domain A.Z : Set B) := by
  have := m.lc
  apply (domain A.Z).isClosed_of_isLocallyClosedAt (domain A.Z).one_mem
  refine isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
    ⟨_, (closed (localDomain L.V A.Z)).preimage (atPlaces F G L.V).continuous, ?_⟩
  exact (domain_near_one L).mono fun _ h => propext h

/-- Any Haar normalization in the level data is preserved by inversion. -/
theorem inversion (m : L.Measures) (hG : IsConnectedReductive G) : m.dg.IsInvInvariant := by
  have := m.lc
  obtain ⟨dg,hg,hr⟩ := L.exists_haar hG (domain_closed m)
  have : m.dg.IsMulRightInvariant := by
    rw [Measure.isMulLeftInvariant_eq_smul m.dg dg]
    infer_instance
  exact Langlands.isInvInvariant_of_isMulRightInvariant m.dg

theorem central_haar (hz : A.dz ≠ 0) : A.dz.IsHaarMeasure := by
  have : LocallyCompactSpace (kernel A.Z) := A.kernel_closed.locallyCompactSpace
  have : SecondCountableTopology (kernel A.Z) :=
    TopologicalSpace.Subtype.secondCountableTopology (kernel A.Z : Set (normOneSubgroup F G))
  have : NeZero A.dz := ⟨hz⟩
  have : A.dz.IsMulLeftInvariant := by
    constructor
    intro z
    have h : (z * ·) = (· * z) := funext fun y => Subtype.ext
      (Subgroup.mem_center_iff.mp (A.central_kernel y.property) z.val)
    rw [h, map_mul_right_eq_self]
  exact Measure.IsHaarMeasure.mk

/-- Auxiliary choices for the mixed tests on a measured level. -/
structure LevelModel {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)] (L : A.Level) where
  R : ∀ w, RealReductiveGroup (E w) (PlaceGroupPoints F G (.inl w))
  U : ∀ v : FinitePlace F, {K : OpenSubgroup (PlaceGroupPoints F G (.inr v)) //
    IsCompact (K : Set (PlaceGroupPoints F G (.inr v)))}
  allInfinite : ∀ v, Sum.inl v ∈ L.V
  compatible : ∀ (k : A.D.K) v, AdelicGroupPoints.atPlace F G (Sum.inl v) (ofInfinite F G k.val) ∈
    (R v).maximalCompact
  nonzero : A.dz ≠ 0
  admissible : ∀ π : L.Unitary.{0}, IsAdmissibleGKModule
    (linearRepresentation ((UnitaryOrbit.action π.val.model).comp
      (Factors.subgroup (mixed R U L)).subtype))

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

theorem LevelModel.realization (T : LevelModel (E := E) L) (m : L.Measures)
    {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G) :
    Factors.Realization m (mixed T.R T.U L) := by
  have := central_haar T.nonzero
  exact mixed_realization T.R T.U hd m T.allInfinite T.compatible hG (domain_closed m)
    (inversion m hG) T.admissible

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
