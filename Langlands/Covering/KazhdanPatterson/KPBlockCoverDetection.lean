import Langlands.Covering.KazhdanPatterson.KPRegularPowerDetection
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.BaseChange.EllipticCharacterCentralProduct

/-! # Character detection on the covered Levi by the block projection -/

noncomputable section

namespace Langlands.KazhdanPatterson.ProductDetection

open Filter _root_.Topology JacquetLanglands
open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
    (B : BlockShape r) (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (κ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id _)
      (B.leviEmbedding F)) (hB : 0 < B.length)
    (D : LocalSplitData (projection σ))

local notation "C" => twistedBlockCocycle B κ H c
local notation "N" => blockCoverPowerSubgroup B n κ H c
local notation "M" => coveredLeviPowerSubgroup B n σ

variable (d : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))

/-- The block product homomorphism on the determinant-power subgroup, with
target the whole covered Levi. -/
def powerBlockHom : N →* leviPreimage B σ :=
  (M).subtype.comp (blockCoverPowerProjection B n hA κ H c σ m hB)

local notation "φ" => powerBlockHom B hA κ H c σ m hB

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem range_powerBlockHom : (φ).range = M := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (blockCoverPowerProjection B n hA κ H c σ m hB t).property
  · intro hx
    obtain ⟨t, ht⟩ := blockCoverPowerProjection_surjective B n hA κ H c σ m hB ⟨x, hx⟩
    exact ⟨t, congrArg Subtype.val ht⟩

omit [NeZero n] in
include hn in
private theorem open_powerSubgroup :
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    IsOpen (N : Set (∀ i, (C i).Extension)) := by
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  have he : (N : Set (∀ i, (C i).Extension)) =
      Set.pi Set.univ (fun i => (powerFactorPreimage B n κ H c i : Set (C i).Extension)) := by
    ext x
    simpa only [Set.mem_pi, Set.mem_univ, true_implies, SetLike.mem_coe] using
      mem_blockCoverPowerSubgroup_iff B n κ H c x
  rw [he]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    (determinantPowerOpenSubgroup n hn (B.size i)).isOpen.preimage (d i).continuous_projection

omit [NeZero n] in
include hn in
private theorem topology_powerBlockHom :
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    letI := D.topology
    Continuous φ ∧ IsOpenMap φ := by
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  let : TopologicalSpace σ.Extension := D.topology
  let e : N ≃ₜ (∀ i, powerFactorPreimage B n κ H c i) :=
    { toEquiv := (blockCoverPowerCoordinates B n κ H c).toEquiv
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  have hp := localAmbientPowerPresentation_isOpenQuotientMap B n κ H c σ m hA hn D d hB
  let b := coveredLeviPowerEquivContinuous B n σ D
  have hs : IsOpenEmbedding (M).subtype :=
    (coveredLeviPowerOpenSubgroup B n σ hn D).isOpen.isOpenEmbedding_subtypeVal
  exact ⟨hs.continuous.comp (b.continuous.comp (hp.continuous.comp e.continuous)),
    hs.isOpenMap.comp (b.toHomeomorph.isOpenMap.comp (hp.isOpenMap.comp e.isOpenMap))⟩

omit [NeZero n] in
private theorem inj_powerBlockHom :
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    ∃ U ∈ 𝓝 (1 : N), Set.InjOn φ U := by
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  choose W ho h1 hi using fun i => (d i).isLocalHomeomorph_projection.isLocallyInjective 1
  refine ⟨Subtype.val ⁻¹' Set.pi Set.univ W,
    ((isOpen_set_pi Set.finite_univ fun i _ => ho i).preimage continuous_subtype_val).mem_nhds
      (fun i _ => h1 i), ?_⟩
  intro x hx y hy he
  have he' : B.leviEmbedding F (blockCoverProjection B κ H c x.val) =
      B.leviEmbedding F (blockCoverProjection B κ H c y.val) :=
    congrArg (fun z : leviPreimage B σ => projection σ z.val) he
  apply Subtype.ext
  funext i
  exact hi i (hx i trivial) (hy i trivial) (congrFun (B.leviEmbedding_injective F he') i)

set_option maxHeartbeats 1500000 in
include hn hA m hB in
/-- The factorwise density property detects a nonzero finite-length genuine
representation of the covered Levi over a tuple of regular semisimple powers.
Every choice of lift of this tuple has a nonzero local value. -/
theorem exists_levi_value (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (V : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    haveI : LocallyCompactSpace (leviPreimage B σ) :=
      ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
    letI : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
    haveI : ∀ i, IsTopologicalGroup (C i).Extension := fun i => (d i).isTopologicalGroup
    haveI : ∀ i, LocallyCompactSpace (C i).Extension := fun i => (d i).locallyCompactSpace
    haveI : ∀ i, T2Space (C i).Extension := fun i => (d i).t2Space
    haveI : ∀ i, TotallyDisconnectedSpace (C i).Extension := fun i => (d i).totallyDisconnectedSpace
    (∀ i, HasCharacterDensitiesOn (C i).Extension {g | IsRegularSemisimple (projection (C i) g)}) →
    V.obj.HasFiniteLength → Nontrivial V.obj →
    ∃ (ha : IsAdmissible V.obj.representation) (x : B.Levi F),
      (∀ i, IsRegularSemisimple (x i ^ n)) ∧ ∀ z : leviPreimage B σ,
        projection σ z.val = B.leviEmbedding F (x ^ n) →
        ∃ a : ℂ, a ≠ 0 ∧ HasCharacterValue V.obj.representation ha z a := by
  let : TopologicalSpace σ.Extension := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : LocallyCompactSpace (leviPreimage B σ) :=
    ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
  let : ∀ i, TopologicalSpace (C i).Extension := fun i => (d i).topology
  have : ∀ i, IsTopologicalGroup (C i).Extension := fun i => (d i).isTopologicalGroup
  have : ∀ i, LocallyCompactSpace (C i).Extension := fun i => (d i).locallyCompactSpace
  have : ∀ i, T2Space (C i).Extension := fun i => (d i).t2Space
  have : ∀ i, TotallyDisconnectedSpace (C i).Extension := fun i => (d i).totallyDisconnectedSpace
  have : ∀ i, SecondCountableTopology (C i).Extension := fun i =>
    localSplit_secondCountableTopology (C i) (d i)
  intro hd hl hnV
  have ha : IsAdmissible V.obj.representation :=
    SmoothRep.isAdmissible_of_finiteLength_of_irreducible
      (leviPreimage_isAdmissible_of_isIrreducible σ D hn B) V.obj hl
  let K : OpenSubgroup (∀ i, (C i).Extension) := ⟨N, open_powerSubgroup B hn κ H c d⟩
  have : K.toSubgroup.FiniteIndex := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  have : K.toSubgroup.Normal := inferInstanceAs (N).Normal
  have : (φ).range.Normal := by rw [range_powerBlockHom]; infer_instance
  have : (φ).range.FiniteIndex := by
    rw [range_powerBlockHom]
    exact coveredLeviPowerSubgroup_finiteIndex B n σ hn
  have hdet := detects_regularPowerTuples B C d hn hB hd
  have ht := topology_powerBlockHom B hn hA κ H c σ m hB D d
  obtain ⟨t, hreg, a, hne, hv⟩ := hdet.transfer K φ V.obj.representation ht.1 ht.2
    (inj_powerBlockHom B hA κ H c σ m hB d)
    (fun g => ⟨blockCoverLift B κ H c σ m g, Eventually.of_forall fun s =>
      (blockCoverLift_conj B n κ H c σ m hA g s.val s.property).symm⟩) ha hl hnV
  choose x hx using fun i => (hreg i).2
  refine ⟨ha, x, fun i => by rw [hx i]; exact (hreg i).1, ?_⟩
  intro z hz
  have hp : projection σ (φ t).val = B.leviEmbedding F (x ^ n) := by
    change B.leviEmbedding F (blockCoverProjection B κ H c t.val) = _
    exact congrArg (B.leviEmbedding F) (funext fun i => (hx i).symm)
  have hker : z.val * (φ t).val⁻¹ ∈ (inl σ).range := by
    rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.mem_ker,
      map_mul, map_inv, hp, hz, mul_inv_cancel]
  obtain ⟨b, hb⟩ := hker
  have he : leviCoefficientInclusion σ B b * φ t = z :=
    Subtype.ext (eq_mul_inv_iff_mul_eq.mp hb)
  refine ⟨_, mul_ne_zero (ε.val b).ne_zero hne, ?_⟩
  rw [← he]
  exact BaseChange.hasCharacterValue_mul_left_of_scalar hv (V.property b)

end Langlands.KazhdanPatterson.ProductDetection
