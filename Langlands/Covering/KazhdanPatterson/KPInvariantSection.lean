import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization

/-! # Equivariant sections on invariant clopen neighborhoods of the identity -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open BaseChange (unitConjugationAlgEquiv)

attribute [local instance] trivialCoefficientAction

variable {A R : Type*} [CommGroup A] [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

/-- A continuous section of the cover, expressed in the algebra coordinates,
with clopen invariant domain and equivariance for conjugation. -/
structure KPInvariantSection (τ : CentralTwoCocycle Rˣ A)
    (D : LocalSplitData (projection τ)) where
  domain : Set R
  clopen : IsClopen domain
  stable : ∀ (u : Rˣ) (x : R), x ∈ domain → conjugationHomeomorph u x ∈ domain
  lift : domain → τ.Extension
  continuous : @Continuous domain τ.Extension _ D.topology lift
  projects : ∀ x : domain, (projection τ (lift x) : R) = x.val
  conjugate : ∀ (y : τ.Extension) (x : domain),
    lift ⟨conjugationHomeomorph (projection τ y) x.val, stable _ _ x.property⟩ =
      y * lift x * y⁻¹

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Algebra F R] [FiniteDimensional F R]
  [IsModuleTopology F R] [IsSemisimpleRing R]

include F in
/-- Shrink an invariant open neighborhood of one to an invariant clopen neighborhood. -/
theorem kpInvariantClopenAtOne {V : Set R} (hV : IsOpen V) (h1 : (1 : R) ∈ V)
    (hv : ∀ (u : Rˣ) (x : R), x ∈ V → conjugationHomeomorph u x ∈ V) :
    ∃ U : Set R, IsClopen U ∧ (1 : R) ∈ U ∧ U ⊆ V ∧
      ∀ (u : Rˣ) (x : R), x ∈ U → conjugationHomeomorph u x ∈ U := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨K, hK, S, hS, hstab, hz, hsat⟩ :=
    lieAlgebraConjugationDomain F R {0} isCompact_singleton
  have hopen : IsOpen ((fun p : F × R => (1 : R) + p.1 • p.2) ⁻¹' V) :=
    hV.preimage (continuous_const.add (continuous_fst.smul continuous_snd))
  obtain ⟨W, T, hW, -, h0, hKT, hWT⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : F))) hK hopen (by
      rintro ⟨a, k⟩ ⟨ha, _⟩
      simp only [mem_singleton_iff] at ha
      simpa [ha] using h1)
  obtain ⟨a, ha, ha0⟩ := (show ∀ᶠ a : F in 𝓝[≠] 0, a ∈ W ∧ a ≠ 0 from
    (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (h0 rfl))) self_mem_nhdsWithin)).exists
  let φ := fun x : R => a⁻¹ • (x - 1)
  have he (u : Rˣ) (x : R) : φ (conjugationHomeomorph u x) = conjugationHomeomorph u (φ x) := by
    change a⁻¹ • (unitConjugationAlgEquiv (F := F) u x - 1) =
      unitConjugationAlgEquiv (F := F) u (a⁻¹ • (x - 1))
    rw [map_smul, map_sub, map_one]
  refine ⟨φ ⁻¹' S, hS.preimage (continuous_const.smul (continuous_id.sub continuous_const)),
    ?_, ?_, fun u x hx => ?_⟩
  · simpa [φ] using hz (mem_singleton (0 : R))
  · intro x hx
    obtain ⟨u, k, hk, h⟩ := mem_conjugationSaturation_iff.mp (hsat hx)
    have hmem : (1 : R) + a • k ∈ V := hWT (show (a,k) ∈ W ×ˢ T from ⟨ha, hKT hk⟩)
    have hx' : conjugationHomeomorph u (1 + a • k) = x := by
      change unitConjugationAlgEquiv (F := F) u (1 + a • k) = x
      rw [map_add, map_one, map_smul]
      change 1 + a • conjugationHomeomorph u k = x
      rw [conjugationHomeomorph_apply, h, show φ x = a⁻¹ • (x - 1) from rfl, smul_inv_smul₀ ha0, add_comm, sub_add_cancel]
    exact hx' ▸ hv u _ hmem
  · change φ (conjugationHomeomorph u x) ∈ S
    rw [he]
    exact hstab u _ hx

set_option maxHeartbeats 600000 in
include F in
/-- The cover has a conjugation-equivariant section near one whose domain is
clopen in the entire algebra. -/
theorem kpInvariantSection_one (τ : CentralTwoCocycle Rˣ A)
    (D : LocalSplitData (projection τ)) {n : ℕ} (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) : ∃ L : KPInvariantSection τ D, (1 : R) ∈ L.domain := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing R := BaseChange.finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := BaseChange.finiteAlgebraNormedAlgebra F R
  let : CompleteSpace R := FiniteDimensional.complete F R
  let := D.topology
  obtain ⟨L⟩ := exists_coverExponentialChart τ D hn hA
  obtain ⟨C, hC, hC0, hCconj, hCexp⟩ := invariantExponentialDomain F R
  have hExp : IsOpenEmbedding (fun x : C => NormedSpace.exp (x : R)) := by
    convert (Homeomorph.addRight (1 : R)).isOpenEmbedding.comp hCexp using 1
    ext x
    exact (sub_add_cancel _ _).symm
  let V := (fun x : C => NormedSpace.exp (x : R)) '' (Subtype.val ⁻¹' L.domain)
  have hV : IsOpen V := hExp.isOpenMap _ (L.isOpen_domain.preimage continuous_subtype_val)
  have h1 : (1 : R) ∈ V := ⟨⟨0,hC0⟩, L.zero_mem, NormedSpace.exp_zero⟩
  have he (y : τ.Extension) (x : L.domain) :
      NormedSpace.exp (conjugationHomeomorph (projection τ y) x.val) =
        conjugationHomeomorph (projection τ y) (NormedSpace.exp x.val) := by
    have h := congrArg (fun z => (projection τ z : R)) (L.lift_conj y x)
    simpa only [map_mul, map_inv, Units.val_mul, L.projects, conjugationHomeomorph_apply] using h
  have hv (u : Rˣ) (z : R) (hz : z ∈ V) : conjugationHomeomorph u z ∈ V := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := projection_surjective τ u
    exact ⟨⟨_, (hCconj _ _).mpr x.property⟩, (L.conj_mem_iff _ _).mpr hx, he y ⟨x,hx⟩⟩
  obtain ⟨U, hU, hU1, hUV, hu⟩ := kpInvariantClopenAtOne F hV h1 hv
  choose log hlog hlog' using fun z : U => (show ∃ x : C, x.val ∈ L.domain ∧
      NormedSpace.exp x.val = z.val from hUV z.property)
  have hc : Continuous log := hExp.isEmbedding.continuous_iff.mpr (by
    rw [show (fun x : C => NormedSpace.exp (x : R)) ∘ log = Subtype.val from funext hlog']
    exact continuous_subtype_val)
  let ψ : U → L.domain := fun z => ⟨(log z).val, hlog z⟩
  have hψ : Continuous ψ := (continuous_subtype_val.comp hc).subtype_mk _
  refine ⟨⟨U, hU, hu, L.lift ∘ ψ, L.isOpenEmbedding_lift.continuous.comp hψ, ?_, ?_⟩, hU1⟩
  · intro z
    exact (L.projects (ψ z)).trans (hlog' z)
  · intro y z
    rw [Function.comp_apply, Function.comp_apply, ← L.lift_conj]
    apply congrArg L.lift
    apply Subtype.ext
    apply congrArg (Subtype.val : C → R) (a₁ := log _) (a₂ := ⟨_, (hCconj _ _).mpr (log z).property⟩)
    apply hExp.injective
    exact (hlog' _).trans ((he y (ψ z)).trans
      (congrArg (conjugationHomeomorph (projection τ y)) (hlog' z))).symm

end Langlands.KazhdanPatterson
