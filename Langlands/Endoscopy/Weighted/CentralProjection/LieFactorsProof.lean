import Langlands.Endoscopy.Weighted.CentralProjection.LieFactors

/-! # Quotient adjoint operators and compact support on a closed orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open ActionOrbital MulAction QuotientIntegration MeasureTheory _root_.Topology

universe u v w i j

section Algebra

variable {F A B : Type*} [Field F] [LieRing A] [LieAlgebra F A] [LieRing B] [LieAlgebra F B]

private lemma det_quotient (a : Module.End F A) (b : Module.End F B)
    (ha : LinearMap.ker a ≤ (LinearMap.ker a).comap a)
    (hb : LinearMap.ker b ≤ (LinearMap.ker b).comap b)
    (f : B →ₗ[F] A) (hi : Function.Injective f) (hf : ∀ t, a (f t) = f (b t))
    (hs : ∀ s, ∃ t, a (s - f t) = 0) :
    LinearMap.det ((LinearMap.ker a).mapQ (LinearMap.ker a) a ha) =
      LinearMap.det ((LinearMap.ker b).mapQ (LinearMap.ker b) b hb) := by
  have hk (t : B) : f t ∈ LinearMap.ker a ↔ t ∈ LinearMap.ker b := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hf, ← map_zero f, hi.eq_iff]
  let g := (LinearMap.ker b).mapQ (LinearMap.ker a) f (fun t h => (hk t).mpr h)
  have hg : Function.Bijective g := by
    constructor
    · intro t u
      obtain ⟨t, rfl⟩ := (LinearMap.ker b).mkQ_surjective t
      obtain ⟨u, rfl⟩ := (LinearMap.ker b).mkQ_surjective u
      change Submodule.Quotient.mk (f t) = (Submodule.Quotient.mk (f u) : A ⧸ LinearMap.ker a) → _
      rw [Submodule.Quotient.eq, ← map_sub, hk]
      exact (Submodule.Quotient.eq _).mpr
    · intro s
      obtain ⟨s, rfl⟩ := (LinearMap.ker a).mkQ_surjective s
      obtain ⟨t, ht⟩ := hs s
      exact ⟨(LinearMap.ker b).mkQ t, ((Submodule.Quotient.eq _).mpr
        (LinearMap.mem_ker.mpr ht)).symm⟩
  let e := LinearEquiv.ofBijective g hg
  rw [← LinearMap.det_conj ((LinearMap.ker b).mapQ _ b hb) e]
  congr 1
  apply LinearMap.ext
  intro s
  obtain ⟨t, rfl⟩ := e.surjective s
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  obtain ⟨t, rfl⟩ := (LinearMap.ker b).mkQ_surjective t
  exact congrArg (LinearMap.ker a).mkQ (hf t)

private lemma discr_eq (d : B →ₗ⁅F⁆ A) (hd : Function.Injective d) (hs : SpansModuloCenter d)
    (z : A) (hz : ∀ a : A, ⁅z, a⁆ = 0) (e : A ≃ₗ⁅F⁆ A) (x : A) (y : B)
    (he : e x = z + d y) : lieDiscriminant F x = lieDiscriminant F y := by
  let f := e.symm.toLinearEquiv.toLinearMap.comp d.toLinearMap
  have hh (t : B) : e (f t) = d t := e.apply_symm_apply _
  apply det_quotient _ _ _ _ f (e.symm.injective.comp hd)
  · intro t
    change ⁅x, f t⁆ = f ⁅y, t⁆
    apply e.injective
    change e ⁅x, f t⁆ = e (f ⁅y, t⁆)
    rw [e.map_lie, hh, hh, he, add_lie, hz, zero_add, d.map_lie]
  · intro s
    obtain ⟨t, ht⟩ := hs (e s)
    refine ⟨t, ?_⟩
    change ⁅x, s - f t⁆ = 0
    apply e.injective
    change e ⁅x, s - f t⁆ = e 0
    rw [e.map_lie, map_sub, hh, map_zero, ← lie_skew, ht, neg_zero]

end Algebra

section Orbit

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type*} [MulAction G A] (x : A)

private lemma orbital_embedding [SigmaCompactSpace G] [TopologicalSpace A] [T2Space A]
    [LocallyCompactSpace A] [ContinuousSMul G A] (hc : IsClosed (orbit G x)) :
    IsClosedEmbedding (orbitFunction G x id) := by
  let := hc.locallyCompactSpace
  let : ContinuousSMul G (orbit G x) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let p : orbit G x := ⟨x, mem_orbit_self x⟩
  let F : LeftQuotient (stabilizer G x) → orbit G x :=
    fun q => ⟨orbitFunction G x id q, by induction q using Quotient.inductionOn with
      | h g => exact ⟨g⁻¹, rfl⟩⟩
  have hQ := leftQuotient_isOpenQuotientMap (stabilizer G x)
  have hF : Continuous F := hQ.isQuotientMap.continuous_iff.mpr
    (show Continuous (fun g : G => g⁻¹ • p) from continuous_inv.smul continuous_const)
  have ho : IsOpenMap F := hQ.isOpenMap_iff.mpr
    ((isOpenMap_smul_of_sigmaCompact p).comp (Homeomorph.inv G).isOpenMap)
  have hi : Function.Injective F := by
    intro q r
    induction q using Quotient.inductionOn with | h g =>
    induction r using Quotient.inductionOn with | h h =>
    intro he
    have hgh : g⁻¹ • x = h⁻¹ • x := congrArg Subtype.val he
    apply Quotient.sound
    change QuotientGroup.rightRel (stabilizer G x) g h
    rw [QuotientGroup.rightRel_apply, mem_stabilizer_iff, mul_smul, hgh, smul_inv_smul]
  have hs : Function.Surjective F := by
    rintro ⟨_, g, rfl⟩
    refine ⟨Quotient.mk _ (g⁻¹), Subtype.ext ?_⟩
    change (g⁻¹)⁻¹ • x = g • x
    rw [inv_inv]
  exact hc.isClosedEmbedding_subtypeVal.comp
    ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hF hi ho).isEmbedding,
      by rw [hs.range_eq]; exact isClosed_univ⟩

private lemma locally_constant_vertices {V : Type*} (Y : LeftQuotient (stabilizer G x) → V)
    (K : OpenSubgroup G) (hk : ∀ g, ∀ k ∈ K, Y (Quotient.mk _ (g * k)) = Y (Quotient.mk _ g)) :
    IsLocallyConstant Y := by
  intro S
  apply (leftQuotient_isOpenQuotientMap (stabilizer G x)).isQuotientMap.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro g hg
  refine ⟨(fun k => g * k) '' (K : Set G), ?_, (Homeomorph.mulLeft g).isOpenMap _ K.isOpen,
    ⟨1, K.one_mem, mul_one g⟩⟩
  rintro _ ⟨k, h, rfl⟩
  change Y (Quotient.mk _ (g * k)) ∈ S
  rw [hk g k h]
  exact hg

end Orbit

theorem lieFactors : LieFactorsStatement.{u,v,w,i,j} := by
  refine ⟨fun _ _ _ _ _ _ _ _ => discr_eq, ?_⟩
  intro G _ _ _ _ A _ _ _ _ _ x hc _ _ ν _ P _ V _ _ _ _ _ μ _ Y K hk U hu hcU
  have he := orbital_embedding G x hc
  have hY := locally_constant_vertices G x Y K hk
  have ht : Continuous (unitTest U) :=
    continuous_indicator (by simp [IsClopen.frontier_eq (show IsClopen U from ⟨hcU.isClosed, hu⟩)])
      continuous_const.continuousOn
  have hcomp : orbitFunction G x (unitTest U) = unitTest U ∘ orbitFunction G x id := by
    funext q
    induction q using Quotient.inductionOn with | h g => rfl
  rw [hcomp]
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hY.comp (fun y => (arthurWeight μ y : ℂ))).continuous.mul (ht.comp he.continuous)
  · refine (he.isCompact_preimage hcU).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hcU.isClosed.preimage he.continuous))
    intro q hq
    by_contra h
    exact hq (by simp [arthurIntegrand, unitTest, Set.indicator_of_notMem
      (show orbitFunction G x id q ∉ U from h)])

end Langlands.Endoscopy.Weighted.CentralProjection
