import Langlands.Stabilization.Geometric.LeviOrbitProduct
import Langlands.Stabilization.Geometric.HeightInsertionProof
import Langlands.Global.AdelicLocalCharacterNorm

/-! # Continuous lifts of central directions to a finite product of local components -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary.RationalTest
open scoped CategoryTheory.MonObj Classical Pointwise

universe u

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology GeometricTests.partTopology
  component_group component_hausdorff component_locallyCompact
  OrbitalLift.place_secondCountable OrbitalLift.place_locallyCompact
  OrbitalLift.component_secondCountable

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
  {G : GlobalKGroup F}

theorem ComponentLocalization.continuous_placeEquiv_symm {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    letI := component_affine C
    Continuous l.placeEquiv.symm := by
  let := component_affine C
  let := component_finiteType C
  have ho : IsOpenMap l.toPlacePoints :=
    l.toPlacePoints.isOpenMap_of_sigmaCompact l.placeEquiv.surjective l.continuous_toPlacePoints
  exact (l.placeEquiv.toEquiv.toHomeomorphOfContinuousOpen l.continuous_toPlacePoints
    ho).continuous_symm

theorem GlobalKGroup.continuous_restrictComponent (G : GlobalKGroup F)
    (V : Finset (Place F)) (i : G.Index) :
    letI := component_affine (G.component i)
    Continuous (G.restrictComponent V i) := by
  let := component_affine (G.component i)
  apply continuous_pi
  intro v
  exact ((G.localization v.val).component i).continuous_placeEquiv_symm.comp
    (atPlace F (G.component i).G v.val).continuous

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G) (i : G.Index)

/-- A continuous map into the embedded torus, right inverse to height
on the subspace of central directions. -/
structure HeightLift (V : Finset (Place F)) where
  lift : RealCharacterDual F (G.component i).G → G.ComponentPoints V (G.indices V i)
  continuous : Continuous lift
  central : ∀ a, lift a ∈ (Z.embedAt V (G.indices V i)).range
  height : ∀ a ∈ Z.centralDirections i, (G.height V i (lift a)).toAdd = a

theorem toPlacePoints_surjective (v : Place F) : Function.Surjective (Z.toPlacePoints v) := by
  have hs := WeilChart.affinePointMap_bijective Z.Z.toGrp
    (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom) (AtPlace.equiv F v).bijective
  exact hs.surjective.comp ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v)
    Z.Z.toGrp).surjective.comp (rationalPoints.mapEquiv (Z.identify v).symm).surjective)

theorem restrict_mem_range (V : Finset (Place F)) (z : AdelicGroupPoints F Z.Z.toGrp) :
    G.restrictComponent V i (Z.embedAdeles i z) ∈ (Z.embedAt V (G.indices V i)).range := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let := component_affine (G.component i)
  choose t ht using fun v : V =>
    Z.toPlacePoints_surjective v.val (atPlace F Z.Z.toGrp v.val z)
  refine ⟨t, ?_⟩
  funext v
  let l := (G.localization v.val).component i
  apply l.placeEquiv.injective
  change l.toPlacePoints (rationalPoints.map ((Z.localTorus v.val).embed
    ((G.localization v.val).index i)) (t v)) = l.placeEquiv (l.placeEquiv.symm
      (atPlace F (G.component i).G v.val (AdelicGroupPoints.map F Z.Z.toGrp
        (G.component i).G (Z.embed i) z)))
  rw [MulEquiv.apply_symm_apply, atPlace_map, (centralHeight Z).1 i v.val, ht v]

private theorem log_section :
    letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
    ∃ s : RealCharacterDual F Z.Z.toGrp → AdelicGroupPoints F Z.Z.toGrp,
      Continuous s ∧ (∀ a, characterLog F Z.Z.toGrp (s a) = a) ∧
        ∀ a (v : FinitePlace F), atPlace F Z.Z.toGrp (.inr v) (s a) = 1 := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  have h := Z.induced.isTorus.isConnectedReductive_of_fieldSplitting
  have := h.smooth
  obtain ⟨A, j, hj⟩ := exists_isSplitComponent Z.Z.toGrp
  obtain ⟨I, hI, ⟨e⟩⟩ := hj.1.1.1
  have := Fintype.ofFinite I
  have := characterRestrictionFiniteIndexStatement F Z.Z.toGrp h A j hj
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter
    centralSplitTorusCharacter h hj
  let s := PositiveRealTorus.logSection F Z.Z.toGrp A j hi I e
  refine ⟨fun a => s (Multiplicative.ofAdd a), s.continuous.comp continuous_ofAdd,
    fun a => congrArg Multiplicative.toAdd
      (PositiveRealTorus.characterLogHom_logSection F Z.Z.toGrp A j hi I e
        (Multiplicative.ofAdd a)), ?_⟩
  intro a v
  let t := (PositiveRealTorus.positiveAmbientLogEquiv F Z.Z.toGrp A j hi I e).symm
    (Multiplicative.ofAdd a)
  change atPlace F Z.Z.toGrp (.inr v) (AdelicGroupPoints.map F A.toGrp Z.Z.toGrp j t.val) = 1
  rw [atPlace_map]
  change affinePointsTarget A.toGrp j (placeCompletion F (.inr v))
    (atFinitePlace F A.toGrp v t.val) = 1
  rw [PositiveRealTorus.atFinitePlace_intrinsic F A hj.1.1.1]
  exact map_one (affinePointsTarget A.toGrp j (placeCompletion F (.inr v)))

theorem heightLift_nonempty (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    Nonempty (Z.HeightLift i V) := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  let := component_affine (G.component i)
  have := finiteDimensional_height (G.component i).reductive
  have hi : Function.Injective (realCharacterDualMap F Z.Z.toGrp (G.component i).G
      (Z.embed i)) := ambientHeight_injective_of_central (G.component i).reductive
        Z.induced.isTorus (Z.closed i) (Z.central i)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s, hs, hlog, hf⟩ := Z.log_section
  let e := AdelicGroupPoints.map F Z.Z.toGrp (G.component i).G (Z.embed i)
  refine ⟨fun a => G.restrictComponent V i (e (s (p a))),
    (G.continuous_restrictComponent V i).comp
      (e.continuous.comp (hs.comp p.continuous_of_finiteDimensional)),
    fun a => Z.restrict_mem_range i V _, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hin : G.insertComponent V i (G.restrictComponent V i (e (s a))) = e (s a) := by
    apply ext_atPlace
    intro v
    by_cases hv : v ∈ V
    · rw [G.atPlace_insertComponent V i _ ⟨v, hv⟩]
      exact ((G.localization v).component i).placeEquiv.apply_symm_apply _
    rw [G.atPlace_insertComponent_of_notMem V i _ hv]
    rcases v with w | w
    · exact (hv (hV w)).elim
    · dsimp only [e]
      rw [atPlace_map, hf, map_one]
  rw [← LinearMap.comp_apply, hp, LinearMap.id_apply, ← G.characterLogHom_insertComponent,
    MonoidHom.comp_apply, hin]
  exact (characterLog_map F Z.Z.toGrp (G.component i).G (Z.embed i) (s a)).trans
    (congrArg _ (hlog a))

/-- The subgroup of the given central torus image preserving every height fibre. -/
def heightKernel (V : Finset (Place F)) : Subgroup (G.ComponentPoints V (G.indices V i)) :=
  (Z.embedAt V (G.indices V i)).range ⊓ (G.height V i).ker

theorem HeightLift.support (s : Z.HeightLift i V)
    {f : G.ComponentPoints V (G.indices V i) → ℂ}
    (hf : f ∈ heightSupport (Z.embedAt V (G.indices V i)).range
      (fun x => (G.height V i x).toAdd)) :
    f ∈ heightSupport (Z.heightKernel i V) (fun x => (G.height V i x).toAdd) := by
  intro K hK
  obtain ⟨C, hc, hs⟩ := hf K hK
  let H := fun x => (G.height V i x).toAdd
  have hH : Continuous H := by
    unfold H
    simp_rw [GlobalKGroup.height_eq_sumHeight, sumHeight]
    exact continuous_finsetSum _ (fun v _ =>
      (G.continuous_localHeight i v.val).comp (continuous_apply v))
  let corr := fun p : RealCharacterDual F (G.component i).G ×
    G.ComponentPoints V (G.indices V i) => s.lift (p.1 - H p.2) * p.2
  have hcorr : Continuous corr :=
    (s.continuous.comp (continuous_fst.sub (hH.comp continuous_snd))).mul continuous_snd
  refine ⟨corr '' (K ×ˢ C), (hK.prod hc).image hcorr, ?_⟩
  intro x hx
  obtain ⟨z, hz, y, hy, he⟩ := Set.mem_mul.mp (hs hx)
  have hsub : H x - H y = H z := by
    rw [← he]
    unfold H
    rw [map_mul, toAdd_mul, add_sub_cancel_right]
  have hmem : H z ∈ Z.centralDirections i := by
    obtain ⟨t, rfl⟩ := hz
    exact ⟨Z.torusHeight V t, ((centralHeight Z).2.1 V i t).symm⟩
  let b := s.lift (H x - H y)
  have hb : G.height V i b = G.height V i z := by
    apply Multiplicative.toAdd.injective
    unfold b
    rw [hsub]
    exact s.height _ hmem
  refine Set.mem_mul.mpr ⟨z * b⁻¹, ⟨Subgroup.mul_mem _ hz
    (Subgroup.inv_mem _ (s.central _)), ?_⟩, b * y, ⟨(H x, y), ⟨hx.2, hy⟩, rfl⟩, ?_⟩
  · change G.height V i (z * b⁻¹) = 1
    rw [map_mul, map_inv, hb, mul_inv_cancel]
  · rw [mul_assoc, inv_mul_cancel_left, he]

end GlobalCentralTorus

namespace GlobalLeviEmbedding

variable {M : GlobalKGroup F} {Z : GlobalCentralTorus G} {W : GlobalCentralTorus M}
  {m : GlobalLeviEmbedding M G} (i : M.Index)
  (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
  (c : m.Center Z W) {f : M.ComponentPoints V (M.indices V i) → ℂ}
  (hf : m.SupportedProducts V i W f)

include hV c hf in
theorem SupportedProducts.heightKernelSupport :
    f ∈ Geometric.heightSupport (W.heightKernel i V) (fun x => (M.height V i x).toAdd) := by
  have := finiteDimensional_height (M.component i).reductive
  obtain ⟨s⟩ := W.heightLift_nonempty i hV
  exact s.support W i (heightSupport_of_projection
    (W.quotientHeight i).continuous_of_finiteDimensional (hf.heightSupport V i c))

include hV c hf in
theorem SupportedProducts.compact_fibre (a : RealCharacterDual F (M.component i).G) :
    ∃ C : Set (M.ComponentPoints V (M.indices V i)), IsCompact C ∧
      C ⊆ {x | (M.height V i x).toAdd = a} ∧
      tsupport f ∩ {x | (M.height V i x).toAdd = a} ⊆
        (W.heightKernel i V : Set (M.ComponentPoints V (M.indices V i))) * C := by
  have hH : Continuous (fun x => (M.height V i x).toAdd) := by
    simp_rw [GlobalKGroup.height_eq_sumHeight, sumHeight]
    exact continuous_finsetSum _ (fun v _ =>
      (M.continuous_localHeight i v.val).comp (continuous_apply v))
  obtain ⟨C, hc, hs⟩ := heightSupport_fibre (hf.heightKernelSupport i hV c) a
  let D := {x | (M.height V i x).toAdd = a}
  have hd : IsClosed D := isClosed_eq hH continuous_const
  refine ⟨C ∩ D, hc.inter_right hd, Set.inter_subset_right, ?_⟩
  · intro x hx
    obtain ⟨z, hz, y, hy, he⟩ := Set.mem_mul.mp (hs hx)
    have h1 : M.height V i z = 1 := hz.2
    have heq : (M.height V i y).toAdd = a := by
      have h := hx.2
      change (M.height V i x).toAdd = a at h
      rwa [← he, map_mul, h1, one_mul] at h
    exact Set.mem_mul.mpr ⟨z, hz, y, ⟨hy, heq⟩, he⟩

end GlobalLeviEmbedding
end Langlands.Stabilization.Geometric
