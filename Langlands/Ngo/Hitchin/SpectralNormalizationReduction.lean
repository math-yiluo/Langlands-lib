import Langlands.Ngo.Hitchin.SpectralNormalization
import Langlands.Ngo.DeltaStrataProof
import Langlands.AlgebraicGeometry.SerreDeltaLocal
import Langlands.AlgebraicGeometry.SerreDeltaSpecialization
import Langlands.AlgebraicGeometry.NormalizationModuliProof
import Langlands.AlgebraicGeometry.NormalizationComponentsProof
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricRank
import Langlands.AlgebraicGeometry.SchemePureDimensionProof
import Langlands.AlgebraicGeometry.PureFiberTotalDimensionProof
import StacksFrontier.Topology.Dimension.Krull
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # The normalization space and defect of spectral curves -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry

namespace Langlands.Ngo.Hitchin
namespace SpectralNormalization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {X Y Z A B : Scheme.{u}}

private theorem field_fiber_iso {K : Type u} [Field K] (x : X ⟶ Spec (.of K)) (s : Spec (.of K)) :
    IsIso (x.fiberι s) := by
  have := isIso_fromSpecResidueField_of_field K s
  change IsIso (pullback.fst x ((Spec (.of K)).fromSpecResidueField s))
  infer_instance

/-- A finite flat map takes each component generic point to a component
generic point and its fibre contributes zero to the dimension formula. -/
private theorem pure_cover {K : Type u} [Field K] (x : X ⟶ Spec (.of K))
    [LocallyOfFiniteType x] (q : Y ⟶ X) [IsFinite q] [Flat q] (hd : HasPureDimension X 1) :
    HasPureDimension Y 1 := by
  intro C hC
  let η := genericPoints.ofComponent ⟨C, hC⟩
  have hη : closure ({η.1} : Set Y) = C := genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩
  have hx := hd _ (q.mem_genericPoints_of_flat η.2)
  have : Nonempty (closure ({q.asFiber η.1} : Set (q.fiber (q η.1)))) :=
    ⟨⟨_, subset_closure (Set.mem_singleton _)⟩⟩
  rw [← hη, pointClosureFiberDimension K Y X x q inferInstance inferInstance η.1, hx,
    topologicalKrullDim_eq_zero_of_discreteTopology_nonempty, add_zero]

private theorem geometric_curve [AlgebraicGeometry.IsNoetherian A] {q : Y ⟶ X} {x : X ⟶ A}
    (h : IsGenericallyEtaleCurveCover q x) {K : Type u} [Field K] (a : Spec (.of K) ⟶ A) :
    IsReduced (pullback (q ≫ x) a) ∧ StacksIsProjective (pullback.snd (q ≫ x) a) ∧
      HasPureDimension (pullback (q ≫ x) a) 1 := by
  let s := IsLocalRing.closedPoint K
  have hy := h.reducedCurveFamily a
  have := field_fiber_iso (pullback.snd (q ≫ x) a) s
  have := (hy.2.2 s).1
  refine ⟨isReduced_of_isOpenImmersion (inv ((pullback.snd (q ≫ x) a).fiberι s)), hy.1, ?_⟩
  have : Smooth x := h.2.1
  have sq := NormalizationModuli.baseChange_square x q a
  have : IsFinite (normalizationBaseChange x q a) := MorphismProperty.of_isPullback sq h.2.2.2.1
  have : Flat (normalizationBaseChange x q a) := MorphismProperty.of_isPullback sq h.2.2.2.2.1
  apply pure_cover (pullback.snd x a) (normalizationBaseChange x q a)
  have := field_fiber_iso (pullback.snd x a) s
  exact (hasPureDimension_iff_of_iso (asIso ((pullback.snd x a).fiberι s))).mp
    ((hasPureDimension_locallyFiniteType_fiberBaseChange_iff
      (IsPullback.of_hasPullback x a) s 1).mpr (h.2.2.1 (a s)).2.2)

private theorem card_components {D T : Type u} [TopologicalSpace D] (f : D → T)
    (hf : Function.Surjective f) (he : ∀ x y, f x = f y ↔ connectedComponent x = connectedComponent y) :
    ENat.card (ConnectedComponents D) = ENat.card T := by
  let g : ConnectedComponents D → T := Quotient.lift f (fun x y h => (he x y).mpr h)
  apply ENat.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact fun e => ConnectedComponents.coe_eq_coe.mpr ((he x y).mp e)
  · intro z
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨ConnectedComponents.mk x, rfl⟩

private theorem etale_card {K : Type u} [Field K] [IsAlgClosed K] (e : X ⟶ Spec (.of K))
    [IsFinite e] [Etale e] (s : Spec (.of K)) : ENat.card X = e.finrank s := by
  have : DiscreteTopology X := isDiscrete_univ_iff.mp (by
    simpa using e.isDiscrete_preimage (isDiscrete_univ_iff.mpr inferInstance))
  have : Finite X := Set.finite_univ_iff.mp (by simpa using e.finite_preimage Set.finite_univ)
  let eqv : ↥(closedPoints X) ≃ X := Equiv.subtypeUnivEquiv (fun _ => isClosed_discrete _)
  let := Fintype.ofFinite X
  rw [← FiniteEtale.natCard_sections_eq_homFinrank e s,
    Nat.card_congr ((pointEquivClosedPoint e).trans eqv), ENat.card_eq_coe_fintype_card,
    Nat.card_eq_fintype_card]

private theorem component_count {y : Y ⟶ B} {ξ : Z ⟶ Y}
    (hy : IsReducedCurveFamily y) (hξ : IsSimultaneousNormalization y ξ) :
    IsLocallyConstant (geometricFiberComponentCount (ξ ≫ y)) := by
  obtain ⟨T, e, g, w, hf, he, h⟩ := normalizationComponents B Y Z y ξ hy hξ
  have heq : geometricFiberComponentCount (ξ ≫ y) = fun b => (e.finrank b : ℕ∞) := by
    funext b
    let K := AlgebraicClosure (B.residueField b)
    let t := componentCountGeometricPoint b
    obtain ⟨hs, hc⟩ := h K t
    refine (card_components _ hs hc).trans ((etale_card (pullback.snd e t)
      (IsLocalRing.closedPoint K)).trans ?_)
    rw [Scheme.Hom.finrank_pullback_snd, componentCountGeometricPoint_closedPoint]
  rw [heq]
  exact e.isLocallyConstant_finrank.comp (fun n => (n : ℕ∞))

/-- The formula over a local ring also applies with a specified factorization
of a geometric point through the local scheme. -/
private theorem rank_of_factorization {R : Type u} [CommRing R] [IsLocalRing R]
    {y : Y ⟶ A} {b : Spec (.of R) ⟶ A} (M : NormalizationFamily y b)
    (hb : IsReducedCurveFamily (pullback.snd y b))
    {K : Type u} [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A)
    (ha : IsReducedCurveFamily (pullback.snd y a)) (t : Spec (.of K) ⟶ Spec (.of R))
    (ht : t ≫ b = a) {ξ : Z ⟶ pullback y a} (hξ : IsCurveNormalization ξ) :
    serreDelta (pullback.snd y a) ξ = Module.finrank R (Defect.Sections (pullback.snd y b) M.ξ) := by
  subst a
  exact serreDelta_eq_local_rank M hb t ha hξ

/-- The rank over an algebraic closure of the residue field computes the defect
for every lift of that point and every ordinary normalization. -/
theorem exists_spectralDelta (y : Y ⟶ A)
    (hy : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a)) : ∃ δ, IsSpectralDelta y δ := by
  have hn := (normalizationGeometricPoints.{u,0} Y A y hy).1
  let K (a : A) := AlgebraicClosure (A.residueField a)
  let M (a : A) := (hn (K a) (componentCountGeometricPoint a)).1.some
  refine ⟨fun a => Module.finrank (K a) (Defect.Sections (pullback.snd y
    (componentCountGeometricPoint a)) (M a).ξ), ?_⟩
  intro L _ _ b W ξ hξ
  obtain ⟨t, ht⟩ := exists_comp_componentCountGeometricPoint L b
  exact (rank_of_factorization (M _) (hy _ _) b (hy _ b) t ht hξ).symm

private theorem local_value {y : Y ⟶ A} {δ : A → ℕ} (hd : IsSpectralDelta y δ)
    (hy : ∀ (S : Scheme.{u}) (s : S ⟶ A), IsReducedCurveFamily (pullback.snd y s))
    {R : Type u} [CommRing R] [IsLocalRing R] (b : Spec (.of R) ⟶ A)
    (M : NormalizationFamily y b) (z : Spec (.of R)) :
    δ (b z) = Module.finrank R (Defect.Sections (pullback.snd y b) M.ξ) := by
  let K := AlgebraicClosure ((Spec (.of R)).residueField z)
  let t := componentCountGeometricPoint z
  obtain ⟨⟨N⟩, hN⟩ := (normalizationGeometricPoints.{u,0} Y A y (fun _ _ _ a => hy _ a)).1 K (t ≫ b)
  have h := (hd K (t ≫ b) _ N.ξ (hN N)).trans
    (serreDelta_eq_local_rank M (hy _ b) t (hy _ _) (hN N))
  rw [Scheme.Hom.comp_apply, componentCountGeometricPoint_closedPoint] at h
  exact h

/-- Pulling the universal family back to the local scheme at the special
point compares both values with one rank. -/
private theorem eq_of_specializes {y : Y ⟶ A} {δ : A → ℕ} (hd : IsSpectralDelta y δ)
    (hy : ∀ (S : Scheme.{u}) (s : S ⟶ A), IsReducedCurveFamily (pullback.snd y s))
    {p : B ⟶ A} {M : NormalizationFamily y p} (hM : M.IsUniversal)
    {b c : B} (hbc : b ⤳ c) : δ (p b) = δ (p c) := by
  obtain ⟨z, hz⟩ : b ∈ Set.range (B.fromSpecStalk c) := by rw [Scheme.range_fromSpecStalk]; exact hbc
  obtain ⟨N, _, _⟩ := hM.1 _ (B.fromSpecStalk c)
  have h := local_value (R := B.presheaf.stalk c) hd hy (B.fromSpecStalk c ≫ p) N
  have e := (h z).trans (h (IsLocalRing.closedPoint (B.presheaf.stalk c))).symm
  change δ (p (B.fromSpecStalk c z)) =
    δ (p (B.fromSpecStalk c (IsLocalRing.closedPoint (B.presheaf.stalk c)))) at e
  rwa [hz, Scheme.fromSpecStalk_closedPoint] at e

/-- A specialization-stable set that pulls back to a generalization-stable
set is the finite union of the closures of the relevant generic images. -/
private theorem closed_of_generic_images [AlgebraicGeometry.IsNoetherian B] (p : B ⟶ A)
    (hp : Function.Surjective p) (s : Set A)
    (hs : ∀ ⦃a b : A⦄, a ⤳ b → a ∈ s → b ∈ s)
    (ht : ∀ ⦃a b : B⦄, a ⤳ b → p b ∈ s → p a ∈ s) : IsClosed s := by
  let G := genericPoints B ∩ p ⁻¹' s
  have fin : G.Finite := (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset
    Set.inter_subset_left
  have he : s = ⋃ b ∈ G, closure ({p b} : Set A) := by
    ext a
    rw [Set.mem_iUnion₂]
    constructor
    · obtain ⟨b, rfl⟩ := hp a
      intro hb
      let C : irreducibleComponents B := ⟨_, irreducibleComponent_mem_irreducibleComponents b⟩
      have hg : (genericPoints.ofComponent C).1 ⤳ b :=
        (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent
      exact ⟨_, ⟨(genericPoints.ofComponent C).2, ht hg hb⟩,
        specializes_iff_mem_closure.mp (hg.map p.continuous)⟩
    · rintro ⟨b, hb, ha⟩
      exact hs (specializes_iff_mem_closure.mpr ha) hb.2
  rw [he]
  exact fin.isClosed_biUnion fun _ _ => isClosed_closure

private theorem surjective_of_geometric {p : B ⟶ A} (hp : BijectiveOnGeometricPoints p) :
    Function.Surjective p := by
  intro a
  let K := AlgebraicClosure (A.residueField a)
  obtain ⟨b, hb⟩ := (hp K).surjective (componentCountGeometricPoint a)
  refine ⟨b (IsLocalRing.closedPoint K), ?_⟩
  change b ≫ p = _ at hb
  rw [← Scheme.Hom.comp_apply, hb, componentCountGeometricPoint_closedPoint]

/-- Local constancy upstairs and finiteness downstairs do not require the
specialization inequality for the original family. -/
theorem locallyConstant [AlgebraicGeometry.IsNoetherian B] {y : Y ⟶ A} {δ : A → ℕ}
    (hd : IsSpectralDelta y δ)
    (hy : ∀ (S : Scheme.{u}) (s : S ⟶ A), IsReducedCurveFamily (pullback.snd y s))
    {p : B ⟶ A} {M : NormalizationFamily y p} (hM : M.IsUniversal) (hp : BijectiveOnGeometricPoints p) :
    IsLocallyConstant (fun b => δ (p b)) ∧ (Set.range δ).Finite := by
  have hc : IsLocallyConstant (fun b => δ (p b)) := by
    intro s
    apply isClosed_compl_iff.mp
    apply closed_of_generic_images (𝟙 B) (Function.surjective_id)
    · intro a b h
      change δ (p a) ∉ s → δ (p b) ∉ s
      rw [eq_of_specializes hd hy hM h]
      exact id
    · intro a b h
      change δ (p b) ∉ s → δ (p a) ∉ s
      rw [eq_of_specializes hd hy hM h]
      exact id
  refine ⟨hc, hc.range_finite.subset ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := surjective_of_geometric hp a
  exact ⟨b, rfl⟩

private theorem specialization (hs : SerreDeltaSpecializationStatement.{u})
    [AlgebraicGeometry.IsNoetherian A] {q : Y ⟶ X} {x : X ⟶ A}
    (h : IsGenericallyEtaleCurveCover q x) {δ : A → ℕ} (hd : IsSpectralDelta (q ≫ x) δ)
    {a b : A} (hab : a ⤳ b) : δ a ≤ δ b := by
  have hn := (normalizationGeometricPoints.{u,0} Y A (q ≫ x)
    (fun _ _ _ t => h.reducedCurveFamily t)).1
  let K := AlgebraicClosure (A.residueField a)
  let L := AlgebraicClosure (A.residueField b)
  obtain ⟨⟨M⟩, hM⟩ := hn K (componentCountGeometricPoint a)
  obtain ⟨⟨N⟩, hN⟩ := hn L (componentCountGeometricPoint b)
  have e := hd K _ _ M.ξ (hM M)
  have f := hd L _ _ N.ξ (hN N)
  rw [componentCountGeometricPoint_closedPoint] at e f
  rw [e, f]
  apply hs A X Y q x h K L _ _ _ _ _ _ (hM M) (hN N)
  rwa [componentCountGeometricPoint_closedPoint, componentCountGeometricPoint_closedPoint]

private theorem strata (hs : SerreDeltaSpecializationStatement.{u})
    [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    {q : Y ⟶ X} {x : X ⟶ A} (h : IsGenericallyEtaleCurveCover q x)
    {δ : A → ℕ} (hd : IsSpectralDelta (q ≫ x) δ)
    {p : B ⟶ A} {M : NormalizationFamily (q ≫ x) p}
    (hM : M.IsUniversal) (hp : BijectiveOnGeometricPoints p) (d : ℕ) :
    IsClosed {a | d ≤ δ a} ∧ IsLocallyClosed (deltaStratum (A := A) δ d) := by
  have hc (n : ℕ) : IsClosed {a | n ≤ δ a} := by
    apply closed_of_generic_images p (surjective_of_geometric hp)
    · exact fun _ _ hab ha => le_trans ha (specialization hs h hd hab)
    · intro a b hab hb
      change n ≤ δ (p a)
      rw [eq_of_specializes hd (fun _ t => h.reducedCurveFamily t) hM hab]
      exact hb
  have he : deltaStratum (A := A) δ d = {a | d ≤ δ a} ∩ {a | d + 1 ≤ δ a}ᶜ := by
    ext a
    simp only [deltaStratum, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    omega
  rw [he]
  exact ⟨hc d, (hc d).isLocallyClosed.inter (hc (d+1)).isOpen_compl.isLocallyClosed⟩

end SpectralNormalization

open SpectralNormalization

/-- The specialization inequality for finite flat curve covers suffices to
obtain the normalization and stratification assertions for spectral families. -/
def SpectralNormalizationReductionStatement : Prop :=
  SerreDeltaSpecializationStatement.{u} → SpectralNormalizationStatement.{u}

set_option maxHeartbeats 900000 in
/-- Construct the normalization space and its invariants, then use
specialization to close the upper levels on the original base. -/
theorem spectralNormalization_of_serreDeltaSpecialization :
    SpectralNormalizationReductionStatement.{u} := by
  intro hs k _ X A _ _ Y
  have : AlgebraicGeometry.IsNoetherian A.left := isNoetherian_of_locallyOfFiniteType A.hom
  obtain ⟨Y, _, f⟩ := Y
  intro π
  change Y ⟶ (family X A).left at π
  intro hπ h
  change π ≫ projection X A = f at hπ
  subst f
  let y := π ≫ projection X A
  have hy (S : Scheme.{u}) (s : S ⟶ A.left) : IsReducedCurveFamily (pullback.snd y s) :=
    h.reducedCurveFamily s
  have hn := normalizationGeometricPoints.{u,0} Y A.left y (fun _ _ _ a => hy _ a)
  constructor
  · intro K _ _ a
    obtain ⟨hr, hp, hd⟩ := geometric_curve h a
    exact ⟨hr, hp, hd, hn.1 K a⟩
  obtain ⟨B, p, M, hsep, hft, hqc, hM⟩ := normalizationModuli _ _ _ π (projection X A) h
  have : AlgebraicGeometry.IsNoetherian B := isNoetherian_of_locallyOfFiniteType p
  have hgeo := hn.2.1 B p M hM
  have hr := hy _ p
  have : IsFinite M.ξ := (simultaneousNormalizationFibers _ _ _ _ _ hr M.normalization).1
  have hproj := (Stacks.FiniteMorphismProjective.isProjective_of_isFinite M.ξ).comp hr.1
  obtain ⟨δ, hd⟩ := exists_spectralDelta y (fun _ _ _ a => hy _ a)
  obtain ⟨hl, hf⟩ := locallyConstant hd hy hM hgeo
  exact ⟨B, p, M, δ, hM, hr, hproj, hsep, hft, hqc, inferInstance, inferInstance, hgeo,
    component_count hr M.normalization, hd, hl, hf, strata hs h hd hM hgeo⟩

end Langlands.Ngo.Hitchin
