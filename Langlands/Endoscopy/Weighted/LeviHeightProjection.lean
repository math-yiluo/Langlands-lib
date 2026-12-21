import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.Endoscopy.Weighted.RealCoroots
import Langlands.GroupScheme.Rational.CharacterBaseChange

/-! # Orthogonal projection and evaluation of rational Levi characters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviHeight
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Submodule
open scoped CategoryTheory.MonObj

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] {D : BasedDatum} {S : Set D.I}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (P : GaloisPinningData F (SeparableClosure F) M)
    (L : LeviCoordinates P.toSplitPinning D S)
    {Γ : Type v} [Group Γ] {ρ : Γ →* D.datum.Aut}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Evaluate the restricted character on the entire real apartment. -/
def characterForm (χ : rationalCharacters M) : V →ₗ[ℝ] ℝ where
  toFun v := e v (ratMap D.X (restrict P L χ))
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem restrict_coroot (χ : rationalCharacters M) {i : D.I} (hi : i ∈ S) :
    D.datum.toLinearMap (restrict P L χ) (D.datum.coroot i) = 0 := by
  obtain ⟨a, ha⟩ := L.index.surjective ⟨i, hi⟩
  rw [← show (L.index a).val = i from congrArg Subtype.val ha, ← L.pairing]
  let p := P.toSplitPinning
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨n, σ, hn, hσ⟩ := p.isRootDatum.2.2 a
  let n' : normalizerPoints p.inclusion := ⟨n, σ, hn⟩
  have hn' : normalizingAut p.inclusion n' = σ :=
    (isNormalizingPoint_normalizingAut p.inclusion n').unique p.inclusion hn
  have hw : L.weight (restrict P L χ) = torusCharacterRestrict p.inclusion
      (rationalCharacters.baseChange (algebraBaseMap F (SeparableClosure F)) χ) :=
    (LeviHeightProof.weight_restrict P L χ).trans
      (characterLattice.baseChange_torusCharacterRestrict _ _ _)
  have hf : p.rootDatum.reflection a (L.weight (restrict P L χ)) = L.weight (restrict P L χ) := by
    rw [hw, ← hσ, ← hn']
    exact weylAction_torusCharacterRestrict _ _ _
  rw [RootPairing.reflection_apply, sub_eq_self] at hf
  have h := congrArg (p.rootDatum.coroot' a) hf
  rw [map_smul, map_zero, show p.rootDatum.coroot' a (p.rootDatum.root a) = 2 from
    p.rootDatum.coroot_root_two a, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

variable [LocallyOfFiniteType M.X.hom]
    (proj : Gal(SeparableClosure F/F) →* Γ) (hp : Function.Surjective proj)
    (hg : ∀ (σ : Gal(SeparableClosure F/F)) (x : D.X),
      (P.galoisAction σ).weightEquiv (L.weight x) = L.weight ((ρ (proj σ)).weightEquiv x))

include hp hg in
theorem restrict_fixed (χ : rationalCharacters M) (g : Γ) :
    (ρ g).weightEquiv (restrict P L χ) = restrict P L χ := by
  obtain ⟨σ, rfl⟩ := hp g
  apply L.weight.injective
  rw [LeviHeightProof.weight_rho P L proj ρ hg, LeviHeightProof.weight_restrict,
    characterLattice.galoisRepresentation_baseChange]

include hp hg in
theorem restrict_relations (χ : rationalCharacters M) {y : D.Y} (hy : y ∈ centerRelations D ρ S) :
    D.datum.toLinearMap (restrict P L χ) y = 0 := by
  let K := LinearMap.ker (D.datum.toLinearMap (restrict P L χ))
  have h : centerRelations D ρ S ≤ K.toAddSubgroup := by
    apply show _ ≤ K from sup_le (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨g, z, rfl⟩
      change D.datum.toLinearMap (restrict P L χ) (z - (ρ g).coweightEquiv.symm z) = 0
      rw [map_sub, sub_eq_zero]
      have ht := (ρ g).toLinearMap_weightEquiv (restrict P L χ) ((ρ g).coweightEquiv.symm z)
      rw [restrict_fixed P L proj hp hg, LinearEquiv.apply_symm_apply] at ht
      exact ht.symm
    · rintro _ ⟨i, hi, rfl⟩
      exact restrict_coroot P L χ hi
  exact h hy

variable [FiniteDimensional ℝ V] {e}
include hp hg in
theorem characterForm_orthogonal (he : InvariantFrame ρ e) (χ : rationalCharacters M) :
    (fixedFlat e ρ S)ᗮ ≤ LinearMap.ker (characterForm P L e χ) := by
  rw [← InvariantFrame.relation_space he S, baseChange_span, map_span, Set.image_image,
    Set.image_image]
  apply span_le.mpr
  rintro _ ⟨y, hy, rfl⟩
  change e (InvariantFrame.vector e y) (ratMap D.X (restrict P L χ)) = 0
  rw [InvariantFrame.eval_vector, restrict_relations P L proj hp hg χ hy, Int.cast_zero]

include hp hg in
/-- With an invariant metric, projection to the fixed Levi flat preserves each
rational character evaluation. -/
theorem eval_projection (he : InvariantFrame ρ e) (v : V) (χ : rationalCharacters M) :
    eval P L ρ e ((fixedFlat e ρ S).orthogonalProjectionOnto v) χ =
      e v (ratMap D.X (restrict P L χ)) := by
  have hz := characterForm_orthogonal P L proj hp hg he χ
    (sub_starProjection_mem_orthogonal (K := fixedFlat e ρ S) v)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  exact hz.symm

end Langlands.Endoscopy.Weighted.LeviHeight
