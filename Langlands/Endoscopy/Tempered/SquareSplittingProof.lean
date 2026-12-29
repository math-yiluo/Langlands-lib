import Langlands.Endoscopy.Tempered.SquareSplittingStatement
import Langlands.Endoscopy.TransferFactor.ADataChangeValueProof
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.Torus.WeylImageFinite

/-! # Rational squares give a coboundary in the splitting invariant -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Classical _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open LocalDuality Rigid TwistedConjugacy ADataChange AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

namespace KernelRows

set_option backward.isDefEq.respectTransparency false

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (hG : IsConnectedReductive G) (a : AlgebraicFundamentalGroup.Choice F G)
  [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
  (d : GaloisPinningData F K a.cover)

include hG

/-- The transport is used only for its root bijection, gauge and lifted coroots.
Taking the trivial dual element lets every root belong to the comparison set. -/
private theorem transport_all
    {h : affinePoints a.cover (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus}
    (he : IsConjugatingIso d a.scInclusion h e) :
    ∃ RH, Nonempty (Transport a d e 1 RH) := by
  have : Smooth G.X.hom := hG.smooth
  have hi := a.isMaximal
  have hmax := (maximalTorusBaseChange F K G a.torus a.inclusion hi.1 hi.2.1).mp hi
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus hi.1
  obtain ⟨I, _, P, hP, _⟩ := rootDatumExistence K _
    (hG.baseChange_fieldPoint (algebraBaseMap F K)) _ hsplit _ hmax
  have hci : IsClosedImmersion
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom.left := hmax.2.1
  have : Finite (weylImage (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)) :=
    splitTorusWeylImageFinite K _ _ hsplit _ hci
  let := Fintype.ofFinite I
  refine ⟨Finset.univ.image P.root,
    exists_transport a d e P scRootPullback conjugatingIsoRoots hG hP ⟨?_, ?_⟩ ?_ he⟩
  · intro σ χ ν
    rw [hP.1]
    exact latticePairing_galoisRepresentation F K a.torus σ χ ν
  · intro σ i
    exact ⟨_, (IsRootDatumOf.galoisRootIndexEquiv_root F K a.inclusion hP σ i).symm,
      (IsRootDatumOf.galoisRootIndexEquiv_coroot F K a.inclusion hP σ i).symm⟩
  · intro i
    exact iff_of_true rfl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1000000 in
private theorem splitting_mul_sq (A : splitCharacters F K a.torus → Kˣ)
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (v : ℂˣ) (r : Fˣ)
    (hv : IsDeltaIValue F K a d A sT v) :
    IsDeltaIValue F K a d (fun α => Units.map (algebraMap F K : F →* K) r ^ 2 * A α) sT v := by
  obtain ⟨hd, ha, B, _, κ, hB, ⟨z, hz, ⟨t, e, he, hw⟩, rfl⟩, hκ, hv⟩ := hv
  obtain ⟨_, ⟨m⟩⟩ := transport_all hG a d he
  let b := Units.map (algebraMap F K : F →* K) r
  have hb (σ : K ≃ₐ[F] K) : σ (b : K) = (b : K) := σ.commutes (r : F)
  let A' := fun α => b ^ 2 * A α
  let B' := fun α => b ^ 2 * B α
  have ha' : IsADatum (characterLattice.galoisRepresentation F K a.torus)
      (rootFinset K a.inclusion) A' := by
    constructor
    · intro σ α hα
      simp only [A', Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hb, ha.galois σ α hα]
    · intro α hα
      simp only [A', Units.val_mul, ha.neg α hα, mul_neg]
  have hB' : ∀ α ∈ rootFinset K a.inclusion, B' (pull a K α) = A' α :=
    fun α hα => congrArg (b ^ 2 * ·) (hB α hα)
  let D := m.family ha ha'
  have ho := open_kernel (K := K) a
  have hD : D.changeClass m.gauge ho = 1 := by
    apply D.class_eq_one_of_factor m.gauge ho (d := fun _ => b)
    · intro σ _ _
      exact Units.ext (hb σ).symm
    · intro α _
      change b ^ 2 * A α / A α = b * b
      rw [mul_div_cancel_right, sq]
  refine ⟨hd, ha', B', lcClass z hz * D.changeClass m.gauge ho, κ, hB', ?_, hκ, ?_⟩
  · refine ⟨mulCocycle z (D.z m.gauge), hz.mul (D.lc m.gauge ho), ⟨t, e, he, ?_⟩, rfl⟩
    intro σ
    obtain ⟨w, n, u, hn, hu, heq⟩ := hw σ
    refine ⟨w, n, u, hn, hu, ?_⟩
    change affinePointsTarget _ a.scInclusion _ (z.val σ * (D.z m.gauge).val σ) = _
    rw [mul_comm (z.val σ), map_mul, heq, m.part_change ha ha' hB hB', map_mul]
    simp only [D, mul_assoc]
  · rwa [hD, mul_one]

end KernelRows

theorem squareSplitting : SquareSplittingStatement.{u} := by
  intro F K _ _ _ _ _ _ _ G _ hG a _ _ d A sT v r
  refine ⟨fun hv => ?_, KernelRows.splitting_mul_sq hG a d A sT v r⟩
  have h := KernelRows.splitting_mul_sq hG a d _ sT v r⁻¹ hv
  simpa only [map_inv, inv_pow, inv_mul_cancel_left] using h

end Langlands.Endoscopy.Tempered
