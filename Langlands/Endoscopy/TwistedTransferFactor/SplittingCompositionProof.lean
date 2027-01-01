import Langlands.Endoscopy.TwistedTransferFactor.SplittingComposition
import Langlands.Endoscopy.TwistedTransferFactor.SplittingFormulaProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.Endoscopy.TransferFactor.SplittingFactors

/-! # Semilinear composition for the corrected representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SplittingPath

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
  {X Y Z : SplittingFrame B θ i a} {σ τ : K ≃ₐ[F] K}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
private local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

private theorem root_mem [IsSepClosure F K] (X : SplittingFrame B θ i a) (j : d.rootIndex) :
    transportedRoot d X.e j ∈ rootFinset K i := by
  have hsq := ConjugatingIsoRoots.square d i X.h X.e X.conjugates
  have hR := IsRootDatumOf.torusTransport X.e (((BC).obj G).innerIso
    ((basePoints F K G).symm X.h)) hsq d.toSplitPinning.isRootDatum
  have he : Set.range (transportedRoot d X.e) = rootSet K i := hR.2.1
  rw [mem_rootFinset (he ▸ Set.finite_range _), ← he]
  exact Set.mem_range_self j

variable [Infinite K]

private theorem weight (P : SplittingPath X Y σ) (χ : splitCharacters F K T) :
    let δ : d.rootDatum.Aut := d.galoisAction σ
    (P.w.val * δ).weightEquiv (Y.e.hom ≫ χ) =
      X.e.hom ≫ characterLattice.galoisRepresentation F K T σ χ := by
  have h := Splitting.character_transport d X.maximal X.conjugates Y.conjugates σ
    (B.n P.w) P.t P.coset χ
  change P.w.val.weightEquiv
    (characterLattice.galoisRepresentation F K d.torus σ (Y.e.hom ≫ χ)) = _
  rw [h, ← (titsAction d.toSplitPinning B.n B.canonical).1 P.w]
  change (normalizingAut d.toSplitPinning.inclusion (B.n P.w)).inv ≫
    (normalizingAut d.toSplitPinning.inclusion (B.n P.w)).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]

private theorem mul_conjugate {H : Type*} [Group H] (r p q s t : H)
    (h : r * (s * t) = (p * s) * (q * t)) : r = p * (s * q * s⁻¹) := by
  apply mul_right_cancel (b := s * t)
  rw [h]
  group

private theorem label_criterion {H Γ M N : Type*} [Group H] [Group Γ]
    [AddCommGroup M] [AddCommGroup N]
    (f : H →* M ≃ₗ[ℤ] M) (hf : Function.Injective f) (g : Γ →* H)
    (ρ : Representation ℤ Γ N) (x y z : N → M) (hz : Function.Surjective z)
    (p q r : H) (s t : Γ)
    (hp : ∀ a, f (p * g s) (y a) = x (ρ s a))
    (hq : ∀ a, f (q * g t) (z a) = y (ρ t a))
    (hr : ∀ a, f (r * g (s * t)) (z a) = x (ρ (s * t) a)) :
    r = p * (g s * q * (g s)⁻¹) := by
  apply mul_conjugate r p q (g s) (g t)
  rw [← map_mul]
  apply hf
  rw [map_mul f (p * g s)]
  apply LinearEquiv.ext
  intro m
  obtain ⟨a, rfl⟩ := hz m
  change _ = f (p * g s) (f (q * g t) (z a))
  rw [hr, hq, hp, map_mul ρ, Module.End.mul_apply]

private theorem labels (P : SplittingPath X Y σ) (Q : SplittingPath Y Z τ)
    (R : SplittingPath X Z (σ * τ)) :
    let δ : d.rootDatum.Aut := d.galoisAction σ
    R.w.val = P.w.val * (δ * Q.w.val * δ⁻¹) := by
  exact label_criterion (RootPairing.Equiv.weightHom d.rootDatum)
    (RootPairing.Equiv.weightHom_injective d.rootDatum) d.galoisAction
    (characterLattice.galoisRepresentation F K T)
    (fun χ => X.e.hom ≫ χ) (fun χ => Y.e.hom ≫ χ) (fun χ => Z.e.hom ≫ χ)
    (fun x => ⟨Z.e.inv ≫ x, Iso.hom_inv_id_assoc _ _⟩) P.w.val Q.w.val R.w.val σ τ
    (weight P) (weight Q) (weight R)

private theorem ambient (P : SplittingPath X Y σ) :
    affinePointsTarget T.toGrp i (CommAlgCat.of F K) P.value =
      X.h * Splitting.factor d B.n (a ∘ transportedRoot d X.e) P.w * (σ • Y.h)⁻¹ :=
  (splittingFormula P).2.1

private theorem factors [IsSepClosure F K] (hB : B.GaloisEquivariant)
    (P : SplittingPath X Y σ) (Q : SplittingPath Y Z τ)
    (R : SplittingPath X Z (σ * τ)) :
    Splitting.factor d B.n (a ∘ transportedRoot d X.e) P.w *
      σ • Splitting.factor d B.n (a ∘ transportedRoot d Y.e) Q.w =
        Splitting.factor d B.n (a ∘ transportedRoot d X.e) R.w := by
  obtain ⟨v, hv, hn⟩ := hB σ Q.w
  have he : R.w = P.w * (show d.rootDatum.weylGroup from v) :=
    Subtype.ext ((labels P Q R).trans (congrArg (P.w.val * ·) hv.symm))
  let A := a ∘ transportedRoot d X.e
  let C (j : d.rootIndex) := A (P.w.val.indexEquiv j)
  have hC (j : d.rootIndex) : C ((d.galoisAction σ).indexEquiv j) =
      Units.map σ.toMonoidHom ((a ∘ transportedRoot d Y.e) j) := by
    apply Units.ext
    have hg := Y.data.galois σ (transportedRoot d Y.e j) (root_mem Y j)
    rw [(splittingFormula P).1 j] at hg
    exact hg
  have hA (j : d.rootIndex) : A (d.rootDatum.reflectionPerm j j) = -A j := by
    unfold A Function.comp
    rw [Splitting.transported_neg]
    exact Units.ext (X.data.neg _ (root_mem X j))
  rw [Splitting.smul_factor d B.rational B.n σ Q.w v hv hn _ C hC, he]
  exact Splitting.factor_mul d B.n B.canonical A C hA P.w v
    ((titsAction d.toSplitPinning B.n B.canonical).1 P.w) (fun _ => rfl)

end SplittingPath

theorem splittingComposition : SplittingCompositionStatement.{u} := by
  intro F K _ _ _ _ G _ _ T d α B θ i a X Y Z σ τ P Q R
  have : IsSepClosed K := ‹IsSepClosure F K›.sep_closed
  have : Infinite K := infinite_of_isSepClosed K
  refine ⟨SplittingPath.labels P Q R, fun hB => Splitting.target_injective X.maximal ?_⟩
  rw [map_mul, ← Splitting.smul_target, SplittingPath.ambient R, SplittingPath.ambient P,
    SplittingPath.ambient Q, ← SplittingPath.factors hB P Q R,
    smul_mul', smul_mul', smul_inv', mul_smul]
  group

end Langlands.Endoscopy.TwistedTransferFactor
