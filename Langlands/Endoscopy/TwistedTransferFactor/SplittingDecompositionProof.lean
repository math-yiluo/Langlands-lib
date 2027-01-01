import Langlands.Endoscopy.TwistedTransferFactor.SplittingDecomposition
import Langlands.Endoscopy.TwistedTransferFactor.SplittingFormulaProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.Rational.TorusConjugatorGaloisCocycle
import Langlands.GroupScheme.Rational.SteinbergCyclicGauge
import Langlands.GroupScheme.Reductive.RootDatumWeylProof

/-! # Construction of splitting paths over a separable closure -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor GaloisPointComparison

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace SplittingPath

private theorem right_coset {K : Type u} [Field K] {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] (p : SplitPinning H)
    (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion)
    (hn : IsCanonicalTitsSection p n) (m : normalizerPoints p.inclusion) :
    ∃ w t, m.val = (n w).val * rationalPoints.map p.inclusion t := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have hm : weylAction p.inclusion m ∈ weylImage p.inclusion := ⟨m, rfl⟩
  rw [(weylGroup K H p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
    p.isMaximalTorus p.rootIndex p.rootDatum p.isRootDatum).1] at hm
  obtain ⟨w, hw, h⟩ := hm
  let u : p.rootDatum.weylGroup := ⟨w, hw⟩
  have he : weylAction p.inclusion m = weylAction p.inclusion (n u) :=
    h.symm.trans ((titsAction p n hn).1 u).symm
  obtain ⟨t, ht⟩ := SplitPinning.exists_torus_mul_of_weylAction_eq (p := p) m⁻¹ (n u)⁻¹
    (by rw [map_inv, map_inv, he])
  change m.val⁻¹ = rationalPoints.map p.inclusion t * (n u).val⁻¹ at ht
  refine ⟨u, (show rationalPoints p.torus.toGrp from t)⁻¹, ?_⟩
  rw [map_inv, ← inv_inj, ht, mul_inv_rev, inv_inv]

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
  {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
private local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem conjugate (σ : K ≃ₐ[F] K) (h : affinePoints G (CommAlgCat.of F K)) :
    rationalConjugate F K G σ ((basePoints F K G).symm h) =
      (basePoints F K G).symm (σ • h) := by
  apply rationalConjugate_eq_of_fst
  rw [← Splitting.basePoints_left, ← Splitting.basePoints_left,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rfl

private theorem exists_path [IsSepClosure F K] (X Y : SplittingFrame B θ i a) (σ : K ≃ₐ[F] K) :
    Nonempty (SplittingPath X Y σ) := by
  have hx := ConjugatingIsoRoots.square d i X.h X.e X.conjugates
  have hy := ConjugatingIsoRoots.square d i Y.h Y.e Y.conjugates
  have hxy := inv_mul_mem_normalizerPoints_of_transporters hy hx
  have hyy := inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters F K
    d.inclusion i σ hy
  rw [conjugate] at hyy
  have hm : (basePoints F K G).symm (X.h⁻¹ * (σ • Y.h)) ∈
      normalizerPoints d.toSplitPinning.inclusion := by
    have hh := (normalizerPoints d.toSplitPinning.inclusion).mul_mem hxy hyy
    rw [mul_assoc, mul_inv_cancel_left] at hh
    rw [map_mul, map_inv]
    exact hh
  obtain ⟨w, t, ht⟩ := right_coset d.toSplitPinning B.n B.canonical ⟨_, hm⟩
  refine ⟨⟨w, t, ?_⟩⟩
  have eq := congrArg (basePoints F K G) ht
  rw [Subtype.coe_mk, MulEquiv.apply_symm_apply, map_mul] at eq
  exact eq

private theorem unique_path [Infinite K] (X Y : SplittingFrame B θ i a) (σ : K ≃ₐ[F] K) :
    Subsingleton (SplittingPath X Y σ) := by
  constructor
  intro P Q
  have hw := ((splittingFormula P).2.2.1 Q rfl).1
  have ht : P.t = Q.t := by
    have h := P.coset.symm.trans Q.coset
    rw [hw, mul_right_inj] at h
    let : Mono d.toSplitPinning.inclusion.hom.hom.left := d.toSplitPinning.isMaximalTorus.2.1.mono
    let : Mono d.toSplitPinning.inclusion.hom.hom := Over.mono_of_mono_left _
    apply (cancel_mono d.toSplitPinning.inclusion.hom.hom).mp
    exact (basePoints F K G).injective h
  cases P
  cases Q
  congr

end SplittingPath

theorem splittingDecomposition : SplittingDecompositionStatement.{u} := by
  intro F K _ _ _ _ G _ _ T d α B θ i a X Y
  have : IsSepClosed K := ‹IsSepClosure F K›.sep_closed
  have : Infinite K := infinite_of_isSepClosed K
  refine ⟨fun σ => ⟨SplittingPath.exists_path X Y σ, SplittingPath.unique_path X Y σ⟩, ?_⟩
  intro P
  have h := (IsLocallyConstant.iff_eventually_eq _).mp
    (LocalDuality.InnerFormGalois.isLocallyConstant_smul Y.h)
  constructor
  · exact (IsLocallyConstant.iff_eventually_eq _).mpr fun σ =>
      (h σ).mono fun τ ht => ((splittingFormula (P τ)).2.2.1 (P σ) ht).1
  · exact (IsLocallyConstant.iff_eventually_eq _).mpr fun σ =>
      (h σ).mono fun τ ht => ((splittingFormula (P τ)).2.2.1 (P σ) ht).2

end Langlands.Endoscopy.TwistedTransferFactor
