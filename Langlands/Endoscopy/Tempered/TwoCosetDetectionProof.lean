import Langlands.Endoscopy.Tempered.TwoCosetDetectionStatement
import Langlands.Endoscopy.Tempered.InvariantInductionProof
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Endoscopy.Tempered.TwoPieceInductionProof
import Langlands.Endoscopy.Tempered.CliffordRestrictionProof
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof

/-! # Detection by connected sections and their translates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction MeasureTheory HarmonicAnalysis Whittaker BaseChange

universe u v w i g r o a l q t z

/-- Surjectivity descends to the first summand since the same operator acts on both pieces. -/
private theorem first_surjective {V : Type t} {W : Type z}
    [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    (j : W →ₗ[ℂ] V) (e A : Module.End ℂ V) (T : Module.End ℂ W)
    (h : Function.Bijective (j.coprod (e ∘ₗ j))) (he : ∀ v, A (e v) = e (A v))
    (hj : A ∘ₗ j = j ∘ₗ T) (ha : Function.Surjective A) : Function.Surjective T := by
  intro y
  obtain ⟨v, hv⟩ := ha (j y)
  obtain ⟨⟨x, z⟩, rfl⟩ := h.2 v
  have hc (w : W) : A (j w) = j (T w) := LinearMap.congr_fun hj w
  refine ⟨x, congrArg Prod.fst (h.1 (a₁ := (T x, T z)) (a₂ := (y, 0)) ?_)⟩
  change A (j x + e (j z)) = j y at hv
  change j (T x) + e (j (T z)) = j y + e (j 0)
  rwa [map_zero, map_zero, add_zero, ← hc, ← hc, ← he, ← map_add]

/-- A second average does nothing when the outer automorphism is involutive. -/
private theorem avg_idem {H : Type g} [Group H] [TopologicalSpace H]
    (c : H ≃ₜ* H) (hinv : Function.Involutive c) (f : SchwartzBruhat H) :
    outerAverage c (outerAverage c f) = outerAverage c f := by
  have hs (x : H) : c.symm x = c x := c.injective ((c.apply_symm_apply x).trans (hinv x).symm)
  ext x
  change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (f x + f (c.symm x)) +
    (2 : ℂ)⁻¹ * (f (c.symm x) + f (c.symm (c.symm x)))) = (2 : ℂ)⁻¹ * (f x + f (c.symm x))
  rw [hs (c.symm x), c.apply_symm_apply]
  ring

namespace TablePlace.TwoCoset
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} (D : P.TwoCoset.{u,v,w,i,g,r,o,a,l,q})

include D in
/-- The conjugation relation and the square of the coset representative imply `c² = 1`. -/
private theorem involution : Function.Involutive P.c := by
  intro x
  apply Subtype.ext
  have h := congrArg (fun a => a * D.ε) (D.conj x)
  rw [mul_assoc, D.square, mul_one, mul_assoc, D.conj, ← mul_assoc, D.square, one_mul] at h
  exact h.symm

/-- Use the section identities on and off the open subgroup to intertwine the paired map
with the connected map via the inclusion by zero extension. -/
private theorem decompose {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M) (H : OpenSubgroup G)
    (ε : G) (hi : A.P ≤ H.toSubgroup) (ho : ε ∉ H) (hs : ε * ε = 1)
    (hc : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
    {w : A.Lift} (O : ParabolicModel.Operator π w) :
    let σ := twist A.half.toMonoidHom (π.comp A.project)
    let τ := twist A.half.toMonoidHom ((π.comp w.act.symm.toMonoidHom).comp A.project)
    let Y := smoothInduced (A.P.comap H.toSubgroup.subtype) (openSubgroupInducingRepresentation A.P H σ)
    ∀ (T : Y.IntertwiningMap Y),
    (∀ j : SectionIntertwiner A.P H σ, ExtendsInductionByZero A.P H σ j →
      ∀ F, (∀ h : H, O.extension (eval A.P τ (O.normalized (j F)) h) = eval _ _ (T F) h) ∧
        ∀ x, x ∉ H → eval A.P τ (O.normalized (j F)) x = 0) →
    ∃ j : SectionIntertwiner A.P H σ, ConjugatePieces H.toSubgroup ε (A.ind π) Y j ∧
      O.selfMap.toLinearMap ∘ₗ j.toLinearMap = j.toLinearMap ∘ₗ T.toLinearMap := by
  intro σ τ Y T ht
  obtain ⟨j, hj, h⟩ := twoPieceInduction A.P H ε hi ho hs hc σ
  refine ⟨j, ⟨h.1.injective, h.2.surjective⟩, ?_⟩
  apply LinearMap.ext
  intro F
  obtain ⟨inside, outside⟩ := ht j hj F
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change O.extension (eval A.P τ (O.normalized (j F)) x) = eval A.P σ (j (T F)) x
  by_cases hx : x ∈ H
  · exact (inside ⟨x, hx⟩).trans (hj.1 (T F) ⟨x, hx⟩).symm
  · rw [outside x hx, map_zero, hj.2 _ x hx]

/-- Apply the section decomposition with the half modulus already in the inducing action. -/
private theorem pieces (b : P.residualOcc) :
    ∃ j : SectionIntertwiner P.parabolic (P.B.group P.x).identity (P.twistAt b),
      ConjugatePieces P.H D.ε ((P.R.model P.p).ind (P.inducingAt b)) (P.piece b) j ∧
      (P.pairedAt b).selfMap.toLinearMap ∘ₗ j.toLinearMap = j.toLinearMap ∘ₗ (D.T b).toLinearMap :=
  decompose (P.R.model P.p) (P.B.group P.x).identity D.ε D.inside D.outside D.square D.cover
    (P.inducingAt b) (P.pairedAt b) (D.T b) (D.sections b)

/-- Restrict the trace of the zero extension and add the two conjugate contributions. -/
private theorem tracePieces {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (K : OpenSubgroup G) (μ : Measure G) [μ.IsHaarMeasure]
    [LocallyCompactSpace K.toSubgroup] [MeasurableSpace K.toSubgroup] [BorelSpace K.toSubgroup]
    (ν : Measure K.toSubgroup) [ν.IsHaarMeasure] (hv : ν = μ.comap ((↑) : K.toSubgroup → G))
    (ε : G) (c : K.toSubgroup ≃ₜ* K.toSubgroup)
    (hc : ∀ h : K.toSubgroup, (h : G) * ε = ε * (c h : G)) (hm : MeasurePreserving c ν ν)
    {V : Type t} [AddCommGroup V] [Module ℂ V] {W : Type z} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (Y : Representation ℂ K.toSubgroup W) (ha : IsAdmissible Y)
    (A : ρ.IntertwiningMap ρ) (T : Y.IntertwiningMap Y)
    (j : Y.IntertwiningMap (ρ.comp K.toSubgroup.subtype)) (hj : ConjugatePieces K.toSubgroup ε ρ Y j)
    (he : A.toLinearMap ∘ₗ j.toLinearMap = j.toLinearMap ∘ₗ T.toLinearMap) (f : SchwartzBruhat K.toSubgroup) :
    twistedDistribution μ ρ hρ A.toLinearMap (cosetTest K.toSubgroup K.isOpen 1 f) =
      2 * twistedDistribution ν Y ha T.toLinearMap (outerAverage c f) := by
  have hb : IsAdmissible (ρ.comp K.toSubgroup.subtype) :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup
      (Langlands.SmoothRep.of ρ hρ.1) hρ K
  rw [cosetRestriction K.toSubgroup K.isOpen μ ν hv ρ hρ hb, map_one]
  exact Restriction.pieces_trace ν hc hm ha hb j hj A.toLinearMap T.toLinearMap
    (fun v => Representation.IntertwiningMap.isIntertwining ρ ρ A ε v) he f

variable [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]

set_option maxHeartbeats 600000 in
/-- For each residual occurrence the two traces cancel the index in the table value. -/
private theorem table (f : SchwartzBruhat P.H) :
    P.R.value P.p P.z (P.extend f) = operatorSum P.haar P.piece D.adm D.T (outerAverage P.c f) := by
  unfold PacketTable.Transfers.Operators.value operatorSum
  rw [LinearMap.sum_apply, D.even]
  simp only [ECR.Kind.index, Nat.cast_ofNat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨j, hj, he⟩ := D.pieces b
  let d := (P.B.packet P.p.residual).toSupport b
  have heq := tracePieces (P.B.group P.x).identity (P.B.group P.x).haar P.haar rfl D.ε P.c
    D.conj D.preserves (P.R.ind P.p d) (P.R.adm P.p d) (P.piece b) (D.adm b)
    (P.pairedAt b).selfMap (D.T b) j hj he f
  exact (congrArg ((2 : ℂ)⁻¹ * ·) heq).trans (inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0) _)

omit [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] in
/-- The assumed surjectivity on the ambient induction descends at the distinguished index. -/
private theorem onto : Function.Surjective (D.T D.b₀) := by
  obtain ⟨j, hj, he⟩ := D.pieces D.b₀
  let ρ := (P.R.model P.p).ind (P.inducingAt D.b₀)
  let A := (P.pairedAt D.b₀).selfMap
  exact first_surjective j.toLinearMap (ρ D.ε) A.toLinearMap (D.T D.b₀).toLinearMap hj
    (fun v => Representation.IntertwiningMap.isIntertwining ρ ρ A D.ε v) he D.surj

end TablePlace.TwoCoset

/-- The table value is the connected trace sum on the outer average.
Some test fixed by averaging detects that value. -/
theorem twoCosetDetection : TwoCosetDetectionStatement.{u,v,w,i,g,r,o,a,l,q} := by
  intro P _ _ D
  refine ⟨fun f => ⟨?_, D.table f⟩, ?_⟩
  · rw [D.table, D.table, avg_idem P.c D.involution]
  · obtain ⟨f, _, hf, hn, _⟩ := invariantOperatorNonvanishing P.haar D.U D.χ P.piece D.adm D.T
      D.split D.b₀ D.line D.unique D.onto P.c D.d D.involution D.preserves D.stable D.fixes
    refine ⟨f, hf, ?_⟩
    rwa [D.table, hf]

end Langlands.Endoscopy.Tempered
