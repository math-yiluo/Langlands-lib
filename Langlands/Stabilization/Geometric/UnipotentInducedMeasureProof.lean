import Langlands.Stabilization.Geometric.UnipotentInducedMeasure
import Langlands.Stabilization.Geometric.UnipotentRadicalSupportProof
import Langlands.Stabilization.Geometric.OrbitalMeasureExpansionProof
import Langlands.Stabilization.Geometric.LeviOrbitProduct

/-! # From induced measures to a matrix of measured orbital integrals -/

noncomputable section

open Langlands.Global MeasureTheory Langlands.TraceFormula
open scoped CategoryTheory.MonObj NNReal Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent GeometricTests Ordinary.RationalTest OrbitalLift

attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact partTopology place_secondCountable place_locallyCompact
  component_secondCountable

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (I : LeviInduction A) {H : Type t} (Q : I.M.D.UnipotentLifts H)
    {hb : UnipotentBoundedStatement.{u}} (y : H)
    (R : UnipotentIndices.Ratios A.D (I.targetIndex Q y) hb A.T.arch)
    (N : I.RadicalMeasure Q y)

private theorem covers_cell (a : A.Z.domain A.V (A.G.indices A.V (I.targetIndex Q y)))
    (ha : I.embedding.HasOpenRadicalIntersection A.V (Q.rep y).i
      ((Q.rep y).s⁻¹ * (Q.rep y).x) (I.targetClass Q y a)) :
    ∃ b, IsConj (R.lifts.rep b).heightPoint a := by
  have hx : (I.M.G.component (Q.rep y).i).Unipotent ((Q.rep y).s⁻¹ * (Q.rep y).x) := by
    obtain ⟨u, hu, _, h⟩ := (Q.rep y).jordan.2
    rwa [h, inv_mul_cancel_left]
  obtain ⟨g, hu, d, had, hd⟩ := ha.exists_unipotent hx
  have he : d.val = A.G.rationalAt A.V (I.targetIndex Q y) g := eq_of_heq (Sigma.mk.inj hd).2
  obtain ⟨b, hb'⟩ := UnipotentIndices.covers (H := A.G) (S := A.V) (l := I.targetIndex Q y) hu
  obtain ⟨k, hk⟩ := isConj_iff.mp hb'
  obtain ⟨k', hk'⟩ := ((heightConjugacy A.G A.V).2 A.T.arch).2 A.Z _ k
  refine ⟨b, (had.trans (isConj_iff.mpr ⟨k', Subtype.ext ?_⟩)).symm⟩
  change MulAut.conj k'.val d.val = _
  rw [hk', he]
  exact hk

private theorem open_orbital (b : ↥(UnipotentIndices A.G A.V (I.targetIndex Q y)))
    (h : N.measure {a | IsConj (R.lifts.rep b).heightPoint a} ≠ 0) :
    I.embedding.HasOpenRadicalIntersection A.V (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x)
      (R.lifts.rep b).orbitalClass.val := by
  let j := A.G.indices A.V (I.targetIndex Q y)
  let := borel (A.Z.domain A.V j)
  let : BorelSpace ↥(A.Z.domain A.V j) := ⟨rfl⟩
  let : LocallyCompactSpace ↥(A.Z.domain A.V j) := (closed_domain A.Z A.V j).locallyCompactSpace
  let : SigmaFinite N.measure := N.finite
  let : SecondCountableTopology ↥(A.Z.domain A.V j) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let x : A.Z.domain A.V j := (R.lifts.rep b).heightPoint
  have hs := (conjugacyMeasure x N.measure N.invariant).2.1
  have : (ae (N.measure.restrict {a | IsConj x a})).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp h)
  obtain ⟨a, hxa, ha⟩ := ((ae_restrict_mem («μ» := N.measure) hs).and
    (ae_restrict_of_ae N.cells)).exists
  have hsub : I.targetClass Q y a ⊆ (R.lifts.rep b).orbitalClass.val := by
    rintro _ ⟨d, had, rfl⟩
    obtain ⟨k, hk⟩ := isConj_iff.mp ((show IsConj x a from hxa).trans had)
    refine ⟨1, k, ?_⟩
    rw [map_one, one_mul]
    exact congrArg (fun t => (⟨j, t⟩ : A.G.Points A.V)) (congrArg Subtype.val hk.symm)
  obtain ⟨P, U, p, l, i, hp, hl, he, hi, hcell⟩ := ha
  let (v : ↥A.V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
  exact ⟨P, U, p, l, i, hp, hl, he, hi, hcell.mono (interior_mono fun _ hz => hsub hz)⟩

private theorem coordinates_of_expansion {B : Type u} [Fintype B] (P : A.D.UnipotentLifts B)
    (c : B → ℂ) (hv : ∀ f g, I.constantTerm f g → OrbitalLift.value (Q.measure y) g =
      ∑ b, c b * OrbitalLift.value (P.measure b) f) (hI : I.SemisimpleSupport) :
    ∀ e ∈ A.D.Γunip, (Q.ratio y : ℂ) * I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) =
      ∑ b, c b * P.coord e b := by
  let m := I.M.D.orbital (Q.rep y).orbitalClass
  obtain ⟨p, hp⟩ := (unipotentInduction (A := A)).1.exists
  have heval (f : A.T.space) : ((Q.ratio y : ℂ) • I.indΓ m p).val f =
      ∑ b, c b * OrbitalLift.value (P.measure b) f := by
    obtain ⟨g, hg⟩ := I.exists_term f
    rw [← hv f g hg, (Q.realizes y).value_eq, ← I.evaluates f g hg m, finsum_eq_single _ p]
    · rfl
    · intro q hq
      have hz : I.indΓ m q = 0 := by
        by_contra hn
        exact hq (((hI m q hn).unipotent_iff.mp ((I.M.D.mem_Γunip_iff_part m).mp
          (Q.unip y))).unique hp)
      rw [hz]
      rfl
  rintro ⟨q, i⟩ he
  have eq : q = p := ((A.D.mem_Γunip_iff_part _).mp he).unique hp
  subst q
  have h := (unipotentMeasureCoordinates.{u,v,w,r,u} P c p hp).1
    ((Q.ratio y : ℂ) • I.indΓ m p)
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, LeviInduction.resΓ, m] using h.mp heval i

theorem unipotentInducedMeasure : UnipotentInducedMeasureStatement.{u,v,w,r,t} := by
  intro F _ _ A I H Q hb _ R N
  apply (show ∀ {p q : Prop}, (p → q) → p → p ∧ q from fun f h => ⟨h, f h⟩)
  · intro rows hI
    have hopen (y : H) (e : A.D.Γ) (he : e ∈ A.D.Γunip)
        (hn : I.resΓ e (I.M.D.orbital (Q.rep y).orbitalClass) ≠ 0) :
        ∃ c, A.D.orbital c = e ∧ I.embedding.HasOpenRadicalIntersection A.V
          (Q.rep y).i ((Q.rep y).s⁻¹ * (Q.rep y).x) c.val := by
      obtain ⟨c, hc, _, _, hrow⟩ := rows y
      have hne := mul_ne_zero (Q.ratio y).ne_zero hn
      rw [hrow hI e he] at hne
      obtain ⟨b, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hcb : c b ≠ 0 := fun hz => h (by rw [hz]; simp)
      refine ⟨((R y).lifts.rep b).orbitalClass, ?_,
        open_orbital I Q y (R y) (N y) b ((hc b).mp hcb)⟩
      by_contra hne'
      exact h (by simp [DistributionBasis.UnipotentLifts.coord, hne'])
    refine ⟨hopen, fun K hK => ?_⟩
    exact ((unipotentRadicalSupport.{u,v,w,r,t} (F := F)).2 K hK I Q hopen).2 hI
  · intro y
    let j := A.G.indices A.V (I.targetIndex Q y)
    let := borel (A.Z.domain A.V j)
    let : BorelSpace ↥(A.Z.domain A.V j) := ⟨rfl⟩
    let : LocallyCompactSpace ↥(A.Z.domain A.V j) := (closed_domain A.Z A.V j).locallyCompactSpace
    let : SigmaFinite (N y).measure := (N y).finite
    let : SecondCountableTopology ↥(A.Z.domain A.V j) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    let B := ↥(UnipotentIndices A.G A.V (I.targetIndex Q y))
    let x : B → A.Z.domain A.V j := fun b => ((R y).lifts.rep b).heightPoint
    have hd (b d : B) (h : IsConj (x b) (x d)) : b = d := by
      obtain ⟨k, hk⟩ := isConj_iff.mp h
      exact (UnipotentIndices.eq_iff b d).mpr (isConj_iff.mpr ⟨k.val, congrArg Subtype.val hk⟩)
    have hcov : ∀ᵐ a ∂(N y).measure, ∃ b, IsConj (x b) a :=
      (N y).cells.mono fun a ha => covers_cell I Q y (R y) a ha
    let m : ∀ b : B, QuotientMeasure (x b) := fun b => (R y).measure b
    obtain ⟨c, _, hc, htest⟩ := (orbitalMeasureExpansion.{u,u,0} (G := ↥(A.Z.domain A.V j))
      (N y).measure
      (N y).invariant x hd m).1 hcov
    have h (f : A.T.space) := htest (fun a => f.val ⟨j, a⟩)
      (fun i => ((R y).realizes i).integrable f)
    have hv (f g) (hg : I.constantTerm f g) : OrbitalLift.value (Q.measure y) g =
        ∑ b, ((c b : ℝ) : ℂ) * OrbitalLift.value ((R y).measure b) f :=
      ((N y).evaluates f g hg).trans (h f).2
    exact ⟨c, hc, fun f => (h f).1, hv,
      coordinates_of_expansion I Q y (R y).lifts (fun b => ((c b : ℝ) : ℂ)) hv⟩

end Langlands.Stabilization.Geometric
