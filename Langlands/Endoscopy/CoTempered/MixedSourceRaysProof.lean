import Langlands.Endoscopy.CoTempered.MixedSourceRays
import Langlands.Endoscopy.Classification.LocalPrincipalRoots
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction

/-! # Normalized lift expansions at the mixed source -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange MeasureTheory Filter
open MixedSourceDescent MixedSourceLevis
open scoped Classical
universe u v w i g r o a b d

namespace MixedSourceLevis

private theorem change_coset {G : Type g} {M : Type b}
    [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M]
    [NonarchimedeanGroup M] [LocallyCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (e : G ≃ₜ* M) (μ : Measure G) (K : OpenSubgroup M) (U : OpenSubgroup G)
    (hK : IsCompact (K : Set M)) (hU : IsCompact (U : Set G))
    (h : ∀ x, x ∈ U ↔ e x ∈ K) (t x : G) :
    Jacquet.DeepLevel.coset (μ.map e) K hK (e t) (e x) =
      Jacquet.DeepLevel.coset μ U hU t x := by
  have he : e ⁻¹' (K : Set M) = (U : Set G) := Set.ext fun v => (h v).symm
  have hm : (μ.map e).real (K : Set M) = μ.real (U : Set G) := by
    exact congrArg ENNReal.toReal ((Measure.map_apply (μ := μ) (f := e)
      e.continuous.measurable K.isOpen.measurableSet).trans (congrArg μ he))
  have hs : Hecke.haarScale (e t) = Hecke.haarScale t := by
    exact congrArg (fun c : NNReal => ((c : ℝ) : ℂ))
      (Aubert.General.modularCharacter_continuousMulEquiv e t)
  change Hecke.haarScale (e t) *
    Hecke.HeckeAlgebra.normalizedIndicator (μ.map e) K hK (e x * (e t)⁻¹) =
    Hecke.haarScale t * Hecke.HeckeAlgebra.normalizedIndicator μ U hU (x * t⁻¹)
  rw [hs, ← map_inv, ← map_mul, Hecke.HeckeAlgebra.normalizedIndicator_apply,
    Hecke.HeckeAlgebra.normalizedIndicator_apply, hm]
  by_cases hx : x * t⁻¹ ∈ U
  · rw [Set.indicator_of_mem ((h _).mp hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt (h _).mpr hx), Set.indicator_of_notMem hx]

private theorem at_level {G : LocalGroup.{g}} {M : LocalGroup.{b}}
    {θ : MulAut G.X} {τ : MulAut M.X} [NonarchimedeanGroup G.X] [NonarchimedeanGroup M.X]
    (P : Descent G θ M τ) (z : Subgroup.center M.X) {C : Set M.X}
    {φ : SchwartzBruhat M.X} {f : SchwartzBruhat G.X} {K : OpenSubgroup G.X}
    (hK : IsCompact (K : Set G.X)) (U : OpenSubgroup M.X) (hU : IsCompact (U : Set M.X))
    (hr : P.OnRay K φ z.val C) (hl : P.level K = U)
    (pieces : ∃ (S : Finset M.X) (a : M.X → ℂ), (∀ h ∈ S, φ h ≠ 0) ∧
      φ = ∑ h ∈ S, a h • Jacquet.DeepLevel.coset M.haar U hU h ∧
      f = ∑ h ∈ S, a h • (((P.chart.root (z.val * h) : ℂ)⁻¹) •
        Jacquet.DeepLevel.coset G.haar K hK (P.chart.i (z.val * h)))) :
    Nonempty (Expansion P z C φ f) := by
  subst U
  exact ⟨⟨K,hK,hU,hr,pieces⟩⟩

set_option maxHeartbeats 600000 in
private theorem ordinaryExpansion (hc : Jacquet.DeepLevel.DeepCosetsStatement.{g,g})
    {L : LocalGroup.{g}} [SecondCountableTopology (connected L).X]
    {P : Ordinary.{g,r} L} (Q : P.Constant) {ψ : SchwartzBruhat P.levi.X}
    (U : P.Level ψ) (hk : IsCompact (U.preimage : Set P.levi.X)) (n : ℕ) {T : Set P.levi.X}
    (hr : Q.data.OnRay U.data.K ψ (U.a.val ^ n) T) :
    letI := P.na
    letI : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
    Nonempty (Expansion Q.data (U.a ^ n) T ψ (U.lift n)) := by
  let := P.na
  let : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
  obtain ⟨S,c,hs,hψ,ht⟩ := hc (connected L).haar P.levi.haar U.data hk
  refine at_level Q.data (U.a ^ n) U.data.compact U.preimage hk hr ?_ ⟨S,c,hs,hψ,?_⟩
  · ext m
    change Q.data.chart.i m ∈ U.data.K ↔ (m : P.M).val ∈ U.data.K
    exact iff_of_eq (congrArg (· ∈ U.data.K) (Q.diagonal m))
  · refine (ht n).trans (Finset.sum_congr rfl fun h _ => ?_)
    have hw (m : P.M) : P.weight m =
        (HaarModulus.closedHalfCharacter P.U P.closed P.M P.h.levi_le_normalizer m : ℂˣ).val⁻¹ :=
      Units.val_inv_eq_inv_val _
    unfold Jacquet.DeepLevel.imageCoset
    erw [Q.root_eq, Q.diagonal, hw]
    rfl

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}

set_option maxHeartbeats 800000 in
private theorem cutExpansion (hc : Jacquet.DeepLevel.DeepCosetsStatement.{b,b})
    [NonarchimedeanGroup (D.gl x).glGroup.X]
    {s : Cuts x.G.degree} {P : CutLevi Y s} {φ : SchwartzBruhat P.M.X}
    (V : P.Level φ) (hk : IsCompact (V.preimage : Set P.M.X)) (n : ℕ) {C : Set P.M.X}
    (hr : P.data.OnRay V.ambient φ (V.a.val ^ n) C)
    (hroot : ∀ m, (P.data.chart.root m : ℂ) =
      (H.leviHalfModulus (Aubert.ActualCutComplex.shape s) (P.e m) : ℂˣ)) :
    letI := V.na
    Nonempty (Expansion P.data (V.a ^ n) C φ (V.lift n)) := by
  let := H.topology
  let := H.generalLinearNonarchimedean x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  let := V.na
  have hK : IsCompact (V.ambient : Set (D.gl x).glGroup.X) :=
    Y.target.symm.toHomeomorph.isCompact_preimage.mpr V.data.compact
  obtain ⟨S,c,hs,hφ,hf⟩ := hc ((D.gl x).glGroup.haar.map Y.target.symm) P.M.haar V.data hk
  refine at_level P.data (V.a ^ n) hK V.preimage hk hr ?_ ⟨S,c,hs,hφ,?_⟩
  · ext m
    change Y.target.symm (P.data.chart.i m) ∈ V.data.K ↔
      (Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier (P.e m) ∈ V.data.K
    rw [P.diagonal, Y.target.symm_apply_apply]
  · unfold CutLevi.Level.lift
    rw [hf n, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_smul]
    apply congrArg (c h • ·)
    let m := V.a.val ^ n * h
    have hw : P.weight m = (P.data.chart.root m : ℂ)⁻¹ := by
      rw [hroot]
      exact Units.val_inv_eq_inv_val _
    have ht : Y.target.symm (P.data.chart.i m) =
        (Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier (P.e m) := by
      rw [P.diagonal, Y.target.symm_apply_apply]
    ext t
    have he := change_coset Y.target.symm (D.gl x).glGroup.haar V.data.K V.ambient
      V.data.compact hK (fun _ => Iff.rfl) (P.data.chart.i m) t
    rw [ht] at he
    exact congrArg₂ (· * ·) hw he

end MixedSourceLevis

set_option maxHeartbeats 2600000 in
theorem mixedSourceRays : MixedSourceRaysStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro hd hj hb hf hc hc' hs hs' hdg hdo W _ _ K B D y x p _ E H Y F _ _ _ _ Z e P rows A pres rep trace rays
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let := H.generalLinearNonarchimedean x.G.degree
  let : NonarchimedeanGroup (D.gl x).glGroup.X :=
    NonarchimedeanGroup.nonarchimedean_of_emb Y.target.toMonoidHom Y.target.toHomeomorph.isOpenEmbedding
  let := (Z.ordinaryChart e (∅, false)).na
  let := Z.connected_secondCountable e
  obtain ⟨hG,hL,hM,hN,hlev⟩ := rays
  let := hG
  let := hL
  let O := fun (s : Cuts x.G.degree) (j : Indices.{u,max g b} x.G s) =>
    Z.ordinaryChart e (label x.G s j.down.val)
  let Q := fun (s : Cuts x.G.degree) (j : Indices.{u,max g b} x.G s) =>
    ordinaryDescent Z e (label x.G s j.down.val)
  have na (s : Cuts x.G.degree) (h : reflect s = s) :
      NonarchimedeanGroup (A.cut s h).M.X := by
    obtain ⟨V,_⟩ := hlev s h 0 (fun _ => 0)
    exact V.na
  have step := fun (s : Cuts x.G.degree) (h : reflect s = s) =>
    letI := na s h
    letI := hM s h
    letI := trace.leviCountable s h
    letI : ∀ j, NonarchimedeanGroup (O s j).levi.X := fun j =>
      inferInstanceAs (NonarchimedeanGroup (O s j).M)
    letI : ∀ j, (O s j).levi.haar.IsMulRightInvariant := fun j => hN s h j.down.val j.down.property
    letI : ∀ j, SecondCountableTopology (O s j).levi.X := fun j =>
      show SecondCountableTopology (O s j).M from
        Topology.IsEmbedding.subtypeVal.secondCountableTopology
    hd hb hf hc hc' hs hs' (F := F) (N := fun j => (O s j).levi)
      (A.cut s h).data (fun j => (Q s j).data) rows rep
  refine ⟨pres,?_,hj A pres ?_⟩
  · intro s h f t hm c hmem U hU
    exact (step s h).1 f (restrict (B.group x) t.val) hm (ULift.up ⟨c,hmem⟩) U hU
  · intro s h φ ψ hm
    obtain ⟨V,U,χ,hV,hU,he⟩ := hlev s h φ ψ
    refine ⟨V,U,χ,?_⟩
    filter_upwards [he] with n hn
    obtain ⟨C,T,hC,hT,hi,hd'⟩ := hn
    obtain ⟨X⟩ := cutExpansion hdg V hV n hC (trace.cutRoot s h)
    have X' := fun j => Classical.choice (ordinaryExpansion hdo (Q s j) (U j) (hU j) n (hT j))
    have transfer := (step s h).2 φ ψ (V.lift n) (fun j => (U j).lift n)
      (V.a ^ n) (fun j => (U j).a ^ n) (fun j => χ j ^ n) C T X X' hi hd' hm
    simp only [Units.val_pow_eq_pow_val] at transfer
    exact transfer

end Langlands.Endoscopy.CoTempered
