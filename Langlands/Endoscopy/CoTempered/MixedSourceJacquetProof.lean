import Langlands.Endoscopy.CoTempered.MixedSourceJacquet
import Langlands.Endoscopy.Classification.LocalPrincipalJacquetProof
import Langlands.Endoscopy.Classification.LocalPrincipalLiftsProof

/-! # Principal Jacquet transfer with arbitrary input key -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable
open MeasureTheory HarmonicAnalysis TwistedAubert BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace MixedSourceLevis
open PrincipalCuts AubertFamily Aubert.ActualCutComplex
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    {s : Cuts x.G.degree}

/-- At a fixed cut, the unsigned diagonal block acts on classes by the input operator. -/
private theorem single_mk (hs : reflect s = s) (v : Y.X.A) :
    jacquetOperator Y s ((Aubert.ActualCutComplex.shape s).jacquetMk (action H Y.X.A) v) =
      (Aubert.ActualCutComplex.shape s).jacquetMk (action H Y.X.A) (Y.X.T v) := by
  let V := fun t : Cuts x.G.degree =>
    (Aubert.ActualCutComplex.shape t).JacquetModule (action H Y.X.A)
  have he (t : Cuts x.G.degree) (e : t = s) :
      LinearMap.single ℂ V s
        ((Aubert.ActualCutComplex.shape s).jacquetMk (action H Y.X.A) v) t =
      (Aubert.ActualCutComplex.shape t).jacquetMk (action H Y.X.A) v := by
    subst t
    simp
  change coefficient H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m s
    (LinearMap.single ℂ V s ((Aubert.ActualCutComplex.shape s).jacquetMk (action H Y.X.A) v)
      (reflect s)) = _
  rw [he _ hs]
  rfl

set_option maxHeartbeats 750000 in
private theorem eventual_input (ht : Jacquet.DeepTranslateStatement.{b,b,max b d,max b d})
    (hs : reflect s = s) {P : CutLevi Y s} {φ : SchwartzBruhat P.M.X} (C : P.Level φ) :
    ∀ᶠ n : ℕ in atTop, Y.inputTrace (C.lift n) =
      P.jac (Hecke.TestFunction.leftTranslate (C.a.val ^ n) φ) := by
  let := H.topology
  let := H.generalLinearNonarchimedean x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  let := C.na
  let S := Aubert.ActualCutComplex.shape s
  let ρ := action H Y.X.A
  let μ := (D.gl x).glGroup.haar.map Y.target.symm
  -- Identify the kernel through the equivalence with the coinvariant quotient.
  have hk : LinearMap.ker (S.jacquetMk ρ) = Jacquet.relations ρ
      (S.unipotentSubgroup E.Carrier) := by
    rw [← Jacquet.ker_mk]
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← S.jacquetModuleEquiv_mk]
    exact (map_eq_zero_iff _ (S.jacquetModuleEquiv ρ).injective).symm
  have he := ht μ P.M.haar C.data ρ
    (glFiniteLengthAdmissibility E H x.G.degree Y.X.A Y.X.finite) _ P.adm
    (S.jacquetMk ρ) Y.X.T.toLinearMap (jacquetOperator Y s) (S.jacquetMk_surjective ρ) hk
    (fun m v => H.normalizedJacquet_mk_eq_inv_halfModulus S ρ (P.e m) v)
    (fun v => (single_mk hs v).symm)
  filter_upwards [he] with n hn
  have hp : Hecke.TestFunction.pullback Y.target.toHomeomorph (C.lift n) =
      C.data.lift μ P.M.haar n := by
    ext y
    change C.data.lift μ P.M.haar n (Y.target.symm (Y.target y)) = _
    rw [Y.target.symm_apply_apply]
  exact (congrArg (twistedDistribution μ ρ
    (glFiniteLengthAdmissibility E H x.G.degree Y.X.A Y.X.finite) Y.X.T.toLinearMap) hp).trans hn

end MixedSourceLevis
open MixedSourceLevis PrincipalCuts GLComparison.CentralTrace

set_option maxHeartbeats 2000000 in
theorem mixedSourceJacquet : MixedSourceJacquetStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D y x p _ E H Y Z e A hp hd s hs v hv φ ψ h
  obtain ⟨C, C', χ, hm⟩ := hd s hs φ ψ h
  let L := B.group x
  let t := fun n : ℕ => ∑ w, ((χ w : ℂ) ^ n) • (C' w).lift n
  let T : ℕ → B.S.ConnectedTest (B.P x).group := fun n =>
    ⟨SchwartzBruhat.extendZero L.identity.isOpen (t n), fun y hy =>
      SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen (t n) hy⟩
  let F := fun n : ℕ => (A.cut s hs).jac (Hecke.TestFunction.leftTranslate (C.a.val ^ n) φ)
  let G := fun (π : B.S.Irr (B.P x).group) (w : Indices.{u,max g b} x.G s) (n : ℕ) =>
    v π * ((χ w : ℂ) ^ n * (Z.ordinaryChart e (label x.G s w.down.val)).jac π
      (Hecke.TestFunction.leftTranslate ((C' w).a.val ^ n) (ψ w)))
  have hF : Sequence.{max b d} F :=
    twisted (A.cut s hs).M.haar _ (A.cut s hs).adm (jacquetOperator Y s) C.a φ
  have hG : ∀ π w, Sequence.{r} (G π w) := fun π w =>
    weighted (ordinary (Z.ordinaryChart e (label x.G s w.down.val)) π (C' w).a (ψ w)) (v π) (χ w)
  -- First take a common depth over the embeddings for a fixed irreducible.
  have hπ : ∀ π : B.S.Irr (B.P x).group, ∀ᶠ n : ℕ in atTop,
      v π * B.S.theta _ π (T n).val = ∑ w, G π w n := by
    intro π
    have hθ := eventually_all.mpr (fun w => Ordinary.eventual_theta Jacquet.deepTranslate π (C' w))
    filter_upwards [hθ] with n hn
    let θ : SchwartzBruhat (connected L).X →ₗ[ℂ] ℂ :=
      (L.theta π).comp (SchwartzBruhat.extendZero L.identity.isOpen)
    change v π * θ (t n) = _
    unfold t
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (fun z => v π * ((χ w : ℂ) ^ n * z)) (hn w)
  -- Only the irreducibles in the support of the virtual character need a common bound.
  have hev : ∀ᶠ n in atTop, F n = ∑ π ∈ v.support, ∑ w, G π w n := by
    have hall := (eventually_all_finset v.support).mpr (fun π _ => hπ π)
    filter_upwards [hm, eventual_input Jacquet.deepTranslate hs C, hall] with n hn htn hon
    have hmatch : (D.L x).matching (D.L x).principal (C.lift n) (T n) := by
      apply (hp _ _).mpr
      have hr : restrict L (T n).val = t n := by
        ext y
        exact SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen (t n) y
      rw [hr]
      exact hn
    unfold F
    rw [← htn, hv _ _ hmatch]
    simp only [ECR.Spectrum.realize, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl hon
  -- Recover the trace identity at zero without assuming matching of the lifts there.
  have hz := at_zero hF (sums v.support _ fun π => sums Finset.univ _ (hG π)) hev
  rw [Finset.sum_comm] at hz
  simpa only [F, G, pow_zero, Hecke.TestFunction.leftTranslate_one, one_mul,
    Ordinary.jacSum, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz

end Langlands.Endoscopy.CoTempered
