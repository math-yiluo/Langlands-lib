import Langlands.Endoscopy.Classification.LocalPrincipalLifts
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.Jacquet.DeepTranslateProof

/-! # Character identities on simultaneous deep lifts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis TwistedAubert BaseChange Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts.Ordinary
variable {L : LocalGroup.{g}} {P : Ordinary.{g,r} L}

theorem eventual_theta (ht : Jacquet.DeepTranslateStatement.{g,g,r,r})
    (π : LocalGroup.Irr.{g,r} L) {f : SchwartzBruhat P.levi.X} (C : P.Level f) :
    ∀ᶠ n : ℕ in atTop,
      L.theta π (SchwartzBruhat.extendZero L.identity.isOpen (C.lift n)) =
        P.jac π (Hecke.TestFunction.leftTranslate (C.a.val ^ n) f) := by
  let := P.na
  let := P.haar
  let := P.closedM.locallyCompactSpace
  let : LocallyCompactSpace L.identity.toSubgroup := L.identity.isOpen.locallyCompactSpace
  let ν := L.haar.comap ((↑) : L.identity.toSubgroup → L.X)
  have : ν.IsHaarMeasure :=
    isHaarMeasure_comap_subtypeVal L.identity.toSubgroup L.identity.isOpen L.haar
  let : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
  let ρ := (restriction L π).representation
  have ha : IsAdmissible ρ :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (L.model π) π.property L.identity
  have hk : LinearMap.ker (Jacquet.Localization.mk ρ P.U 1) = Jacquet.relations ρ P.U := by
    rw [Jacquet.Localization.ker_mk, Jacquet.Localization.relations_one]
  have he := ht (connected L).haar P.levi.haar C.data ρ ha _ (P.adm π)
    (Jacquet.Localization.mk ρ P.U 1) 1 1 (Jacquet.Localization.mk_surjective _ _ _) hk
    (fun _ _ => rfl) (fun _ => rfl)
  filter_upwards [he] with n hn
  have hc := Tempered.cosetRestriction L.identity.toSubgroup L.identity.isOpen
    L.haar ν rfl (L.model π).representation π.property ha 1 1 (C.lift n)
  rw [twistedDistribution_one, map_one] at hc
  change L.theta π (Hecke.TestFunction.leftTranslate 1
    (SchwartzBruhat.extendZero L.identity.isOpen (C.lift n))) =
    twistedDistribution (connected L).haar ρ ha 1 (C.lift n) at hc
  rw [Hecke.TestFunction.leftTranslate_one] at hc
  refine hc.trans (hn.trans ?_)
  exact DFunLike.congr_fun (twistedDistribution_one (G := ↥P.M) P.μ _ (P.adm π)) _

end PrincipalCuts.Ordinary

namespace PacketTable.GLComparison
open PrincipalCuts AubertFamily Aubert.ActualCutComplex
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}
    {s : Cuts x.G.degree}

private theorem single_mk (hs : reflect s = s) (v : Y.X.A) :
    Y.jacquetOperator s ((Aubert.ActualCutComplex.shape s).jacquetMk (action H Y.X.A) v) =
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
    (hs : reflect s = s) {P : Y.CutLevi s} {φ : SchwartzBruhat P.M.X} (C : P.Level φ) :
    ∀ᶠ n : ℕ in atTop, Y.transport.inputTrace (C.lift n) =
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
  have hk : LinearMap.ker (S.jacquetMk ρ) = Jacquet.relations ρ
      (S.unipotentSubgroup E.Carrier) := by
    rw [← Jacquet.ker_mk]
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← S.jacquetModuleEquiv_mk]
    exact (map_eq_zero_iff _ (S.jacquetModuleEquiv ρ).injective).symm
  have he := ht μ P.M.haar C.data ρ
    (glFiniteLengthAdmissibility E H x.G.degree Y.X.A Y.X.finite) _ P.adm
    (S.jacquetMk ρ) Y.X.T.toLinearMap (Y.jacquetOperator s) (S.jacquetMk_surjective ρ) hk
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

set_option maxHeartbeats 750000 in
theorem deepLifts_of_translate (ho : Jacquet.DeepTranslateStatement.{g,g,r,r})
    (ht : Jacquet.DeepTranslateStatement.{b,b,max b d,max b d}) :
    DeepLiftsStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A hp hd s hs φ ψ h
  obtain ⟨C, C', χ, hm⟩ := hd s hs φ ψ h
  let L := B.group x
  let a' : ∀ b, Subgroup.center (A.ordinary (project x.G s b)).levi.X :=
    fun b => if hb : b ∈ weyl x.G s then (C' ⟨b,hb⟩).a else 1
  let t := fun n : ℕ => ∑ b : ↥(weyl x.G s), ((χ b.val : ℂ) ^ n) • (C' b).lift n
  let T : ℕ → B.S.ConnectedTest (B.P x).group := fun n =>
    ⟨SchwartzBruhat.extendZero L.identity.isOpen (t n), fun y hy =>
      SchwartzBruhat.extendZero_apply_of_not_mem L.identity.isOpen (t n) hy⟩
  refine ⟨C.a, a', χ, C.lift, T, ?_, eventual_input ht hs C, ?_⟩
  · filter_upwards [hm] with n hn
    apply (hp _ _).mpr
    have hr : restrict L (T n).val = t n := by
      ext y
      exact SchwartzBruhat.extendZero_apply_subtype L.identity.isOpen (t n) y
    rw [hr]
    exact hn
  · intro π
    have hπ := eventually_all.mpr (fun b => Ordinary.eventual_theta ho π (C' b))
    filter_upwards [hπ] with n hn
    let e : SchwartzBruhat (connected L).X →ₗ[ℂ] ℂ :=
      (L.theta π).comp (SchwartzBruhat.extendZero L.identity.isOpen)
    change e (t n) = _
    unfold t
    rw [map_sum, ← Finset.sum_attach (weyl x.G s)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [a', dite_eq_left b.property]
    exact congrArg ((χ b.val : ℂ) ^ n * ·) (hn b)

theorem deepLifts : DeepLiftsStatement.{u,v,w,i,g,r,o,a,b,d} :=
  deepLifts_of_translate Jacquet.deepTranslate Jacquet.deepTranslate

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
