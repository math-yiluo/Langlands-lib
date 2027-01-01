import Langlands.Endoscopy.Classification.LocalPrincipalJacquet
import Langlands.Endoscopy.SimultaneousTransfer.EllipticDensity

/-! # Recovering principal Jacquet transfer from central translates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open MeasureTheory BaseChange HarmonicAnalysis Filter PrincipalCuts
universe u v w i g r o a b d

namespace CentralTrace

/-- A linear observation of the forward orbit of a vector under an
injective finite-dimensional operator. -/
def Sequence (f : ℕ → ℂ) : Prop :=
  ∃ (V : Type r) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (D : Module.End ℂ V) (_ : Function.Injective D) (x : V) (l : V →ₗ[ℂ] ℂ),
    ∀ n, f n = l ((D ^ n) x)

private theorem combine {f g : ℕ → ℂ} (hf : Sequence.{r} f) (hg : Sequence.{d} g)
    (c : ℂ) : Sequence.{max r d} (fun n => f n + c * g n) := by
  obtain ⟨V, _, _, _, D, hD, x, l, hl⟩ := hf
  obtain ⟨W, _, _, _, E, hE, y, m, hm⟩ := hg
  refine ⟨V × W, inferInstance, inferInstance, inferInstance, D.prodMap E, ?_,
    (x, y), l.coprod (c • m), ?_⟩
  · intro a b he
    exact Prod.ext (hD (congrArg Prod.fst he)) (hE (congrArg Prod.snd he))
  · intro n
    have hp : ((D.prodMap E) ^ n) (x, y) = ((D ^ n) x, (E ^ n) y) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ' D, pow_succ' E, Module.End.mul_apply, ih]; rfl
    change f n + c * g n = _
    rw [hp, hl, hm]
    rfl

theorem sums {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (h : ∀ i, Sequence.{r} (f i)) : Sequence.{r} (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ULift.{r} ℂ, inferInstance, inferInstance, inferInstance, 1, fun _ _ h => h,
      0, 0, ?_⟩
    simp
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, one_mul] using combine (h i) ih 1

theorem at_zero {f g : ℕ → ℂ} (hf : Sequence.{r} f) (hg : Sequence.{d} g)
    (h : ∀ᶠ n in atTop, f n = g n) : f 0 = g 0 := by
  obtain ⟨V, _, _, _, D, hD, x, l, hl⟩ := combine hf hg (-1)
  have hx : x ∈ LinearMap.ker l := by
    apply SimultaneousTransfer.EllipticDensity.mem_of_eventually_pow D hD
    filter_upwards [h] with n hn
    simp only [LinearMap.mem_ker, ← hl n, hn, neg_one_mul, add_neg_cancel]
  have hz := hl 0
  rw [pow_zero, Module.End.one_apply, LinearMap.mem_ker.mp hx] at hz
  simpa only [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] using hz

theorem weighted {f : ℕ → ℂ} (hf : Sequence.{r} f) (c : ℂ) (χ : ℂˣ) :
    Sequence.{r} (fun n => c * ((χ : ℂ) ^ n * f n)) := by
  obtain ⟨V, _, _, _, D, hD, x, l, hl⟩ := hf
  refine ⟨V, inferInstance, inferInstance, inferInstance, (χ : ℂ) • D, ?_, x, c • l, ?_⟩
  · intro y z h
    exact hD ((smul_right_injective V χ.ne_zero) h)
  · intro n
    simp only [hl n, smul_pow, LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring

theorem twisted {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (a : Subgroup.center G) (φ : SchwartzBruhat G) :
    Sequence.{r} (fun n => twistedDistribution μ ρ hρ A
      (Hecke.TestFunction.leftTranslate (a.val ^ n) φ)) := by
  let T := Hecke.integratedAction μ ρ hρ.1 φ
  let U := T.range
  let : FiniteDimensional ℂ U := Hecke.integratedAction_finiteDimensional_range μ ρ hρ φ
  let C : ρ.IntertwiningMap ρ := ⟨ρ a.val, fun g => by
    change ρ a.val * ρ g = ρ g * ρ a.val
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp a.property g]⟩
  have stable : ∀ x ∈ U, ρ a.val x ∈ U := by
    rintro _ ⟨v, rfl⟩
    exact ⟨C v, (Hecke.integratedAction_intertwiner μ hρ.1 hρ.1 C φ v).symm⟩
  let D : Module.End ℂ U := (ρ a.val).restrict stable
  have hinj : Function.Injective D := by
    intro x y h
    have hh : ρ a.val x.val = ρ a.val y.val := congrArg Subtype.val h
    apply Subtype.ext
    have h' := congrArg (ρ a.val⁻¹) hh
    simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] using h'
  have hp (n : ℕ) (x : U) : ((D ^ n) x).val = ρ (a.val ^ n) x.val := by
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', map_mul, Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  let F : V →ₗ[ℂ] U := T.rangeRestrict.comp A
  let L : Module.End ℂ U := F.comp U.subtype
  refine ⟨Module.End ℂ U, inferInstance, inferInstance, inferInstance, LinearMap.mulLeft ℂ D,
    ?_, 1, (LinearMap.trace ℂ U).comp (LinearMap.mulLeft ℂ L), ?_⟩
  · intro x y h
    exact LinearMap.ext fun z => hinj (DFunLike.congr_fun h z)
  · intro n
    have he : (LinearMap.mulLeft ℂ D ^ n) (1 : Module.End ℂ U) = D ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
    dsimp only
    rw [he, twistedDistribution_apply]
    refine FiniteRankEnd.trace_eq_of_factorization _ F (U.subtype.comp (D ^ n)) ?_
    ext v
    change Hecke.integratedAction μ ρ hρ.1
      (Hecke.TestFunction.leftTranslate (a.val ^ n) φ) (A v) = ((D ^ n) (F v)).val
    rw [Hecke.integratedAction_leftTranslate, hp]
    rfl

theorem ordinary {L : LocalGroup.{g}} (P : Ordinary.{g,r} L)
    (π : LocalGroup.Irr.{g,r} L) (a : Subgroup.center P.levi.X) (φ : SchwartzBruhat P.levi.X) :
    Sequence.{r} (fun n => P.jac π (Hecke.TestFunction.leftTranslate (a.val ^ n) φ)) := by
  let := P.na
  let := P.haar
  let := P.closedM.locallyCompactSpace
  simpa only [Ordinary.jac, twistedDistribution_one] using!
    twisted (G := ↥P.M) P.μ _ (P.adm π) 1 a φ

end CentralTrace

open CentralTrace

theorem principalJacquet : JacquetStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A hd s hs v hv φ ψ h
  obtain ⟨a, a', χ, f, t, hm, ht, ho⟩ := hd s hs φ ψ h
  let F := fun n : ℕ => (A.cut s hs).jac (Hecke.TestFunction.leftTranslate (a.val ^ n) φ)
  let G := fun (π : B.S.Irr (B.P x).group) (b : Bool) (n : ℕ) =>
    v π * ((χ b : ℂ) ^ n * (A.ordinary (project x.G s b)).jac π
      (Hecke.TestFunction.leftTranslate ((a' b).val ^ n) (ψ b)))
  have hF : Sequence.{max b d} F :=
    twisted (A.cut s hs).M.haar _ (A.cut s hs).adm (Y.jacquetOperator s) a φ
  have hG : ∀ π b, Sequence.{r} (G π b) := fun π b =>
    weighted (ordinary (A.ordinary (project x.G s b)) π (a' b) (ψ b)) (v π) (χ b)
  have hev : ∀ᶠ n in atTop, F n = ∑ π ∈ v.support, ∑ b ∈ weyl x.G s, G π b n := by
    have hπ := (eventually_all_finset v.support).mpr (fun π _ => ho π)
    filter_upwards [hm, ht, hπ] with n hn htn hon
    unfold F
    rw [← htn, hv _ _ hn]
    simp only [ECR.Spectrum.realize, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [hon π hπ, Finset.mul_sum]
  have hz := at_zero hF (sums v.support _ fun π => sums (weyl x.G s) _ (hG π)) hev
  rw [Finset.sum_comm] at hz
  simpa only [F, G, pow_zero, Hecke.TestFunction.leftTranslate_one, one_mul,
    Ordinary.jacSum, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
