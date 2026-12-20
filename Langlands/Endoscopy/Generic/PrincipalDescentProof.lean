import Langlands.Endoscopy.Generic.PrincipalDescent

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory Filter ECR Tempered TraceFormula

universe u v w i g r o a l h x y z k j m p q s

private theorem zeroMatch {G : Type l} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {H : Type h} [TopologicalSpace H]
    {I : Type p} {θ : G →* G} (T : TwistedTransferDatum.{l,p,q} G θ I)
    (SO : I → Distribution H) (h : SchwartzBruhat H) (hz : ∀ i, SO i h = 0) :
    T.Matches SO (0 : SchwartzBruhat G) h := by
  intro i
  rw [hz]
  symm
  apply Finset.sum_eq_zero
  intro r _
  apply mul_eq_zero_of_right
  unfold twistedOrbitalIntegral
  have hz' : twistedOrbitFunction θ (T.rep i r) (0 : SchwartzBruhat G) = fun _ => (0 : ℂ) := by
    funext a
    induction a using Quotient.inductionOn with
    | _ x => rfl
  rw [hz', integral_zero]

private theorem connected_injective {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (Q : PacketTable.{u,v,w,i,g,r,o} K) (t : Key K)
    {H : Type h} [Group H] [TopologicalSpace H]
    (β : H ≃ₜ* (Q.group t).identity.toSubgroup) :
    Function.Injective (tableConnectedTest Q t β) := by
  intro f h heq
  apply (Hecke.TestFunction.pullback β.symm.toHomeomorph).injective
  apply SchwartzBruhat.extendZero_injective (Q.group t).identity.isOpen
  exact congrArg Subtype.val heq

theorem principalDescent : PrincipalDescentStatement.{u,v,w,i,g,r,o,a,l,h,x,y,z,k,j,m,p,q,s} := by
  intro W _ _ K Q D t G _ _ _ _ _ H _ _ α β π R X _ Y _ Z _ O _ J _ M _ A B F F' N N'
    std nst d c γ Δ hE hπ hd hc hγ hΔ hN hstd hnst hf hreg hreg' I θ T SO U hmatch hT hU
    E _ _ _ adH adY horb hchart hSO
  have fixed (f : SchwartzBruhat G) (h : SchwartzBruhat H) :
      (R.projected π).Matches f h ↔ R.Matches f h ∧ π h = h := by
    constructor
    · rintro ⟨hm, y, hy, heq⟩
      have h' : y = h := connected_injective Q t β heq
      exact ⟨hm, h' ▸ hy⟩
    · rintro ⟨hm, hh⟩
      exact ⟨hm, h, hh, rfl⟩
  refine ⟨fun f h hm => hE f h hm.1, fixed, ?_, hd, ?_, hΔ, ?_⟩
  · intro r s
    obtain ⟨e, he⟩ := MulAction.exists_smul_eq E r s
    refine ⟨MulAction.toPerm e, Hecke.TestFunction.pullback (adY e), he, horb e, ?_⟩
    intro y
    filter_upwards [hchart e y] with n hn
    change (R.projected π).Matches 0 (π (B.chart n _) - π (B.chart n y))
    rw [fixed, hn]
    refine ⟨hmatch _ _ (zeroMatch T SO _ ?_), ?_⟩
    · intro i
      rw [map_sub, hSO, sub_self]
    · rw [map_sub, hπ, hπ]
  · rw [norm_mul, hc, hγ, mul_one]
  · intro x
    obtain ⟨z, hxz⟩ := hstd x
    obtain ⟨y, hzy⟩ := hnst z
    refine ⟨(c * d) • y, ?_, ?_⟩
    · filter_upwards [hT x z hxz, hU z y hzy] with n h₁ h₂
      rw [fixed]
      refine ⟨hmatch _ _ ?_, hπ _⟩
      intro i
      exact (h₂ i).trans (h₁ i)
    · change ∑ j, B.regular j ((c * d) • y) = _
      simp only [map_smul, smul_eq_mul, ← Finset.mul_sum]
      rw [hreg' z y hzy, hreg _ _ (hf x z hxz), Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [hN, LinearMap.comp_apply, map_smul, smul_eq_mul]
      ring

end Langlands.Endoscopy.Generic
