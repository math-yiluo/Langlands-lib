import Langlands.Endoscopy.CoTempered.JacquetOddRule
import Langlands.Endoscopy.CoTempered.StarPacketB
import Langlands.Endoscopy.ECR.PairRestriction

/-! # The derivative of order `m - 1` from the restriction of the pairing

AGIKMS Theorem C.4.4 (1) realized on a Jacquet spectrum: the decomposition
`π = Δ([-x, x]_ρ)^l ⋊ π'` of its proof, with the restriction laws for the two inductions
(`ECR.PairRestriction`), gives the data `JacquetSpectrum.OddPrevious`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR

universe w v a t k i g r o

namespace JacquetSpectrum
variable {W : Type w} [DecidableEq W]

/-- **Theorem C.4.4 (1) from the restriction laws.** Let `m` be the multiplicity of `(ρ, d)`,
`d ≥ 2`, in the parameter of `σ`, let `m` be odd, and let the full power of the Jacquet operator
vanish at `σ`. Suppose that `σ` is the image of a smaller label `r` under the `l`-th power of
the induction `D.A` by the full segment (`D : PreviousDerivative`), that the derivative is
cuspidal, and that the constituents of the two inductions `D.A ^ D.l` and `D.B ^ D.l` of `r`
obey the restriction laws `PairRestriction`, adding `m - 1` copies of `(ρ, d)` and of the
lowered block `JacquetBlocks.added ρ d (m - 1)`. If the derivative system satisfies
Theorem C.4.3 (`DerivativeSystem.Criterion`), these data define `X.OddPrevious σ ρ d`: the
decomposition `D` together with the label `τ` of the unique constituent of `D.B ^ D.l` at `r`
(chosen from the restriction law). -/
noncomputable def oddPreviousOfRestrict (X : JacquetSpectrum.{w,v,a} W)
    (hX : X.system.Criterion)
    {σ r : X.Rep} {ρ : W} {d : ℕ} {G : Module.End ℕ (X.U →₀ ℕ)} (hd : 2 ≤ d)
    (hk : Odd ((X.param σ).count (ρ,d)))
    (hz : X.power ρ d σ ((X.param σ).count (ρ,d)) = 0)
    (D : PreviousDerivative (X.jac ρ d) (X.code σ) ((X.param σ).count (ρ,d)))
    (hF : CuspidalDerivative (X.jac ρ d) G) (hr : D.r = X.code r)
    (ha : PairRestriction X.system X.code r (D.A ^ D.l)
      (Multiset.replicate ((X.param σ).count (ρ,d) - 1) (ρ,d)))
    (hb : PairRestriction X.system X.code r (D.B ^ D.l)
      (JacquetBlocks.added ρ d ((X.param σ).count (ρ,d) - 1))) :
    X.OddPrevious σ ρ d := by
  have hmem : (ρ,d) ∈ X.param σ := by
    rw [← Multiset.count_pos]
    obtain ⟨n, hn⟩ := hk
    omega
  have hres := D.restrict_odd (S := X.system) (j := X.code) hk hz hF hr ha hb
  let τ : X.Rep := Classical.choose hres.2
  have hspec := Classical.choose_spec hres.2
  have hp' : X.param σ = X.param r +
      Multiset.replicate ((X.param σ).count (ρ,d) - 1) (ρ,d) := hres.1
  have ht' : X.param τ = X.param r +
      JacquetBlocks.added ρ d ((X.param σ).count (ρ,d) - 1) := hspec.2.1
  have hq' : X.power ρ d σ ((X.param σ).count (ρ,d) - 1) =
      Finsupp.single (X.code τ) ((X.param σ).count (ρ,d) - 1).factorial := hspec.1
  have hg' : ∀ c e, (c,e) ∈ X.param r → X.gen τ c e = X.gen σ c e := hspec.2.2
  have hnone : X.system.deriv ρ d σ = none := X.single_of_zero ρ d σ _ hz
  have hlow : ∀ c e, (c,e) ∈ JacquetBlocks.added ρ d ((X.param σ).count (ρ,d) - 1) →
      (c,e) ∈ X.param r := by
    intro c e he
    unfold JacquetBlocks.added at he
    split_ifs at he with h2
    · have hce : (c,e) = (ρ,d-2) := Multiset.eq_of_mem_replicate he
      rw [hce]
      rcases (hX.deriv_eq_none_iff σ ρ d hd hmem).1 hnone with ⟨-, hm, -⟩ | ⟨h, -⟩
      · change (ρ, d - 2) ∈ X.param σ at hm
        rw [hp'] at hm
        rcases Multiset.mem_add.1 hm with hm | hm
        · exact hm
        · have := (Prod.mk.inj (Multiset.eq_of_mem_replicate hm)).2
          omega
      · omega
    · simp at he
  refine { D := D, τ := τ, lower := ?_, param := ?_, gen := ?_ }
  · have h2 := (D.odd hk hz).symm.trans hq'
    ext u
    have hu := congrArg (fun v : X.U →₀ ℕ => v u) h2
    simp only [Finsupp.smul_apply, smul_eq_mul] at hu
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos ((X.param σ).count (ρ,d) - 1))
    rw [hu]
    by_cases h : X.code τ = u
    · subst h
      simp
    · simp [h]
  · rw [JacquetBlocks.residualB, ht']
    generalize (X.param σ).count (ρ,d) = m at hp' ⊢
    rw [hp', add_tsub_cancel_right]
  · intro c e he
    rw [ht'] at he
    rcases Multiset.mem_add.1 he with he | he
    · exact hg' c e he
    · exact hg' c e (hlow c e he)

/-- **Theorem C.4.4 (1) from the restriction laws**, as existence: under the hypotheses of
`JacquetSpectrum.oddPreviousOfRestrict`, `X.OddPrevious σ ρ d` is inhabited. -/
theorem oddPrevious_of_restrict (X : JacquetSpectrum.{w,v,a} W) (hX : X.system.Criterion)
    {σ r : X.Rep} {ρ : W} {d : ℕ} {G : Module.End ℕ (X.U →₀ ℕ)} (hd : 2 ≤ d)
    (hk : Odd ((X.param σ).count (ρ,d)))
    (hz : X.power ρ d σ ((X.param σ).count (ρ,d)) = 0)
    (D : PreviousDerivative (X.jac ρ d) (X.code σ) ((X.param σ).count (ρ,d)))
    (hF : CuspidalDerivative (X.jac ρ d) G) (hr : D.r = X.code r)
    (ha : PairRestriction X.system X.code r (D.A ^ D.l)
      (Multiset.replicate ((X.param σ).count (ρ,d) - 1) (ρ,d)))
    (hb : PairRestriction X.system X.code r (D.B ^ D.l)
      (JacquetBlocks.added ρ d ((X.param σ).count (ρ,d) - 1))) :
    Nonempty (X.OddPrevious σ ρ d) :=
  ⟨X.oddPreviousOfRestrict hX hd hk hz D hF hr ha hb⟩

end JacquetSpectrum

open Langlands.Endoscopy.Classification

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]

/-- The premise `JacquetTable.Previous` of the odd-multiplicity step from the restriction
laws: if the derivative system of the table spectrum satisfies Theorem C.4.3, and every
vanishing top power at an odd multiplicity comes with the decomposition and restriction data
of `JacquetSpectrum.oddPrevious_of_restrict`, then `T.Previous` holds. -/
theorem JacquetTable.previous_of_restrict (T : JacquetTable B W)
    (hX : T.spectrum.system.Criterion)
    (h : ∀ σ ρ d, 2 ≤ d → Odd ((T.spectrum.param σ).count (ρ,d)) →
      T.spectrum.power ρ d σ ((T.spectrum.param σ).count (ρ,d)) = 0 →
      ∃ (r : T.spectrum.Rep) (G : Module.End ℕ (T.spectrum.U →₀ ℕ))
        (D : PreviousDerivative (T.spectrum.jac ρ d) (T.spectrum.code σ)
          ((T.spectrum.param σ).count (ρ,d))),
        CuspidalDerivative (T.spectrum.jac ρ d) G ∧ D.r = T.spectrum.code r ∧
        PairRestriction T.spectrum.system T.spectrum.code r (D.A ^ D.l)
          (Multiset.replicate ((T.spectrum.param σ).count (ρ,d) - 1) (ρ,d)) ∧
        PairRestriction T.spectrum.system T.spectrum.code r (D.B ^ D.l)
          (JacquetBlocks.added ρ d ((T.spectrum.param σ).count (ρ,d) - 1))) :
    T.Previous := by
  intro σ ρ d hd hk hz
  obtain ⟨r, G, D, hF, hr, ha, hb⟩ := h σ ρ d hd hk hz
  exact T.spectrum.oddPrevious_of_restrict hX hd hk hz D hF hr ha hb

end Langlands.Endoscopy.CoTempered
