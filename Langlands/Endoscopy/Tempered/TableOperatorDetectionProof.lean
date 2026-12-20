import Langlands.Endoscopy.Tempered.TableOperatorDetectionStatement
import Langlands.Endoscopy.Tempered.OperatorNonvanishingProof
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.SigmaLiftTransport

/-! # The packet table operator on averaged connected tests

Restrict the paired traces to the open identity component and remove the
average while the full group still acts on the representation spaces.
An equivariant resolution then gives a sum indexed by the tags, weighted
by their multiplicities across all residual occurrences.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis Whittaker BaseChange

universe u v w i g r o a j y t l q m n

/-- The action of `ε` preserves the twist and intertwines the restriction
precomposed with `c` with the original restriction. -/
private theorem averagedTrace {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : Subgroup G)
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] (ε : G) (c : H ≃ₜ* H)
    (hε : ∀ h : H, (h : G) * ε = ε * (c h : G)) (hc : MeasurePreserving c ν ν)
    {V : Type n} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ha : IsAdmissible (ρ.comp H.subtype))
    (A : ρ.IntertwiningMap ρ) (f : SchwartzBruhat H) :
    twistedDistribution ν (ρ.comp H.subtype) ha A.toLinearMap (outerAverage c f) =
      twistedDistribution ν (ρ.comp H.subtype) ha A.toLinearMap f := by
  obtain ⟨had, htr⟩ := twistedDistributionEquiv H H c ν V (ρ.comp H.subtype) ha
  have h := htr A.toLinearMap f
  have he : twistedDistribution ν ((ρ.comp H.subtype).comp c.toMonoidHom) had A.toLinearMap =
      twistedDistribution ν (ρ.comp H.subtype) ha A.toLinearMap := by
    refine twistedDistribution_eq_of_equivariant ν _ had _ ha _ _
      (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom ε)) ?_ ?_
    · intro x v
      change ρ ε (ρ (c x : G) v) = ρ x (ρ ε v)
      have hx := congrArg ρ (hε x).symm
      rw [map_mul, map_mul] at hx
      exact DFunLike.congr_fun hx v
    · intro v
      exact (Representation.IntertwiningMap.isIntertwining ρ ρ A ε v).symm
  rw [he] at h
  simp only [hc.map_eq] at h
  rw [outerAverage, map_smul, map_add, ← h, smul_eq_mul]
  ring

section
attribute [local instance] BlockResolution.add BlockResolution.mod

variable {H : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    {F : Type m} [Fintype F] {Z : F → Type n} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    {ρ : ∀ b, Representation ℂ H (Z b)} {A : ∀ b, Module.End ℂ (Z b)}
    {J : Type j} [Fintype J] [DecidableEq J] {V : J → Type y}
    [∀ d, AddCommGroup (V d)] [∀ d, Module ℂ (V d)]
    {Y : ∀ d, Representation ℂ H (V d)} {T : ∀ d, (Y d).IntertwiningMap (Y d)}

/-- Transport each tagged diagonal block to its model and group the traces
by tag, retaining all copies of each block. -/
private theorem collectBlocks (ν : Measure H) [ν.IsHaarMeasure] (ha : ∀ d, IsAdmissible (Y d))
    (S : BlockResolution.{g,j,y,t,m,n} ρ A Y T) (f : SchwartzBruhat H) :
    ∑ b, twistedDistribution ν (ρ b) (S.adm b) (A b) f =
      operatorSum ν Y ha (fun d => (S.count d : ℂ) • T d) f := by
  have hbk : ∀ b k, twistedDistribution ν (S.σ b k) (S.admissible b k)
        ((S.proj b k).toLinearMap ∘ₗ A b ∘ₗ (S.inc b k).toLinearMap) f =
      ∑ d, if S.tag b k = some d then twistedDistribution ν (Y d) (ha d) (T d).toLinearMap f
        else 0 := by
    intro b k
    cases htag : S.tag b k with
    | none =>
      have h0 := twistedDistribution_smul ν (S.σ b k) (S.admissible b k) (0 : ℂ) 0
      simp only [zero_smul] at h0
      simp [S.exchanged b k htag, h0]
    | some d =>
      obtain ⟨e, hconj⟩ := S.fixed b k d htag
      rw [← twistedDistribution_eq_of_equivalent ν (S.admissible b k) (ha d) e, hconj]
      simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [fun b => twistedDistribution_eq_sum_diagonal ν (ρ b) (S.adm b) (S.σ b)
    (S.admissible b) (S.inc b) (S.proj b) (S.resolve b) (A b), LinearMap.sum_apply, hbk]
  simp only [operatorSum, LinearMap.sum_apply, Representation.IntertwiningMap.toLinearMap_smul,
    twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul, BlockResolution.count,
    Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- A represented tag has positive multiplicity, so the weighted operator
on the member with the Whittaker line remains surjective. -/
private theorem detectBlocks (ν : Measure H) [ν.IsHaarMeasure] (ha : ∀ d, IsAdmissible (Y d))
    (S : BlockResolution.{g,j,y,t,m,n} ρ A Y T) (U : Subgroup H) (χ : U →* ℂˣ)
    (L : ∀ d, Splitting.{g,y,l,q} (Y d)) (d₀ : J)
    (hline : Module.finrank ℂ (functionals U χ (Y d₀)) = 1)
    (huniq : ∀ d, d ≠ d₀ → ¬ Nontrivial (functionals U χ (Y d)))
    (htag : ∃ b k, S.tag b k = some d₀) (hsur : Function.Surjective (T d₀)) :
    ∃ f, operatorSum ν Y ha (fun d => (S.count d : ℂ) • T d) f ≠ 0 := by
  obtain ⟨b, k, hbk⟩ := htag
  have hpos : 0 < S.count d₀ := by
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ _, ?_⟩
    simp [hbk]
  have hne : (S.count d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmap : Function.Surjective ((S.count d₀ : ℂ) • T d₀) := by
    intro v
    obtain ⟨w, hw⟩ := hsur ((S.count d₀ : ℂ)⁻¹ • v)
    exact ⟨w, by rw [Representation.IntertwiningMap.smul_apply, hw, smul_inv_smul₀ hne]⟩
  obtain ⟨f, hf, _⟩ := operatorNonvanishing ν U χ Y ha (fun d => (S.count d : ℂ) • T d)
    L d₀ hline huniq hmap
  exact ⟨f, hf⟩
end

/-- At the unit coset the correction to the twisting operator is trivial. -/
private theorem restrictOne {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G))
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (hν : ν = μ.comap ((↑) : H → G)) {V : Type n} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ha : IsAdmissible ρ) (hb : IsAdmissible (ρ.comp H.subtype))
    (A : Module.End ℂ V) (f : SchwartzBruhat H) :
    twistedDistribution μ ρ ha A (cosetTest H hH 1 f) =
      twistedDistribution ν (ρ.comp H.subtype) hb A f := by
  rw [cosetRestriction H hH μ ν hν ρ ha hb, map_one]
  rfl

/-- The averaged value is the multiplicity-weighted sum of connected traces
divided by the ambient index. Under the splitting, Whittaker and surjectivity
hypotheses, some averaged test gives a nonzero value. -/
theorem tableOperatorDetection :
    TableOperatorDetectionStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q} := by
  intro W _ _ K B D R x p z _ _ _ ν _ hν ε c hε hc J _ _ V _ _ Y hY T S
  let E := cosetTest (residualGroup B x) (B.group x).identity.isOpen 1
  let n := (↑(B.C.kind (B.P x).group).index : ℂ)
  let tr := fun b => twistedDistribution ν (restrictedInd R p b) (S.adm b) (occurrenceMap R p z b)
  have hv : ∀ f, R.value p z (E f) = n⁻¹ * ∑ b, tr b f := by
    intro f
    unfold PacketTable.Transfers.Operators.value
    refine congrArg (n⁻¹ * ·) (Finset.sum_congr rfl fun b _ => ?_)
    let d := (B.packet p.residual).toSupport b
    exact restrictOne (residualGroup B x) (B.group x).identity.isOpen (B.group x).haar
      ν hν (R.ind p d) (R.adm p d) (S.adm b) (occurrenceMap R p z b) f
  have hav : ∀ f, R.value p z (E (outerAverage c f)) = R.value p z (E f) := by
    intro f
    rw [hv, hv]
    refine congrArg (n⁻¹ * ·) (Finset.sum_congr rfl fun b _ => ?_)
    let d := (B.packet p.residual).toSupport b
    exact averagedTrace _ ν ε c hε hc (R.ind p d) (S.adm b) (R.selfMap p z d) f
  have he : ∀ f, R.value p z (E f) = n⁻¹ *
      operatorSum ν Y hY (fun d => (S.count d : ℂ) • T d) f := by
    intro f
    rw [hv]
    exact congrArg (n⁻¹ * ·) (collectBlocks ν hY S f)
  refine ⟨fun f => ⟨hav f, he f⟩, ?_⟩
  intro U χ L d₀ hline huniq htag hsur
  obtain ⟨f, hf⟩ := detectBlocks ν hY S U χ L d₀ hline huniq htag hsur
  have hn : n ≠ 0 := by
    unfold n
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  refine ⟨f, ?_⟩
  rw [hav, he]
  exact mul_ne_zero (inv_ne_zero hn) hf

end Langlands.Endoscopy.Tempered
