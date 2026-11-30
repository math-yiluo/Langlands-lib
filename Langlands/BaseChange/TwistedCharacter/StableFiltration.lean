import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.Representation.Filtration.Definitions
import Langlands.Representation.Smooth.Admissibility.ExactProof
import Langlands.Topology.CompactOpen.OpenSubgroup

/-! # Twisted distributions on a stable finite filtration -/

noncomputable section

namespace Langlands.RepFunctorFiltration

open CategoryTheory

universe uR uG uV uC vC

variable {R : Type uR} [CommRing R] {G : Type uG} [Monoid G]
  {C : Type uC} [Category.{vC} C] {F : C ⥤ Rep.{uV} R G} {n : ℕ}
  (s : RepFunctorFiltration F n) (X : C) (d : Module.End R (F.obj X))
  (hd : ∀ (i : Fin (n + 1)) (x : F.obj X), x ∈ (s.step i).obj X → d x ∈ (s.step i).obj X)

/-- Restriction of a linear endomorphism to a stable step. -/
def stepEnd (i : Fin (n + 1)) : Module.End R ((s.step i).representation X) :=
  d.restrict (hd i)

@[simp]
theorem stepEnd_val (i : Fin (n + 1)) (x : (s.step i).representation X) :
    (s.stepEnd X d hd i x).val = d x.val := rfl

/-- The endomorphism on the successive quotient of two stable steps. -/
def gradedEnd (i : Fin n) : Module.End R ((s.graded i).obj X) :=
  ((s.step i.castSucc).lowerInUpper (s.step i.succ) X).toSubmodule.mapQ
    ((s.step i.castSucc).lowerInUpper (s.step i.succ) X).toSubmodule (s.stepEnd X d hd i.succ)
    (fun x hx => hd i.castSucc x.val hx)

@[simp]
theorem gradedEnd_projection (i : Fin n) (x : (s.step i.succ).representation X) :
    s.gradedEnd X d hd i (((s.step i.castSucc).quotientProjection (s.step i.succ) X).hom x) =
      ((s.step i.castSucc).quotientProjection (s.step i.succ) X).hom (s.stepEnd X d hd i.succ x) :=
  rfl

end Langlands.RepFunctorFiltration

namespace Langlands.BaseChange

open CategoryTheory HarmonicAnalysis MeasureTheory

universe uG uV uC vC

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [NonarchimedeanGroup G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {C : Type uC} [Category.{vC} C] {F : C ⥤ Rep.{uV} ℂ G} {n : ℕ}
  (s : RepFunctorFiltration F n) (X : C) (d : Module.End ℂ (F.obj X))
  (hd : ∀ (i : Fin (n + 1)) (x : F.obj X), x ∈ (s.step i).obj X → d x ∈ (s.step i).obj X)

/-- The twisted distribution of a filtration-preserving endomorphism is the
sum of the distributions of its maps on the actual successive quotients. -/
theorem twistedDistribution_sum_graded (hF : IsAdmissible (F.obj X).ρ) :
    ∃ hG : ∀ i, IsAdmissible ((s.graded i).obj X).ρ,
      twistedDistribution μ _ hF d =
        ∑ i, twistedDistribution μ _ (hG i) (s.gradedEnd X d hd i) := by
  let A (i : Fin (n + 1)) := (s.step i).representation X
  have hA (i : Fin (n + 1)) : IsAdmissible (A i).ρ :=
    isAdmissible_of_injective (((s.step i).inclusion.app X).hom)
      ((s.step i).inclusion_injective X) hF
  let j (i : Fin n) : (A i.castSucc).ρ.IntertwiningMap (A i.succ).ρ :=
    { toLinearMap := Submodule.inclusion (s.step_le_next X i)
      isIntertwining' := fun _ => rfl }
  let q (i : Fin n) :=
    ((s.step i.castSucc).quotientProjection (s.step i.succ) X).hom
  have hq (i : Fin n) : Function.Surjective (q i) :=
    (s.step i.castSucc).quotientProjection_surjective (s.step i.succ) X
  have hker (i : Fin n) : LinearMap.range (j i).toLinearMap = LinearMap.ker (q i).toLinearMap := by
    change LinearMap.range (Submodule.inclusion (s.step_le_next X i)) =
      LinearMap.ker ((s.step i.castSucc).lowerInUpper (s.step i.succ) X).toSubmodule.mkQ
    rw [Submodule.range_inclusion, Submodule.ker_mkQ]
    rfl
  have hj (i : Fin n) : Function.Injective (j i) :=
    Submodule.inclusion_injective (s.step_le_next X i)
  have hG (i : Fin n) : IsAdmissible ((s.graded i).obj X).ρ :=
    ((isAdmissible_iff_of_shortExact (openSubgroupContainsCompactOpen G)
      (j i) (q i) (hj i) (hq i) (hker i) (hA i.succ).1).mp (hA i.succ)).2
  let f (i : Fin (n + 1)) := twistedDistribution μ _ (hA i) (s.stepEnd X d hd i)
  have hgrade (i : Fin n) :
      twistedDistribution μ _ (hG i) (s.gradedEnd X d hd i) = f i.succ - f i.castSucc := by
    have h := twistedDistribution_shortExact μ (hA i.castSucc) (hA i.succ) (hG i)
      (j i) (q i) (hj i) (hq i) (hker i)
      (s.stepEnd X d hd i.castSucc) (s.stepEnd X d hd i.succ) (s.gradedEnd X d hd i)
      (LinearMap.ext fun _ => Subtype.ext rfl)
      (LinearMap.ext fun x => (s.gradedEnd_projection X d hd i x).symm)
    change f i.succ = f i.castSucc + _ at h
    rw [h]
    abel
  have hzero : f 0 = 0 := by
    let : Subsingleton (A 0) := by
      change Subsingleton ((s.step 0).obj X)
      rw [s.zero X]
      exact Submodule.subsingleton_iff_eq_bot.mpr rfl
    ext φ
    rw [twistedDistribution_apply]
    have h := Subsingleton.elim (α := Module.End ℂ (A 0))
      (Hecke.integratedAction μ (A 0).ρ (hA 0).1 φ ∘ₗ s.stepEnd X d hd 0) 0
    exact (congrArg FiniteRankEnd.trace (Subtype.ext h)).trans (map_zero _)
  have hlast : f (Fin.last n) = twistedDistribution μ _ hF d := by
    let k := (((s.step (Fin.last n)).inclusion.app X).hom)
    have hbij : Function.Bijective k := by
      refine ⟨(s.step _).inclusion_injective X, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [s.top X]
      trivial
    let e := k.ofBijective hbij
    exact twistedDistribution_eq_of_equivariant μ _ (hA (Fin.last n)) _ hF
      (s.stepEnd X d hd (Fin.last n)) d e.toLinearEquiv
      (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x) (fun _ => rfl)
  refine ⟨hG, ?_⟩
  symm
  calc
    (∑ i, twistedDistribution μ _ (hG i) (s.gradedEnd X d hd i)) =
        ∑ i : Fin n, (f i.succ - f i.castSucc) :=
      Finset.sum_congr rfl fun i _ => hgrade i
    _ = (∑ i : Fin n, f i.succ) - ∑ i : Fin n, f i.castSucc :=
      Finset.sum_sub_distrib _ _
    _ = (f 0 + ∑ i : Fin n, f i.succ) -
        ((∑ i : Fin n, f i.castSucc) + f 0) := by abel
    _ = f (Fin.last n) - f 0 := by
      rw [← Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      abel
    _ = _ := by rw [hzero, sub_zero, hlast]

end Langlands.BaseChange
