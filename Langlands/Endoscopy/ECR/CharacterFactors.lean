import Langlands.Endoscopy.ECR.IntegralOccurrence
import Langlands.Representation.Character.WeightedTest

/-! # Matching composition series by specialization of distribution characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.ECR.OccurrenceTest
open SmoothRep SmoothRep.IrreducibleGrothendieckProof MeasureTheory HarmonicAnalysis Filter
open scoped Classical _root_.Topology
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {A B : SmoothRep.{0,u,v} ℂ G}

/-- The ordinary occurrence test for a single representation. -/
def equivalentTo (T : SmoothRep.{0,u,v} ℂ G) : OccurrenceTest.{u,v} G where
  accepts X := Nonempty (X.representation.Equiv T.representation)
  invariant e h := ⟨e.symm.trans h.some⟩

private def label {n : ℕ} (s : ObjectRepFiltration A.obj n) (hs : s.HasSimpleFactors)
    (i : Fin n) := irreducibleIsoClass (gradedSmooth s i) (hs i)

private theorem card {n : ℕ} (s : ObjectRepFiltration A.obj n) (hs : s.HasSimpleFactors)
    (ha : A.IsAdmissible) (T : SmoothRep.{0,u,v} ℂ G) (hi : T.IsIrreducible) :
    (↑(Fintype.card {i // label s hs i = irreducibleIsoClass T hi}) : ℂ) =
      ((equivalentTo T).counter μ).eval (Character.distribution μ A.representation ha) := by
  rw [Counter.on_factors _ ha s hs, Fintype.card_subtype]
  congr 2
  apply Finset.filter_congr
  exact fun i _ => irreducibleIsoClass_eq_iff_nonempty_equiv (A := gradedSmooth s i) (hs i) hi

/-- Matching the actual graded pieces, with no assumption on their multiplicities. -/
theorem match_series {n m : ℕ} (s : ObjectRepFiltration A.obj n) (t : ObjectRepFiltration B.obj m)
    (hs : s.HasSimpleFactors) (ht : t.HasSimpleFactors) (ha : A.IsAdmissible) (hb : B.IsAdmissible)
    (eq : Character.distribution μ A.representation ha = Character.distribution μ B.representation hb) :
    ∃ e : Fin n ≃ Fin m, ∀ i,
      Nonempty ((s.gradedRepresentation i).ρ.Equiv (t.gradedRepresentation (e i)).ρ) := by
  have hc (c : IrreducibleIsoClass.{0,u,v} ℂ G) :
      Fintype.card {i // label s hs i = c} = Fintype.card {j // label t ht j = c} := by
    obtain ⟨T,hi,rfl⟩ := c.exists_eq
    apply Nat.cast_injective (R := ℂ)
    rw [card μ s hs ha T hi,card μ t ht hb T hi,eq]
  let f := fun c => Fintype.equivOfCardEq (hc c)
  refine ⟨(Equiv.sigmaFiberEquiv (label s hs)).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (label t ht))),fun i => ?_⟩
  exact (irreducibleIsoClass_eq_iff_nonempty_equiv (A := gradedSmooth s i)
    (B := gradedSmooth t _) (hs i) (ht _)).mp (f (label s hs i) ⟨i,rfl⟩).property.symm

/-- Equality on Schwartz–Bruhat tests determines all composition factors. -/
theorem factors_of_distribution (ha : A.IsAdmissible) (hb : B.IsAdmissible)
    (fa : A.HasFiniteLength) (fb : B.HasFiniteLength)
    (eq : Character.distribution μ A.representation ha = Character.distribution μ B.representation hb) :
    HaveSameJordanHolderFactors A.obj B.obj := by
  obtain ⟨n,s,hs⟩ := MultiplicityAdditivityProof.exists_series (A := A.obj) fa
  obtain ⟨m,t,ht⟩ := MultiplicityAdditivityProof.exists_series (A := B.obj) fb
  obtain ⟨e,h⟩ := match_series μ s t hs ht ha hb eq
  have hnm : n = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  exact ⟨n,s,t,hs,ht,e,h⟩

/-- Convergence on each test separately. The carriers can vary with the parameter. -/
def CharacterLimit {ι : Type w} (l : Filter ι) (X : ι → SmoothRep.{0,u,v} ℂ G)
    (hX : ∀ i, (X i).IsAdmissible) (A : SmoothRep.{0,u,v} ℂ G) (ha : A.IsAdmissible) : Prop :=
  ∀ f : SchwartzBruhat G, Tendsto (fun i => Character.distribution μ (X i).representation (hX i) f)
    l (𝓝 (Character.distribution μ A.representation ha f))

/-- Generic equivalence gives a matching at a special parameter where the
intertwiner itself can have a kernel. Only the limits need finite length. -/
theorem factors_of_frequent_equivalence {ι : Type w} {l : Filter ι}
    {X Y : ι → SmoothRep.{0,u,v} ℂ G} {hX : ∀ i, (X i).IsAdmissible}
    {hY : ∀ i, (Y i).IsAdmissible} {ha : A.IsAdmissible} {hb : B.IsAdmissible}
    (fa : A.HasFiniteLength) (fb : B.HasFiniteLength)
    (hx : CharacterLimit μ l X hX A ha) (hy : CharacterLimit μ l Y hY B hb)
    (he : ∃ᶠ i in l, Nonempty ((X i).representation.Equiv (Y i).representation)) :
    HaveSameJordanHolderFactors A.obj B.obj := by
  apply factors_of_distribution μ ha hb fa fb
  ext f
  exact tendsto_nhds_unique_of_frequently_eq (hx f) (hy f) (he.mono fun i e =>
    DFunLike.congr_fun (Character.distribution_eq_of_equiv μ (hX i) (hY i) e.some) f)

end Langlands.Endoscopy.ECR.OccurrenceTest
