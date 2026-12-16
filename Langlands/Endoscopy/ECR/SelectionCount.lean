import Langlands.Endoscopy.ECR.OuterOccurrence

/-! # Recovering the selected fixed step from ordinary character tests -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open TwistedExtension MeasureTheory HarmonicAnalysis BaseChange OccurrenceTest
open scoped Classical
universe a b u v r w

namespace OccurrenceTest.Counter
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] {θ : MulAut G} {P Q : OccurrenceTest.{u,v} G}
    {B : SmoothRep.{0,u,v} ℂ G} {T : TwistedExtension θ B.representation}
    {f : List (Fixed.{u,v} θ)} {p : List (Paired.{u,v} θ)}
    (C : P.Counter μ) (D : Q.Counter μ) (hp : P.Symmetric θ)
    (s : Series B T f p) (h : B.IsAdmissible)

include hp s in
theorem none_fixed (hc : C.eval (Character.distribution μ B.representation h) = 0) :
    ∀ i, ¬ P.accepts (f.get i).rep := by
  have hc' := C.fixed_count hp s h (k := 0) (by decide) (by simpa using hc)
  intro i hi
  have hm : i ∈ Finset.univ.filter (fun j => P.accepts (f.get j).rep) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  rw [Finset.card_eq_zero.mp hc'] at hm
  exact Finset.notMem_empty i hm

include hp s in
/-- A nonvanishing refinement of a symmetric count of one detects the unique
accepted step. No symmetry of the refinement is needed. -/
theorem refine_single (sub : ∀ Y, Q.accepts Y → P.accepts Y)
    (hc : C.eval (Character.distribution μ B.representation h) = 1)
    (hd : D.eval (Character.distribution μ B.representation h) ≠ 0) :
    ∃ i, (∀ j, P.accepts (f.get j).rep ↔ j = i) ∧ Q.accepts (f.get i).rep := by
  have hc' := C.fixed_count hp s h (k := 1) le_rfl (by simpa using hc)
  have total := C.on_series hp s h
  rw [hc, hc'] at total
  have ht := Nat.cast_injective (R := ℂ) ((Nat.cast_one (R := ℂ)).trans total)
  have noPair : (Finset.univ.filter fun j => P.accepts
      ((p.get j).rep.subrepresentation (p.get j).pair.left)) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc'
  have iff_i (j) : P.accepts (f.get j).rep ↔ j = i := by
    simpa using (Finset.ext_iff.mp hi j)
  refine ⟨i,iff_i,?_⟩
  by_contra hq
  apply hd
  have hf (j) : D.eval ((f.get j).ordinary μ) = 0 := by
    have hn : ¬ Q.accepts (f.get j).rep := by
      intro hj
      exact hq ((iff_i j).mp (sub _ hj) ▸ hj)
    exact (D.irreducible _ (f.get j).adm (f.get j).simple).trans (ite_eq_right hn)
  have ht' (j) : D.eval ((p.get j).ordinary μ) = 0 := by
    let y := p.get j
    have hl : ¬ P.accepts (y.rep.subrepresentation y.pair.left) := by
      intro hj
      exact Finset.notMem_empty j (noPair ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
    have h₁ : ¬ Q.accepts (y.rep.subrepresentation y.pair.left) := fun h' => hl (sub _ h')
    have h₂ : ¬ Q.accepts (y.rep.subrepresentation y.pair.right) :=
      fun h' => hl ((hp y).mpr (sub _ h'))
    change D.eval (y.ordinary μ) = 0
    unfold Paired.ordinary
    rw [map_add]
    exact (congrArg₂ (· + ·)
      (D.irreducible (y.rep.subrepresentation y.pair.left) (sub_adm y.adm _) y.pair.simpleLeft)
      (D.irreducible (y.rep.subrepresentation y.pair.right) (sub_adm y.adm _) y.pair.simpleRight)).trans
      (by rw [ite_eq_right h₁, ite_eq_right h₂, add_zero])
  rw [s.ordinary μ h, map_add, map_sum, map_sum]
  simp only [hf, ht', Finset.sum_const_zero, add_zero]

end OccurrenceTest.Counter

namespace Selection
variable {H : Type a} {K : Type b} [Group H] [Group K]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [MeasurableSpace (H × K)] [BorelSpace (H × K)] {ν : Measure (H × K)} [ν.IsHaarMeasure]
    {α : MulAut H} {β : MulAut K} {R : Type r} [AddCommGroup R] [Module ℂ R]
    {τ : Representation ℂ H R} (A : TwistedExtension α τ) (ha : IsAdmissible τ)
    (hi : τ.IsIrreducible) {f : List (Fixed.{max a b,u} (MulEquiv.prodCongr α β))}
    {p : List (Paired.{max a b,u} (MulEquiv.prodCongr α β))}
    {B : SmoothRep.{0,max a b,u} ℂ (H × K)}
    {T : TwistedExtension (MulEquiv.prodCongr α β) B.representation}
    (s : Series B T f p) (h : B.IsAdmissible) (C : (outerType.{a,b,u} K τ).Counter ν)

include s in
theorem absent_of_count (hc : C.eval (Character.distribution ν B.representation h) = 0) :
    (ofFixed A ha hi f).Absent := by
  intro i e
  exact C.none_fixed (outer_symmetric A β) s h hc i ((outer_fixed ha hi (f.get i)).mpr e)

/-- The outer count isolates an occurrence. The middle test identifies its class. -/
def singleOfCounts {W : Type w} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ K W}
    (hπ : π.IsIrreducible) (D : (middleType.{a,b,u} τ π).Counter ν)
    (hc : C.eval (Character.distribution ν B.representation h) = 1)
    (hd : D.eval (Character.distribution ν B.representation h) ≠ 0) :
    (ofFixed A ha hi f).Single π := by
  have he := C.refine_single D (outer_symmetric A β) s h (fun _ => middle_implies_outer π hπ) hc hd
  let i := he.choose
  have hu : ∀ j, (outerType K τ).accepts (f.get j).rep ↔ j = i := he.choose_spec.1
  let e := ((outer_fixed ha hi (f.get i)).mp ((hu i).mpr rfl)).some
  exact ⟨i,e,((middle_fixed π ha hi (f.get i) e).mp he.choose_spec.2).some,
    fun j hj h' => hj ((hu j).mp ((outer_fixed ha hi (f.get j)).mpr h'))⟩

end Selection
end Langlands.Endoscopy.ECR
