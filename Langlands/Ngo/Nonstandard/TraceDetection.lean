import Langlands.Ngo.Counting.GradedMultiplicity
import Langlands.Ngo.Nonstandard.PerverseTrace
import Langlands.Geometry.Perverse.FiniteLengthProof
import WeilConjectures.WeilSheaf.TraceFunctionOps

/-! # Recovering arithmetic perverse constituents from trace functions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting

attribute [local instance 30000] adicDerived

section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (t : TStructure C) {A : Type*} [AddCommGroup A] (χ : C → A)
    (hi : ∀ {X Y : C}, (X ≅ Y) → χ X = χ Y)
    (he : ∀ T : Triangle C, T ∈ distTriang C → χ T.obj₂ = χ T.obj₁ + χ T.obj₃)

include hi he

private theorem sum_trunc (K : C) (a : ℤ) [t.IsGE K a] (b : ℤ) :
    χ ((t.truncLE b).obj K) = ∑ i ∈ Finset.Icc a b, χ ((t.truncGELE i i).obj K) := by
  by_cases h : b < a
  · have hz := (t.isGE_iff_isZero_truncLE_obj b (b+1) rfl K).mp (t.isGE_of_ge K _ a (by omega))
    have h0 := he _ (contractible_distinguished (0 : C))
    rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty, hi hz.isoZero]
    exact (add_left_cancel ((add_zero _).trans h0)).symm
  have hf := t.isIso_truncLE_map_truncLEι_app (b - 1) b (by omega) K
  have step : χ ((t.truncLE b).obj K) =
      χ ((t.truncLE (b-1)).obj K) + χ ((t.truncGELE b b).obj K) :=
    (he _ (t.triangleLEGE_distinguished (b - 1) b (by omega) ((t.truncLE b).obj K))).trans
      (congrArg (· + χ ((t.truncGELE b b).obj K)) (hi (@asIso _ _ _ _ _ hf)))
  have hI : Finset.Icc a b = insert b (Finset.Icc a (b-1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [step, sum_trunc K a (b-1), hI, Finset.sum_insert (by simp), add_comm]
termination_by (b + 1 - a).toNat
decreasing_by omega

theorem sum_of_pieces (K : C) (a b : ℤ) [t.IsGE K a] [t.IsLE K b] :
    χ K = ∑ i ∈ Finset.Icc a b, χ ((t.truncGELE i i).obj K) :=
  (hi (asIso ((t.truncLEι b).app K)).symm).trans (sum_trunc t χ hi he K a b)

end

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

private local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
private local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
private local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

/-- A point of the base together with a positive extension degree. -/
abbrev TraceTest {k : Type u} [Field k] [Fintype k] (Y : Over (Spec (.of k))) :=
  Σ d : ℕ+, Y.hom.fieldPoints (FiniteField.galoisExtension k d.val)

/-- Collect all arithmetic traces in one additive invariant. -/
def traceFamily (K : Db ℓ X.left) : TraceTest X → PadicAlgCl ℓ :=
  fun z => arithmeticTrace ℓ X z.1.val z.2 K

theorem traceFamily_iso {K L : Db ℓ X.left} (e : K ≅ L) :
    traceFamily ℓ X K = traceFamily ℓ X L :=
  funext fun z => arithmeticTrace_iso ℓ X z.1.val z.2 e

theorem traceFamily_triangle (T : Triangle (Db ℓ X.left)) (ht : T ∈ distTriang _) :
    traceFamily ℓ X T.obj₂ = traceFamily ℓ X T.obj₁ + traceFamily ℓ X T.obj₃ :=
  funext fun z => arithmeticTrace_triangle ℓ X z.1.val z.2 T ht

theorem traceFamily_shift (K : Db ℓ X.left) (i : ℤ) :
    traceFamily ℓ X (K⟦i⟧) = (i.negOnePow : ℤ) • traceFamily ℓ X K := by
  funext z
  exact (WeilComplex.traceFunction_eq_of_iso ((weilRealizationShiftIso ℓ X i).app K)
    z.1.val z.2).trans (WeilComplex.traceFunction_shift _ i _ _)

/-- Trace functions on a bounded complex are alternating sums of the
trace functions of the perverse cohomology objects in any bounding interval. -/
theorem traceFamily_perverse (hX : HasMiddleCut ℓ X.left 0) (K : Db ℓ X.left)
    (a b : ℤ) [(middleTStructure ℓ X.left hX).IsGE K a] [(middleTStructure ℓ X.left hX).IsLE K b] :
    traceFamily ℓ X K = ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) •
      traceFamily ℓ X ((perverseCohomology ℓ X.left hX i).obj K).obj := by
  let s := middleTStructure ℓ X.left hX
  rw [sum_of_pieces s (traceFamily ℓ X) (traceFamily_iso ℓ X) (traceFamily_triangle ℓ X) K a b]
  apply Finset.sum_congr rfl
  intro i _
  rw [traceFamily_iso ℓ X (gradedPieceIso s K i), traceFamily_shift, Int.negOnePow_neg]
  rfl

/-- Simple perverse classes satisfying a property of their representatives. -/
def simpleClasses (P : Heart ℓ X.left → Prop) : Set (Skeleton (Heart ℓ X.left)) :=
  {x | ∃ S, Simple S ∧ P S ∧ toSkeleton S = x}

/-- Evaluate the invariant on one representative of each isomorphism class. -/
def classTrace (a : Skeleton (Heart ℓ X.left)) : TraceTest X → PadicAlgCl ℓ :=
  traceFamily ℓ X ((fromSkeleton _).obj a).obj

/-- A criterion for recovering the graded semisimplifications. The degree
condition and independence are only needed on the permitted simple classes. -/
theorem common_perverse_of_trace_eq (hX : HasMiddleCut ℓ X.left 0) (K L : Db ℓ X.left)
    (P : ℤ → Heart ℓ X.left → Prop)
    (hK : ∀ i, OnSimpleSubquotients (P i) ((perverseCohomology ℓ X.left hX i).obj K))
    (hL : ∀ i, OnSimpleSubquotients (P i) ((perverseCohomology ℓ X.left hX i).obj L))
    (hp : ∀ i j, ∀ x ∈ simpleClasses ℓ X (P i), x ∈ simpleClasses ℓ X (P j) → i = j)
    (hind : LinearIndepOn ℤ (classTrace ℓ X) (⋃ i, simpleClasses ℓ X (P i)))
    (he : traceFamily ℓ X K = traceFamily ℓ X L) (i : ℤ) :
    CommonSemisimplification ((perverseCohomology ℓ X.left hX i).obj K)
      ((perverseCohomology ℓ X.left hX i).obj L) := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have len := finiteLength k (.inl inferInstance) ℓ Fact.out X.left X.hom
  let s := middleTStructure ℓ X.left hX
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le X.hom
  have hb := middle_bounded ℓ hX d hd
  obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hb K
  obtain ⟨⟨c, hc⟩, ⟨e, he'⟩⟩ := hb L
  let m := min (min a c) i
  let n := max (max b e) i
  have := s.isGE_of_ge K m a (by unfold m; omega)
  have := s.isGE_of_ge L m c (by unfold m; omega)
  have := s.isLE_of_le K b n (by unfold n; omega)
  have := s.isLE_of_le L e n (by unfold n; omega)
  let χ : Heart ℓ X.left → TraceTest X → PadicAlgCl ℓ := fun M => traceFamily ℓ X M.obj
  rw [traceFamily_perverse ℓ X hX K m n, traceFamily_perverse ℓ X hX L m n] at he
  refine common_of_alternating_sum len (Finset.Icc m n) P
    (fun j => (perverseCohomology ℓ X.left hX j).obj K)
    (fun j => (perverseCohomology ℓ X.left hX j).obj L)
    hK hL (fun j _ k _ => hp j k) χ ?_ ?_ (hind.mono ?_) he i
    (Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
  · intro M N f
    exact traceFamily_iso ℓ X ((heart ℓ X.left).ι.mapIso f)
  · intro T ht
    obtain ⟨δ, hδ⟩ := (heart_shortExact_iff ℓ hX T).mp ht
    exact traceFamily_triangle ℓ X (Triangle.mk T.f.hom T.g.hom δ) hδ
  · intro x hx
    obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩

end Langlands.Ngo.Nonstandard
