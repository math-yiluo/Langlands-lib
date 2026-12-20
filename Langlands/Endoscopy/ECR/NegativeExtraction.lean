import Langlands.Endoscopy.ECR.ProductJacquet
import Langlands.Endoscopy.CoTempered.MixedPoints
import Langlands.Endoscopy.CoTempered.MixedEndpoint
import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Representation.Classification.MoeglinWaldspurgerDerivativeToolkit

/-! # Iterating negative cuspidal extraction along an induced GL head -/

noncomputable section
namespace Langlands.Endoscopy.ECR.NegativeExtraction
open _root_.CategoryTheory Langlands.MoeglinWaldspurger Langlands.MoeglinWaldspurger.Derivation
open Langlands.Classification.LeftCuspidalDerivative Langlands.Aubert.General
open SmoothRep MixedProductTensor Langlands.Endoscopy.Classification CoTempered.MixedEndpoint CoTempered.MixedPoints
universe u v w

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) {U : Type w}
  (G : ℕ → LocalGroup.{u}) [∀ n, NonarchimedeanGroup (G n).X]

/-- The parabolic removing one copy of the distinguished cuspidal line. The
index `n` measures the rank added to the fixed classical tail. -/
structure Cut (d n : ℕ) where
  P : Subgroup (G (d+n)).X
  M : Subgroup (G (d+n)).X
  V : Subgroup (G (d+n)).X
  split : IsSemidirectDecomposition P M V
  closed : IsClosed (V : Set (G (d+n)).X)
  modulus : IsUnimodularModulus V closed
  coord : letI := T.topology; M ≃ₜ* GeneralLinear d F.Carrier × (G n).X

abbrev GLObject (n : ℕ) := letI := T.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier)
abbrev GroupObject (n : ℕ) := SmoothRep.{0,u,max u v} ℂ (G n).X

/-- Induction with one fixed tail. `associate` is the direction of transitivity
needed to split off an initial cuspidal factor. -/
structure Line (U : Type w) where
  name : ∀ n, IrreducibleIsoClass.{0,u,max u v} ℂ (G n).X → U
  induce : ∀ n, GLObject.{u,v} F T n → GroupObject.{u,v} G n
  mono : letI := T.topology; ∀ n (Y Z : GLObject.{u,v} F T n), IsSubrepresentation Y Z →
    IsSubrepresentation (induce n Y) (induce n Z)
  finite : letI := T.topology; ∀ n (Y : GLObject.{u,v} F T n), Y.HasFiniteLength → (induce n Y).HasFiniteLength
  cut : ∀ n, Cut F T G ρ.rank n
  associate : letI := T.topology; ∀ n (y : ℤ) (Y : GLObject.{u,v} F T n), Y.HasFiniteLength →
    IsSubrepresentation
      (induce (ρ.rank+n) ((T.binaryNormalizedProductFunctor ρ.rank n).obj
        ((cuspRep F T ρ x y).obj,Y)))
      ((normalizedInductionFunctor (cut n).split (cut n).closed).obj
        (pullback (cut n).coord (externalObj ((cuspRep F T ρ x y).obj,induce n Y))))

variable {F T ρ x G} (L : Line F T ρ x G U)
namespace Line

/-- Read **one** derivative at the given exponent as the multiplicity in the
transported normalized Jacquet module. A bound permits a truncated spectrum. -/
def Reads (b : ℕ) (N : ℕ → Module.End ℕ (U →₀ ℕ)) (allowed : ℕ → Prop) : Prop :=
  letI := T.topology
  ∀ n, ρ.rank + n ≤ b → ∀ (π : GroupObject.{u,v} G (ρ.rank+n)) (hπ : π.IsIrreducible),
    ∃ hJ : (pullback (L.cut n).coord.symm ((jacquetFunctor (L.cut n).split
        (L.cut n).closed).obj π)).HasFiniteLength,
    ∀ (y : ℤ) (e : ℕ), allowed e → 2 ≤ e → 2 * (x + (y : ℝ)) + (e : ℝ) = 1 →
    ∀ (C : GroupObject.{u,v} G n) (hC : C.IsIrreducible),
      N e (atom (L.name _ (irreducibleIsoClass π hπ))) (L.name n (irreducibleIsoClass C hC)) =
        IrreducibleGrothendieckProof.compositionMultiplicity ⟨_,hJ⟩
          (externalObj ((cuspRep F T ρ x y).obj,C))

/-- The classical class occurs **as a subrepresentation** after inducing an
actual representative of the GL head. -/
def rel (b : ℕ) (a : Multisegment) (z : U) : Prop :=
  letI := T.topology
  ∃ (n : ℕ), n ≤ b ∧ ∃ (Y : GLObject.{u,v} F T n) (hY : Y.IsIrreducible),
    HeadClass F T ρ x a n (irreducibleIsoClass Y hY) ∧
    ∃ (π : GroupObject.{u,v} G n) (hπ : π.IsIrreducible), L.name n (irreducibleIsoClass π hπ) = z ∧
      IsSubrepresentation π (L.induce n Y)

variable {L} {b : ℕ} {N : ℕ → Module.End ℕ (U →₀ ℕ)} {allowed : ℕ → Prop}

/-- The first cuspidal factor can be removed while retaining an embedding
on the remaining group. The inducing representation `Y` can be reducible. -/
theorem Reads.step (h : L.Reads b N allowed) {y : ℤ} {e : ℕ} (he : allowed e)
    (he' : 2 ≤ e) (hy : 2 * (x + (y : ℝ)) + (e : ℝ) = 1)
    {n : ℕ} (hn : ρ.rank+n ≤ b) (Y : GLObject.{u,v} F T n)
    (hY : letI := T.topology; Y.HasFiniteLength) (π : GroupObject.{u,v} G (ρ.rank+n)) (hπ : π.IsIrreducible)
    (hi : letI := T.topology; IsSubrepresentation π
      (L.induce (ρ.rank+n) ((T.binaryNormalizedProductFunctor ρ.rank n).obj
        ((cuspRep F T ρ x y).obj,Y)))) :
    ∃ (C : GroupObject.{u,v} G n) (hC : C.IsIrreducible),
      IsSubrepresentation C (L.induce n Y) ∧
      N e (atom (L.name _ (irreducibleIsoClass π hπ))) (L.name n (irreducibleIsoClass C hC)) ≠ 0 := by
  let := T.topology
  obtain ⟨hJ,coeff⟩ := h n hn π hπ
  have hmap := InducedMap.of_embedding hπ
    (hi.trans (L.associate n y Y hY))
  obtain ⟨C,hC,hsub,hpos⟩ := hmap.residual_count (L.cut n).modulus
    (cuspRep F T ρ x y).property.1 (cuspRep F T ρ x y).property.2.1 (L.finite n Y hY) hJ
  exact ⟨C,hC,hsub,by rw [coeff y e he he' hy C hC]; exact hpos.ne'⟩

private theorem follow {P : Module.End ℕ (U →₀ ℕ)} {v : U →₀ ℕ} {z w : U}
    (h : v z ≠ 0) (h' : P (atom z) w ≠ 0) : P v w ≠ 0 := by
  have hv : atom z ≤ v := by
    intro j
    by_cases hj : z = j
    · subst j
      simp only [atom, Finsupp.single_eq_same]
      omega
    · simp [atom, hj]
  obtain ⟨r,hr⟩ := exists_add_of_le hv
  rw [hr, map_add, Finsupp.add_apply]
  omega

/-- An embedding through the ordered GL power gives a nonzero coefficient of
the undivided classical power. -/
theorem Reads.power (h : L.Reads b N allowed) {y : ℤ} {e : ℕ} (he : allowed e)
    (he' : 2 ≤ e) (hy : 2 * (x + (y : ℝ)) + (e : ℝ) = 1)
    {m : ℕ} (D : GLObject.{u,v} F T m) (hD : letI := T.topology; D.HasFiniteLength)
    (k : ℕ) (hn : powerRank ρ.rank k m ≤ b)
    (π : GroupObject.{u,v} G (powerRank ρ.rank k m)) (hπ : π.IsIrreducible)
    (hi : IsSubrepresentation π (L.induce _ (powerProduct F T (cuspRep F T ρ x y) k D))) :
    ∃ (C : GroupObject.{u,v} G m) (hC : C.IsIrreducible),
      IsSubrepresentation C (L.induce m D) ∧
      (N e ^ k) (atom (L.name _ (irreducibleIsoClass π hπ)))
        (L.name m (irreducibleIsoClass C hC)) ≠ 0 := by
  let := T.topology
  induction k with
  | zero => exact ⟨π,hπ,hi,by simp [atom, powerRank]⟩
  | succ k ih =>
    have hf := powerProduct_hasFiniteLength (cuspRep F T ρ x y) k hD
    obtain ⟨C,hC,hsub,hpos⟩ := h.step he he' hy (n := powerRank ρ.rank k m) hn _ hf π hπ hi
    obtain ⟨B,hB,hBsub,hBpos⟩ := ih ((Nat.le_add_left _ ρ.rank).trans hn) C hC hsub
    refine ⟨B,hB,hBsub,?_⟩
    rw [pow_succ, Module.End.mul_apply]
    exact follow hpos hBpos

/-- Negative classical extraction from the highest left derivative relation on
the GL line. No assertion of maximality on the classical group is needed. -/
theorem Reads.extract (h : L.Reads b N allowed) :
    ∀ a z, L.rel b a z → ∀ (y : ℤ) (e : ℕ), allowed e → 2 ≤ e →
    2 * (x + (y : ℝ)) + (e : ℝ) = 1 →
    ∀ k a', Highest.{u,v} F T ρ x a y k a' →
    ∃ z', L.rel b a' z' ∧ (N e ^ k) (atom z) z' ≠ 0 := by
  let := T.topology
  rintro a z ⟨n,hn,Y,hY,hhead,π,hπ,rfl,hi⟩ y e he he' hy k a' hd
  obtain ⟨σ,hσ⟩ := headClass_exists F T ρ x a' _ rfl
  obtain ⟨hr,R,hR,D,hD,hRY,hDσ,_,hsub⟩ := hd _ σ hhead hσ
  subst n
  obtain ⟨i⟩ := (irreducibleIsoClass_eq_iff hR hY).mp hRY
  have hi' := hi.trans (L.mono _ _ _ (isSubrepresentation_of_iso_left i hsub))
  obtain ⟨C,hC,hCsub,hpos⟩ := h.power he he' hy D (hasFiniteLength_of_isIrreducible hD)
    k hn π hπ hi'
  rw [powerRank_eq] at hn
  refine ⟨_,⟨_,(Nat.le_add_left _ _).trans hn,D,hD,?_,C,hC,rfl,hCsub⟩,hpos⟩
  rw [← hDσ] at hσ
  exact hσ

end Line
end Langlands.Endoscopy.ECR.NegativeExtraction
