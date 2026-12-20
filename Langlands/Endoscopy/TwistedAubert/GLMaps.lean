import Langlands.Endoscopy.TwistedAubert.GLResolution
import Langlands.Representation.Aubert.SubgroupComplexNaturality
import Langlands.Representation.Parabolic.InductionExactnessProof
import Langlands.Representation.Parabolic.NormalizedJacquetExactnessProof

/-! # Equivariant maps and exactness on the signed GL complexes -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open Aubert Aubert.ActualCutComplex Aubert.Twisted GeneralLinear
universe u v
set_option maxHeartbeats 1300000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n : ℕ} (X Y Z : GLComplex.{u,v} D n)
    (f : (action D X.A).IntertwiningMap (action D Y.A))
    (q : (action D Y.A).IntertwiningMap (action D Z.A))

/-- Apply the normalized Jacquet map to the values of the induced function. -/
def termMap (s : Cuts n) :
    (Transition.term D (shape s) (action D X.A)).IntertwiningMap
      (Transition.term D (shape s) (action D Y.A)) :=
  letI := D.topology
  letI := D.generalLinearTopologicalGroup n
  D.normalizedParabolicInducedMap (shape s) (D.normalizedJacquetMap (shape s) f)

private theorem termMap_square {s t : Cuts n} (h : s ⊆ t) :
    (termMap X Y f t).toLinearMap ∘ₗ (diagram D (action D X.A)).map h =
      (diagram D (action D Y.A)).map h ∘ₗ (termMap X Y f s).toLinearMap := by
  let := D.topology
  have hv (v : (shape s).JacquetModule (action D X.A)) :
      D.normalizedJacquetMap (shape t) f (Transition.quotient (action D X.A)
        (unipotentSubgroup_le_of_cuts_subset (by simpa using h)) v) =
      Transition.quotient (action D Y.A) (unipotentSubgroup_le_of_cuts_subset (by simpa using h))
        (D.normalizedJacquetMap (shape s) f v) := by
    obtain ⟨x,rfl⟩ := (shape s).jacquetMk_surjective (action D X.A) v
    rfl
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact hv (Induction.eval _ _ x g)

/-- The degree map for the normalized induction–Jacquet diagram. -/
def degreeMap (k : ℕ) : letI := D.topology
    (X.traceDiagram.ρ k).IntertwiningMap (Y.traceDiagram.ρ k) :=
  letI := D.topology
  { toLinearMap := CutComplex.Diagram.mapDegree (diagram D (action D X.A))
      (diagram D (action D Y.A)) (fun s => (termMap X Y f s).toLinearMap) k
    isIntertwining' := fun g => LinearMap.ext fun x => by
      funext s
      exact (termMap X Y f s.1).isIntertwining _ _ g (x s) }

theorem degreeMap_d (k : ℕ) : letI := D.topology
    ∀ x, degreeMap X Y f (k+1) (X.traceDiagram.d k x) =
      Y.traceDiagram.d k (degreeMap X Y f k x) :=
  letI := D.topology
  CutComplex.Diagram.mapDegree_differential (diagram D (action D X.A))
    (diagram D (action D Y.A)) (fun s => (termMap X Y f s).toLinearMap)
    (fun h => termMap_square X Y f h) k

private theorem termMap_unsigned (hθ : X.θ = Y.θ) (hT : ∀ x, f (X.T x) = Y.T (f x))
    (s : Cuts n) (x : Term D (action D X.A) (reflect s)) :
    unsigned D Y.θ Y.A Y.T Y.ht Y.m Y.c s (termMap X Y f (reflect s) x) =
      termMap X Y f s (unsigned D X.θ X.A X.T X.ht X.m X.c s x) := by
  let := D.topology
  have hv (v : (shape (reflect s)).JacquetModule (action D X.A)) :
      coefficient D Y.θ Y.A Y.T Y.ht Y.m s (D.normalizedJacquetMap (shape (reflect s)) f v) =
      D.normalizedJacquetMap (shape s) f (coefficient D X.θ X.A X.T X.ht X.m s v) := by
    obtain ⟨a,rfl⟩ := (shape (reflect s)).jacquetMk_surjective (action D X.A) v
    exact congrArg ((shape s).jacquetMk (action D Y.A)) (hT a).symm
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change coefficient D Y.θ Y.A Y.T Y.ht Y.m s
    (D.normalizedJacquetMap (shape (reflect s)) f (Induction.eval _ _ x (Y.θ.symm g))) = _
  rw [hv]
  have he : Y.θ.symm g = X.θ.symm g := by rw [hθ]
  rw [he]
  rfl

/-- Naturality for the signed action, with the orientation at the source cut set. -/
theorem degreeMap_op (hθ : X.θ = Y.θ) (hT : ∀ x, f (X.T x) = Y.T (f x)) (k : ℕ) :
    letI := D.topology
    ∀ x, Y.traceDiagram.op k (degreeMap X Y f k x) =
      degreeMap X Y f k (X.traceDiagram.op k x) := by
  let := D.topology
  intro x
  funext s
  let t : {s : Cuts n // s.card = k} := ⟨reflect s.1,(Finset.card_map _).trans s.2⟩
  change orientationSign (roots n) t.1 • unsigned D Y.θ Y.A Y.T Y.ht Y.m Y.c s.1
    (termMap X Y f t.1 (x t)) = termMap X Y f s.1
      (orientationSign (roots n) t.1 • unsigned D X.θ X.A X.T X.ht X.m X.c s.1 (x t))
  rw [map_smul]
  exact congrArg (fun z => orientationSign (roots n) t.1 • z)
    (termMap_unsigned X Y f hθ hT s.1 (x t))

private theorem termMap_exact (hi : Function.Injective f) (hs : Function.Surjective q)
    (he : f.toLinearMap.range = q.toLinearMap.ker) (s : Cuts n) :
    Function.Injective (termMap X Y f s) ∧
    (termMap X Y f s).toLinearMap.range = (termMap Y Z q s).toLinearMap.ker ∧
    Function.Surjective (termMap Y Z q s) := by
  let := D.topology
  let B := shape s
  have ej := D.normalizedJacquetMap_exact B f q Y.A.isSmooth hi hs he
  have hn := Parabolic.normalizedInductionExactness E D B
    (B.JacquetModule (action D X.A)) (B.JacquetModule (action D Y.A)) (B.JacquetModule (action D Z.A))
    (D.normalizedJacquet B (action D X.A)) (D.normalizedJacquet B (action D Y.A))
    (D.normalizedJacquet B (action D Z.A))
    (D.normalizedJacquetMap B f) (D.normalizedJacquetMap B q)
    (D.isSmooth_normalizedJacquet B X.A.isSmooth) (D.isSmooth_normalizedJacquet B Y.A.isSmooth)
    (D.isSmooth_normalizedJacquet B Z.A.isSmooth) ej.1 ej.2.2 ej.2.1
  exact hn

/-- Every degree preserves short exact sequences, including degrees with no cuts. -/
theorem degreeMap_exact (hi : Function.Injective f) (hs : Function.Surjective q)
    (he : f.toLinearMap.range = q.toLinearMap.ker) (k : ℕ) : letI := D.topology
    Function.Injective (degreeMap X Y f k) ∧
    (degreeMap X Y f k).toLinearMap.range = (degreeMap Y Z q k).toLinearMap.ker ∧
    Function.Surjective (degreeMap Y Z q k) := by
  let := D.topology
  have e := termMap_exact X Y Z f q hi hs he
  refine ⟨fun x y h => ?_, ?_, fun y => ?_⟩
  · funext s
    exact (e s.1).1 (congrFun h s)
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext s
      change (termMap Y Z q s.1).toLinearMap ((termMap X Y f s.1).toLinearMap (x s)) = 0
      rw [← LinearMap.mem_ker, ← (e s.1).2.1]
      exact ⟨x s,rfl⟩
    · intro h
      have hy (s : {s : Cuts n // s.card = k}) :
          ∃ a : Term D (action D X.A) s.1, termMap X Y f s.1 a = y s := by
        change y s ∈ (termMap X Y f s.1).toLinearMap.range
        rw [(e s.1).2.1]
        have hq : (degreeMap Y Z q k).toLinearMap y = 0 := h
        exact congrFun hq s
      choose x hx using hy
      exact ⟨x,funext hx⟩
  · choose x hx using fun s : {s : Cuts n // s.card = k} => (e s.1).2.2 (y s)
    exact ⟨x,funext hx⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex
