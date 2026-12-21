import Langlands.Representation.Aubert.CutTerminalEffectivity
import Langlands.Representation.Aubert.SubgroupComplexNaturality

/-! # Functoriality on the finite length matrix cut quotients -/

noncomputable section
namespace Langlands.Aubert.ActualCutComplex
open GeneralLinear SmoothRep
universe u v
set_option maxHeartbeats 450000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData) {n : ℕ}

section Maps
variable {U V W : Type v} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear n E.Carrier) U}
    {σ : Representation ℂ (GeneralLinear n E.Carrier) V}
    {τ : Representation ℂ (GeneralLinear n E.Carrier) W}
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ)

/-- Apply normalized induction after taking the Jacquet map for one cut set. -/
def termMap (s : Finset (Fin (n - 1))) :
    (Transition.term D (shape s) ρ).IntertwiningMap (Transition.term D (shape s) σ) :=
  letI := D.topology
  letI := D.generalLinearTopologicalGroup n
  D.normalizedParabolicInducedMap (shape s) (D.normalizedJacquetMap (shape s) f)

private theorem termMap_square {s t : Finset (Fin (n - 1))} (h : s ⊆ t) :
    (termMap D f t).toLinearMap ∘ₗ (diagram D ρ).map h =
      (diagram D σ).map h ∘ₗ (termMap D f s).toLinearMap := by
  let := D.topology
  have hv (v : (shape s).JacquetModule ρ) :
      D.normalizedJacquetMap (shape t) f (Transition.quotient ρ
        (unipotentSubgroup_le_of_cuts_subset (by simpa using h)) v) =
      Transition.quotient σ (unipotentSubgroup_le_of_cuts_subset (by simpa using h))
        (D.normalizedJacquetMap (shape s) f v) := by
    obtain ⟨x,rfl⟩ := (shape s).jacquetMk_surjective ρ v
    rfl
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext a
  exact hv (Induction.eval _ _ x a)

/-- The intertwiner in one degree of the ordinary cut complex. -/
def degreeMap (k : ℕ) :
    (degreeRepresentation D ρ k).IntertwiningMap (degreeRepresentation D σ k) where
  toLinearMap := CutComplex.Diagram.mapDegree (diagram D ρ) (diagram D σ)
    (fun s => (termMap D f s).toLinearMap) k
  isIntertwining' a := LinearMap.ext fun x => by
    funext s
    exact (termMap D f s.1).isIntertwining _ _ a (x s)

theorem degreeMap_d (k : ℕ) (x : (diagram D ρ).Degree k) :
    degreeMap D f (k+1) (differential D ρ k x) = differential D σ k (degreeMap D f k x) :=
  CutComplex.Diagram.mapDegree_differential (diagram D ρ) (diagram D σ)
    (fun s => (termMap D f s).toLinearMap) (fun h => termMap_square D f h) k x

theorem degreeMap_comp (k : ℕ) (x : (diagram D ρ).Degree k) :
    degreeMap D (g.comp f) k x = degreeMap D g k (degreeMap D f k x) := by
  let := D.topology
  funext s
  have hv (v : (shape s.1).JacquetModule ρ) :
      D.normalizedJacquetMap (shape s.1) (g.comp f) v =
        D.normalizedJacquetMap (shape s.1) g (D.normalizedJacquetMap (shape s.1) f v) := by
    obtain ⟨y,rfl⟩ := (shape s.1).jacquetMk_surjective ρ v
    rfl
  apply Subtype.ext
  apply Subtype.ext
  funext a
  exact hv (Induction.eval _ _ (x s) a)

theorem degreeMap_id (k : ℕ) (x : (diagram D ρ).Degree k) :
    degreeMap D (Representation.IntertwiningMap.id ρ) k x = x := by
  let := D.topology
  funext s
  have hv (v : (shape s.1).JacquetModule ρ) :
      D.normalizedJacquetMap (shape s.1) (Representation.IntertwiningMap.id ρ) v = v := by
    obtain ⟨y,rfl⟩ := (shape s.1).jacquetMk_surjective ρ v
    rfl
  apply Subtype.ext
  apply Subtype.ext
  funext a
  exact hv (Induction.eval _ _ (x s) a)

theorem degreeMap_zero (k : ℕ) (x : (diagram D ρ).Degree k) :
    degreeMap D (0 : ρ.IntertwiningMap σ) k x = 0 := by
  let := D.topology
  funext s
  have hv (v : (shape s.1).JacquetModule ρ) :
      D.normalizedJacquetMap (shape s.1) (0 : ρ.IntertwiningMap σ) v = 0 := by
    obtain ⟨y,rfl⟩ := (shape s.1).jacquetMk_surjective ρ v
    exact map_zero ((shape s.1).jacquetMk σ)
  apply Subtype.ext
  apply Subtype.ext
  funext a
  exact hv (Induction.eval _ _ (x s) a)

end Maps

variable {A B C : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}
    (hA : letI := D.topology; A.HasFiniteLength) (hB : letI := D.topology; B.HasFiniteLength)
    (hC : letI := D.topology; C.HasFiniteLength)
    (f : letI := D.topology; A.representation.IntertwiningMap B.representation)
    (g : letI := D.topology; B.representation.IntertwiningMap C.representation)

/-- The ordinary projection, including the identity in degree zero. -/
def terminalProjection (k : ℕ) : letI := D.topology
    (degreeRepresentation D A.representation k).IntertwiningMap
      (terminalObject.{u,v} E D A hA k).val.representation := by
  letI := D.topology
  cases k with
  | zero => exact Representation.IntertwiningMap.id _
  | succ i => exact SmoothRep.hom (cokernelπ (finiteDifferential.{u,v} E D A hA i))

theorem terminalProjection_surjective (k : ℕ) : letI := D.topology
    Function.Surjective (terminalProjection D hA k) := by
  let := D.topology
  cases k with
  | zero => exact Function.surjective_id
  | succ i =>
    exact SmoothRep.mkQ_surjective _
      (SmoothRep.hom (finiteDifferential.{u,v} E D A hA i)).range

/-- Pass the degree map to the cokernel of the incoming differential. -/
def terminalMap (f : letI := D.topology; A.representation.IntertwiningMap B.representation)
    (k : ℕ) : letI := D.topology
    (terminalObject.{u,v} E D A hA k).val.representation.IntertwiningMap
      (terminalObject.{u,v} E D B hB k).val.representation := by
  letI := D.topology
  cases k with
  | zero => exact degreeMap D f 0
  | succ i =>
    let R := (SmoothRep.hom (finiteDifferential.{u,v} E D A hA i)).range.toSubmodule
    let S := (SmoothRep.hom (finiteDifferential.{u,v} E D B hB i)).range.toSubmodule
    let F := degreeMap D f (i+1)
    have hs : R ≤ S.comap F.toLinearMap := by
      rintro _ ⟨x,rfl⟩
      exact ⟨degreeMap D f i x,(degreeMap_d D f i x).symm⟩
    refine ⟨R.mapQ S F.toLinearMap hs, fun a => LinearMap.ext fun x => ?_⟩
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective R x
    exact congrArg S.mkQ (F.isIntertwining _ _ a y)

theorem terminalMap_projection (k : ℕ) : letI := D.topology
    ∀ x, terminalMap.{u,v} D hA hB f k (terminalProjection.{u,v} D hA k x) =
      terminalProjection.{u,v} D hB k (degreeMap D f k x) := by
  let := D.topology
  cases k <;> intro x <;> rfl

theorem terminalMap_comp (k : ℕ) : letI := D.topology
    terminalMap.{u,v} D hA hC (g.comp f) k =
      (terminalMap.{u,v} D hB hC g k).comp (terminalMap.{u,v} D hA hB f k) := by
  let := D.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := terminalProjection_surjective.{u,v} D hA k x
  change terminalMap.{u,v} D hA hC (g.comp f) k (terminalProjection.{u,v} D hA k y) =
    terminalMap.{u,v} D hB hC g k
      (terminalMap.{u,v} D hA hB f k (terminalProjection.{u,v} D hA k y))
  rw [terminalMap_projection, terminalMap_projection, terminalMap_projection, degreeMap_comp]

theorem terminalMap_id (k : ℕ) : letI := D.topology
    terminalMap.{u,v} D hA hA (Representation.IntertwiningMap.id A.representation) k =
      Representation.IntertwiningMap.id _ := by
  let := D.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := terminalProjection_surjective.{u,v} D hA k x
  change terminalMap.{u,v} D hA hA (Representation.IntertwiningMap.id A.representation) k
      (terminalProjection.{u,v} D hA k y) = terminalProjection.{u,v} D hA k y
  rw [terminalMap_projection, degreeMap_id]

theorem terminalMap_zero (k : ℕ) : letI := D.topology
    terminalMap.{u,v} D hA hB 0 k = 0 := by
  let := D.topology
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := terminalProjection_surjective.{u,v} D hA k x
  change terminalMap.{u,v} D hA hB 0 k (terminalProjection.{u,v} D hA k y) = 0
  rw [terminalMap_projection, degreeMap_zero, map_zero]

end Langlands.Aubert.ActualCutComplex
