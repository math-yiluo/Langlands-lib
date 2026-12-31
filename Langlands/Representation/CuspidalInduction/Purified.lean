import Langlands.Representation.CuspidalInduction.CutStep
import Langlands.Representation.CuspidalInduction.SameFactors

/-! The actual purified family at all lower depths, its refinement maps,
variation and face identities. No compactness of the full stabilizer. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w a d
variable {G : Type u} [Group G] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V}

namespace CutStep
variable [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {X : Type a} {I : Type d} {b : ℝ≥0} (A : CutStep π T X I b)

theorem value_same {x y : T} {s t : ℝ≥0}
    (k : A.K x s = A.K y t) (h : A.incident x ⊆ A.incident y) :
    A.value x s ≤ A.value y t := by
  apply iSup_le
  intro i
  have e : A.pair x s i.val = A.pair y t i.val :=
    Factors.same k (congrArg (fun H => A.U i.val ⊓ H) k) (congrArg (fun H => A.Q i.val ⊓ H) k)
  rw [e]
  exact le_iSup (fun j : A.incident y =>
    (A.pair y t j.val).spaceOn (A.R (A.top j.val)).range) ⟨i.val,h i.property⟩

local instance kc (x : T) (s : ℝ≥0) : CompactSpace (A.K x s) :=
  isCompact_iff_compactSpace.mp (A.compact x s)

variable [T2Space G] [TotallyDisconnectedSpace G]

def purified {s : ℝ≥0} (hs : s < b) (x : T) : Module.End κ V :=
  (A.layer x hs).proj (A.units x s) A.smooth

variable {s : ℝ≥0} (hs : s < b)

theorem central_new (x : T) : Central (π.comp (A.K x s).subtype) (A.purified hs x) :=
  (A.layer x hs).isCentral (A.units x s) A.smooth

theorem image_new (x : T) : (A.purified hs x).range = A.value x s :=
  (A.layer x hs).range (A.units x s) A.smooth

theorem refines : Refines A.old (A.purified hs) := by
  have sub (x : T) := (A.old_at x hs).smaller (A.central_new hs x)
    ((A.image_new hs x).le.trans (A.downward x hs))
  exact ⟨fun x => (sub x).1,fun x => (sub x).2⟩

theorem constant_new {x y : T} (k : A.K x s = A.K y s) (h : A.incident x = A.incident y) :
    A.purified hs x = A.purified hs y :=
  central_match k (A.central_new hs x) (A.central_new hs y) (by
    rw [A.image_new,A.image_new]
    exact le_antisymm (A.value_same k h.subset) (A.value_same k.symm h.symm.subset))

theorem finite_new (old : ∀ x, FiniteDimensional κ (A.old x).range) (x : T) :
    FiniteDimensional κ (A.purified hs x).range :=
  (A.refines hs).finite old x

variable [ContinuousConstSMul G T]

theorem equiv_new : Equivariant π (A.purified hs) := by
  intro g x v
  exact ((A.layer x hs).translate (A.layer (g • x) hs) (A.units x s) (A.units (g • x) s) A.smooth g (A.conjugate g x s)
    (A.moves x _ hs g rfl) (A.moves _ _ hs _ (inv_smul_smul g x)) v).symm

theorem nearby_faces (x : T) :
    ∀ᶠ y in 𝓝 x, ∀ v, A.purified hs x (A.purified hs y v) = A.purified hs y v ∧
      A.purified hs y (A.purified hs x v) = A.purified hs y v := by
  have h : Tendsto (fun y : T => (y,s)) (𝓝 x) (𝓝 (x,s)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  filter_upwards [h.eventually (A.nearby (x,s)),h.eventually (A.variation (x,s) hs)]
    with y hy le
  exact (A.layer x hs).face (A.layer y hs) (A.units x s) (A.units y s) A.smooth hy.1 le

theorem face_new {x y : T} {C : Set T} (hx : x ∈ closure C)
    (fixed : ∀ t ∈ C, A.K t s = A.K y s ∧ A.incident t = A.incident y)
    (v : V) : A.purified hs x (A.purified hs y v) = A.purified hs y v ∧
      A.purified hs y (A.purified hs x v) = A.purified hs y v := by
  obtain ⟨t,ht,he⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (A.nearby_faces hs x)).exists
  rw [← A.constant_new hs (fixed t ht).1 (fixed t ht).2]
  exact he v

end CutStep
end CuspidalInduction
