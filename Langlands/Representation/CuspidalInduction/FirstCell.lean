import Langlands.Representation.CuspidalInduction.Detection

/-! First cells and a finite subdivision of a closed segment. Keep the
starting point in the first-cell function. Only for simplices and a vertex
will it be necessary to prove independence from that point. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
universe u v w
variable {Y : Type u} {X : Type v} [PartialOrder X]
    {V : Type w} [AddCommGroup V] [Module κ V]
    {P : Y → Module.End κ V} {seg : Y → Y → Set Y}
    {face : Y → Y → Prop} {first : Y → Y → Y}

/-- A common first open subsegment from a to each of y and z,
with b lying on its closure. -/
def advances (face : Y → Y → Prop) (first : Y → Y → Y) (y z a b : Y) : Prop :=
  first a y = first a z ∧ face b (first a y)

/-- Straight segments satisfy this relation with the parameter Y taken to be
points, and faces compared via the carriers of the points. -/
structure FirstCells (face : Y → Y → Prop) (seg : Y → Y → Set Y) (first : Y → Y → Y) :
    Prop where
  near : ∀ a z, first a z ∈ seg a z
  coface : ∀ a z, face a (first a z)
  finite : ∀ a z, ∀ y ∈ seg a z, Relation.ReflTransGen (advances face first y z) a y

def FirstIdentity (P : Y → Module.End κ V) (first : Y → Y → Y) : Prop :=
  ∀ a z v, P z (P a v) = P z (P (first a z) v)

theorem Consistent.first_rule (c : Consistent face seg P) {a y z : Y} (hy : y ∈ seg a z)
    (h : face a y) (v : V) : P z (P a v) = P z (P y v) := by
  rw [← c.convex a z y hy, (c.nest a y h v).2]

theorem first_iff (f : FirstCells face seg first) (idem : ∀ a v, P a (P a v) = P a v)
    (nest : ∀ a b, face a b → ∀ v, P a (P b v) = P b v ∧ P b (P a v) = P b v) :
    Consistent face seg P ↔ FirstIdentity P first := by
  refine ⟨fun c a z => c.first_rule (f.near a z) (f.coface a z), fun h => ⟨idem,nest,?_⟩⟩
  intro a z y hy
  have aux : ∀ b, Relation.ReflTransGen (advances face first y z) b y →
      ∀ v, P z (P y (P b v)) = P z (P b v) := by
    intro b path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro v
      rw [idem]
    | @head a b step _ ih =>
      intro v
      have eqy : P y (P a v) = P y (P b (P (first a y) v)) := by
        rw [(nest b _ step.2 v).1,h a y v]
      have eqz : P z (P a v) = P z (P b (P (first a y) v)) := by
        rw [(nest b _ step.2 v).1,h a z v,step.1]
      rw [eqy,ih,← eqz]
  exact aux a (f.finite a z y hy)

/-- A cell lies between two others if the incidence is witnessed by actual
points. This avoids choosing barycentres to test a geodesic. -/
def betweenCells (q : Y → X) (seg : Y → Y → Set Y) (a b : X) : Set X :=
  {y | ∃ x z, ∃ t ∈ seg x z, q x = a ∧ q z = b ∧ q t = y}

theorem descend_cells {q : Y → X} (onto : Function.Surjective q)
    (Q : X → Module.End κ V) (c : Consistent (fun a b => q a ≤ q b) seg (Q ∘ q)) :
    Consistent (· ≤ ·) (betweenCells q seg) Q := by
  constructor
  · intro x
    obtain ⟨a,rfl⟩ := onto x
    exact c.idem a
  · intro x y h
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    exact c.nest a b h
  · rintro _ _ _ ⟨a,b,y,hy,rfl,rfl,rfl⟩
    exact c.convex a b y hy

theorem pullback_cells {Z : Type*} [PartialOrder Z] {segX : X → X → Set X}
    {Q : X → Module.End κ V} (c : Consistent (· ≤ ·) segX Q)
    (q : Z →o X) {segZ : Z → Z → Set Z}
    (carrier : ∀ a b, ∀ t ∈ segZ a b, q t ∈ segX (q a) (q b)) :
    Consistent (· ≤ ·) segZ (Q ∘ q) :=
  ⟨fun a => c.idem (q a),fun a b h => c.nest (q a) (q b) (q.monotone h),
    fun a b t h => c.convex _ _ _ (carrier a b t h)⟩

end CuspidalInduction
