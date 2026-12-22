import Langlands.Endoscopy.Transfer.Matching
import Langlands.Endoscopy.SimultaneousTransfer.SingleTransfer

/-! # Descent of a matching sum to connected centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology
namespace Langlands.Endoscopy.Transfer.Descent

open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u v z w

section
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Rational coordinates on the connected centralizer of a semisimple point. -/
structure Slice (α : G ≅ G) (M : GroupScheme (Spec (CommRingCat.of F))) where
  point : rationalPoints G
  model : SemisimpleModel α point
  iso : M ≅ identityComponent model.Z

def Slice.embed {α : G ≅ G} {M : GroupScheme (Spec (CommRingCat.of F))}
    (s : Slice α M) (x : rationalPoints M) : rationalPoints G :=
  rationalPoints.map (s.iso.hom ≫ identityComponentι s.model.Z ≫ s.model.i) x * s.point
end

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]

abbrev Rows (A : LocalMatching X Y) := ↥(A.N.rows Y.E)

/-- Stable and transferred integrals before multiplying by the target discriminant. -/
def stable (Y : StableSpace F) (p : Regular Y.φ) (g : Y.tests.Test) : ℂ :=
  stableOrbitalIntegral Y.S p (Y.S.representatives p) g

def sum (A : LocalMatching X Y) (p : Rows A) (f : X.tests.Test) : ℂ :=
  transferSum X.D (rawFactor A.A) p.val (A.reps p) f

/-- Matching at the identity only requires the equations in a neighborhood that
may depend on the source test. -/
def AtIdentity (A : LocalMatching X Y) : Prop :=
  ∀ f : X.tests.Test, ∃ g : Y.tests.Test,
    ∀ᶠ p in comap (fun p : Rows A => p.val.val) (𝓝 1), stable Y p.val g = sum A p f

/-- The target class parameter can distinguish several classes over a source parameter. -/
structure Parameters (A : LocalMatching X Y) (S : Type w) (T : Type z)
    [TopologicalSpace S] [TopologicalSpace T] where
  source : OrbitParameter X.α S
  target : StableParameter Y.E T
  norm : T → S
  compact : ∀ K, IsCompact K → IsCompact (norm ⁻¹' K)
  compatible : ∀ p : Rows A, ∀ x : Regular X.α, x.val ∈ A.N.locus Y.E p.val →
    norm (target.value (Y.E.project p.val.val)) = source.value x.val

variable {A : LocalMatching X Y} (C : Parameters A S T) (t : T)

def Parameters.label (p : Rows A) : T := C.target.value (Y.E.project p.val.val)

def Parameters.near : Filter (Rows A) := comap C.label (𝓝 t)

/-- A local parametrization of the matching classes by rational classes in
connected centralizers. Branches may repeat a semisimple point. -/
structure Chart where
  U : Set (Rows A)
  large : U ∈ C.near t
  I : Type v
  [finite : Fintype I]
  M : I → SourceSpace F
  V : StableSpace F
  src : ∀ i, Slice X.α (M i).G
  tgt : Slice Y.θ V.H
  center : C.target.value tgt.point = t
  lower : ∀ i, LocalMatching (M i) V
  q : U → Regular V.φ
  specializes : Tendsto (fun p => (q p).val) (comap Subtype.val (C.near t)) (𝓝 1)
  projects : ∀ p : U, geometricConjugate Y.θ (Y.E.project p.val.val.val)
    (tgt.embed (V.E.project (q p).val))
  regular : ∀ i p, q p ∈ (lower i).N.rows V.E
  reps : ∀ p : U, A.N.Representatives Y.E p.val.val
  classes : ∀ p : U, (Σ i, ↥((lower i).reps ⟨q p, regular i p⟩).reps) ≃ ↥(reps p).reps
  image : ∀ (p : U) i x, (classes p ⟨i,x⟩).val.val = (src i).embed x.val.val
  weight : U → ℂˣ

attribute [instance] Chart.finite

variable {C t}
namespace Chart
variable (D : Chart.{u,v,z,w} C t)

def filter : Filter D.U := comap Subtype.val (C.near t)

def row (i : D.I) (p : D.U) : Rows (D.lower i) := ⟨D.q p, D.regular i p⟩

abbrev Rep (i : D.I) (p : D.U) := ↥((D.lower i).reps (D.row i p)).reps

def upperFactor (i : D.I) (p : D.U) (x : D.Rep i p) : ℂ :=
  rawFactor A.A p.val.val (D.classes p ⟨i,x⟩).val

def lowerFactor (i : D.I) (p : D.U) (x : D.Rep i p) : ℂ :=
  (D.weight p : ℂ) * rawFactor (D.lower i).A (D.q p) x.val

/-- The relative comparison includes the transport of auxiliary lifts. -/
def Relative : Prop :=
  ∀ i p (x : D.Rep i p), D.upperFactor i p x ≠ 0 ∧ D.lowerFactor i p x ≠ 0 ∧
    ∀ r (y : D.Rep i r),
      D.upperFactor i p x * D.lowerFactor i r y = D.upperFactor i r y * D.lowerFactor i p x

def Absolute (c : D.I → ℂˣ) : Prop :=
  ∀ i p (x : D.Rep i p), D.upperFactor i p x = (c i : ℂ) * D.lowerFactor i p x

/-- The individual orbital integral on a slice agrees with the ambient one. -/
def Restricts (f : X.tests.Test) (h : ∀ i, (D.M i).tests.Test) : Prop :=
  ∀ᶠ p in D.filter, ∀ i (x : D.Rep i p),
    sourceOrbital X.D (D.classes p ⟨i,x⟩).val f = sourceOrbital (D.M i).D x.val (h i)

def Lifts : Prop :=
  ∀ k : D.V.tests.Test, ∃ g : Y.tests.Test,
    ∀ᶠ p in D.filter, stable Y p.val.val g = (D.weight p : ℂ) * stable D.V (D.q p) k

def LocalData : Prop :=
  D.Relative ∧ (∀ f, ∃ h, D.Restricts f h) ∧ D.Lifts ∧ ∀ i, AtIdentity (D.lower i)

end Chart
end

/-- The relative factor comparison implies the absolute descent formula. Local
transfer on centralizers, orbital descent and stable lifting then give transfer
on any parameter space covered by these charts and empty matching loci. -/
def SemisimpleDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F) (Y : StableSpace F)
    (A : LocalMatching X Y) {S : Type w} {T : Type z} [TopologicalSpace S] [TopologicalSpace T]
    (C : Parameters A S T),
    (∀ t (D : Chart.{u,v,z,w} C t), D.Relative →
      ∃ c : D.I → ℂˣ, D.Absolute c ∧
        ∀ f h, D.Restricts f h → ∀ᶠ p in D.filter,
          transferSum X.D (rawFactor A.A) p.val.val (D.reps p) f =
            (D.weight p : ℂ) * ∑ i, (c i : ℂ) * sum (D.lower i) (D.row i p) (h i)) ∧
    (∀ t (D : Chart.{u,v,z,w} C t), D.LocalData → ∀ f : X.tests.Test,
      ∃ g : Y.tests.Test, ∀ᶠ p in C.near t, Y.tests.orbital p.val g = A.rows.row p f) ∧
    (ZeroDimensionalSpace T →
      (∀ t, (∀ᶠ p in C.near t, A.N.locus Y.E p.val = ∅) ∨
        ∃ D : Chart.{u,v,z,w} C t, D.LocalData) →
      ∀ f : X.tests.Test, ∃ g : Y.tests.Test, Matches A.A f g)

end Langlands.Endoscopy.Transfer.Descent
