import Langlands.Stabilization.Descent.DescentSecondComponent

/-! # The descent homomorphism to the three-factor quotient -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u v

/-- The six maps out of the three pairwise groups in VII.7.6. -/
structure DescentDiagram (Q₁ Q₂ Q₃ : Type u) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃] where
  I : Type u
  J : Type u
  K : Type u
  [grpI : Group I]
  [grpJ : Group J]
  [grpK : Group K]
  l12 : I →* Q₁
  r12 : I →* Q₂
  l13 : J →* Q₁
  r13 : J →* Q₃
  l23 : K →* Q₂
  r23 : K →* Q₃

attribute [instance] DescentDiagram.grpI DescentDiagram.grpJ DescentDiagram.grpK

namespace DescentDiagram

variable {Q₁ Q₂ Q₃ : Type u} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
  (R : DescentDiagram Q₁ Q₂ Q₃)

/-- Product of the three signed pairwise homomorphisms. -/
def relations : R.I × R.J × R.K →* Q₁ × Q₂ × Q₃ where
  toFun x := (R.l12 x.1 * R.l13 x.2.1, R.l23 x.2.2 / R.r12 x.1,
    (R.r13 x.2.1 * R.r23 x.2.2)⁻¹)
  map_one' := by simp
  map_mul' := by
    intros
    ext <;> simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- The quotient called `Q∞` in VII.7.6. -/
abbrev Infinity := (Q₁ × Q₂ × Q₃) ⧸ R.relations.range

def project : Q₁ × Q₂ × Q₃ →* R.Infinity := QuotientGroup.mk' R.relations.range

/-- The projected triples define a unique homomorphism on the classes. -/
def Descends {X : Type v} {U : Type u} [CommGroup U]
    (cls : X → U) (triple : X → Q₁ × Q₂ × Q₃) : Prop :=
  ∃! q : U →* R.Infinity, ∀ x, q (cls x) = R.project (triple x)

end DescentDiagram

namespace DescentAdelic

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  {P : DescentCover D S G} [Subsingleton D.A] {V : Type u} (A : DescentAdelic P V)

/-- A family of rational points gives a specified class via local central pairs. -/
def Represents (f : ∀ v, fixedGroup (A.place v).Λ (A.place v).H) (q : A.Q₂) : Prop :=
  ∃ d : A.Adeles, QuotientGroup.mk' A.diagonal.range d = q ∧
    ∀ v, ∃ (z : (A.place v).E.C) (y : (A.place v).T) (t : (A.place v).E.cycles),
      (A.place v).Q.c z * (A.place v).Q.π y = (f v).val ∧
      (A.place v).Q.IsPair z 1 y 1 t ∧
      d v = (A.place v).push.onH0 ((A.place v).E.classOf t)

/-- A family of admissible representatives with their first and third
components. The second component is computed from the lifts. -/
structure Representatives (U Q₁ Q₃ : Type u) where
  X : Type v
  cls : X → U
  onto : Function.Surjective cls
  first : X → Q₁
  lifts : X → A.Choice
  third : X → Q₃

namespace Representatives

variable {A} {U Q₁ Q₃ : Type u} [CommGroup U] [CommGroup Q₁] [CommGroup Q₃]
  (C : A.Representatives U Q₁ Q₃)

def triple (x : C.X) : Q₁ × A.Q₂ × Q₃ :=
  (C.first x, (C.lifts x).second, C.third x)

/-- Changes by rational and simply connected factors, or by the
three pairwise groups, measured before taking the quotient. -/
inductive Change (R : DescentDiagram Q₁ A.Q₂ Q₃) : C.X → C.X → Prop where
  | rational (x y : C.X) (g : fixedGroup Γ G)
      (h : ∀ v, fixedGroup (A.place v).Λ (A.place v).T)
      (one : C.first x = C.first y) (three : C.third x = C.third y)
      (two : ∀ v, ((C.lifts x).g v).val = ((C.lifts y).g v).val *
        (A.place v).Q.π (h v).val * (A.place v).base g.val) : Change R x y
  | pairwise (x y : C.X) (i : R.I) (j : R.J) (k : R.K)
      (f e : ∀ v, fixedGroup (A.place v).Λ (A.place v).H)
      (hi : A.Represents f (R.r12 i)) (hk : A.Represents e (R.l23 k))
      (one : C.first x = C.first y * (R.l12 i * R.l13 j))
      (three : C.third x = C.third y * (R.r13 j * R.r23 k)⁻¹)
      (two : ∀ v, (C.lifts x).g v = (C.lifts y).g v * e v / f v) : Change R x y

end Representatives

end DescentAdelic

/-- Descent through the choices of representatives, under the arithmetic
comparison and product-lifting hypotheses of VII.7.6. -/
def DescentInfinityStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ) [Subsingleton D.A]
    (S G : Type u) [Group S] [Group G] [MulDistribMulAction Γ S] [MulDistribMulAction Γ G]
    (P : DescentCover D S G) (V : Type u) (A : DescentAdelic P V)
    (U Q₁ Q₃ : Type u) [CommGroup U] [CommGroup Q₁] [CommGroup Q₃]
    (R : DescentDiagram Q₁ A.Q₂ Q₃) (C : A.Representatives.{u,v} U Q₁ Q₃),
    (∀ x y, C.cls x = C.cls y → Relation.EqvGen (C.Change R) x y) →
    (∀ x y, ∃ z, C.cls z = C.cls x * C.cls y ∧ C.first z = C.first x * C.first y ∧
      C.third z = C.third x * C.third y ∧ (C.lifts x).Product (C.lifts y) (C.lifts z)) →
    R.Descends C.cls C.triple

end Langlands.Stabilization.Descent
