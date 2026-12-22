import Langlands.Endoscopy.Cover.QuasiSplit
import Langlands.GroupTheory.UniversalCentralExtension

/-! # Descent of Kaletha covers to the cokernel of the simply connected map -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s t

/-- Point separation as used in the Pontryagin duality argument. -/
def CircleSeparates (K : Type*) [Group K] [TopologicalSpace K] : Prop :=
  ∀ k l : K, k ≠ l → ∃ χ : K →ₜ* Circle, χ k ≠ χ l

/-- The separation theorem of Pontryagin duality for locally compact
Hausdorff abelian groups. -/
def LCASeparation : Prop :=
  ∀ (Y : Type v) [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [LocallyCompactSpace Y], CircleSeparates Y

/-- The image contains all commutators, as in Remark 2.4.4. -/
def AbelianCokernel {H X : Type*} [Group H] [Group X] (i : H →* X) : Prop :=
  ∀ x y : X, x * y * (y * x)⁻¹ ∈ i.range

section
variable {K : Type u} {X : Type v} {G : Type w} {U : Type r} {C : Type s} {H : Type t}
  [CommGroup K] [Group X] [Group G] [Group U] [CommGroup C] [Group H]
  [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace U]
  [TopologicalSpace C] (D : GroupExtension K X G) (R : GroupExtension U G C)

/-- A central extension over the cokernel with a topological identification
of the original group as its pullback over `G`. -/
def IsDescent {Y : Type*} [Group Y] [TopologicalSpace Y] (B : GroupExtension K Y C)
    (a : X →ₜ* Y) : Prop :=
  B.inl.range ≤ Subgroup.center Y ∧ TopologicalGroup.IsSES B.inl B.rightHom ∧
  a.toMonoidHom.comp D.inl = B.inl ∧
  ∃ h : B.rightHom.comp a.toMonoidHom = R.rightHom.comp D.rightHom,
    let e := pullbackLift B.rightHom R.rightHom a.toMonoidHom D.rightHom h
    Function.Bijective e ∧ IsOpenQuotientMap e

/-- Existence of a descent, without choosing the original lift in the definition. -/
def Descends : Prop :=
  ∃ (Y : Type v) (_ : Group Y) (_ : TopologicalSpace Y) (_ : IsTopologicalGroup Y)
    (B : GroupExtension K Y C) (a : X →ₜ* Y), IsDescent D R B a

/-- The stronger conclusion supplies a quotient by the image of the given lift. -/
def DescendsBy (i : H →* X) : Prop :=
  ∃ (Y : Type v) (_ : CommGroup Y) (_ : TopologicalSpace Y) (_ : IsTopologicalGroup Y)
    (_ : T2Space Y) (_ : LocallyCompactSpace Y) (B : GroupExtension K Y C) (a : X →ₜ* Y),
    IsDescent D R B a ∧ IsOpenQuotientMap a ∧ a.toMonoidHom.ker = i.range

/-- The genuine characters in Proposition 2.4.2(3) live on the actual
pushouts by circle characters. -/
def AllCircleGenuine (hc : D.inl.range ≤ Subgroup.center X) : Prop :=
  ∀ z : K →ₜ* Circle, Nonempty (CharacterOver (changeKernel D hc z).inl Circle.toUnits)

end

/-- The commutator calculation for the presentation, stable under changes
of compact kernel and reparametrization of the simply connected group. -/
def PresentationCokernel : Prop :=
  (∀ (K : Type u) (A : Type v) (T : Type w) (U : Type r) (H : Type s) (G : Type t)
    [Group K] [CommGroup A] [CommGroup T] [Group U] [Group H] [Group G]
    (P : TorusPresentation U H G T) (D : GroupExtension K A T)
    (σ : U →* A) (hσ : D.rightHom.comp σ = P.torusMap),
    AbelianCokernel (P.scLift D σ hσ)) ∧
  ∀ (K : Type u) (X : Type v) (G : Type w) (H : Type r) (B : Type s) (J : Type t)
    [CommGroup K] [Group X] [Group G] [Group H] [CommGroup B] [Group J]
    [TopologicalSpace K] [TopologicalSpace B]
    (D : GroupExtension K X G) (hc : D.inl.range ≤ Subgroup.center X)
    (i : H →* X) (z : K →ₜ* B) (j : J →* H),
    AbelianCokernel i → Function.Surjective j →
    AbelianCokernel (i.comp j) ∧ AbelianCokernel ((changeKernelMap D hc z).comp i)

/-- Kaletha, Fact 2.4.1, Proposition 2.4.2 and Corollary 2.4.3. Here
`p` maps the simply connected points onto their image `U`, whose inclusion
in `G` and quotient `C` form the second exact row. -/
def AbelianDescentStatement : Prop :=
  PresentationCokernel.{u,v,w,r,s,t} ∧
  (∀ (Z : Type u) [CommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z],
    CircleSeparates (PontryaginDual Z)) ∧
  (LCASeparation.{v} →
  ∀ (K : Type u) (X : Type v) (G : Type w) (U : Type r) (C : Type s) (H : Type t)
    [CommGroup K] [Group X] [Group G] [Group U] [CommGroup C] [Group H] [Group.IsPerfect H]
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace U]
    [TopologicalSpace C] [TopologicalSpace H] [IsTopologicalGroup K] [IsTopologicalGroup X]
    [T2Space K] [T2Space X] [T2Space G] [CompactSpace K] [LocallyCompactSpace X]
    (D : GroupExtension K X G) (R : GroupExtension U G C)
    (hc : D.inl.range ≤ Subgroup.center X) (_ : TopologicalGroup.IsSES D.inl D.rightHom)
    (_ : TopologicalGroup.IsSES R.inl R.rightHom) (_ : CircleSeparates K)
    (p : H →* U) (i : H →* X) (_ : IsOpenQuotientMap p) (_ : Continuous i)
    (_ : D.rightHom.comp i = R.inl.comp p) (_ : AbelianCokernel i),
    (∀ h, i h ∈ D.inl.range ↔ p h = 1) ∧
    (p.ker ≤ i.ker ↔ Descends D R) ∧ (p.ker ≤ i.ker ↔ AllCircleGenuine D hc) ∧
    (p.ker ≤ i.ker → DescendsBy D R i) ∧ (Function.Injective p → DescendsBy D R i))

end Langlands.Endoscopy.Cover
