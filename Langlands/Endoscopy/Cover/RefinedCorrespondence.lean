import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.Cover.QuasiSplit
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # The conditional refined correspondence for covers -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u v w r s p

namespace Refined

/-- Representatives of the irreducible admissible classes in the local
representation category, with the action on their underlying complex spaces. -/
structure Spectrum (X : Type*) [Group X] where
  irreducibleAdmissible : ∀ V : ModuleCat.{p} ℂ, Representation ℂ X V → Prop
  Class : Type p
  space : Class → ModuleCat.{p} ℂ
  action : ∀ a, Representation ℂ X (space a)
  valid : ∀ a, irreducibleAdmissible (space a) (action a)
  classify : ∀ (V : ModuleCat.{p} ℂ) (π : Representation ℂ X V), irreducibleAdmissible V π →
    ∃! a, Nonempty (Representation.Equiv π (action a))

/-- The central action on a genuine representation of the finite cover. -/
def Genuine {X : Type*} [Group X] {n : ℕ} (i : rootsOfUnity n ℂ →* X)
    (P : Spectrum X) (a : P.Class) : Prop :=
  ∀ z v, P.action a (i z) v = ((z : ℂˣ) : ℂ) • v

/-- Irreducible characters, used as isomorphism classes for finite groups. -/
abbrev Irr (C : Type*) [Group C] :=
  {χ : C → ℂ // ∃ (n : ℕ) (π : Representation ℂ C (Fin n → ℂ)),
    π.IsIrreducible ∧ ∀ g, χ g = LinearMap.trace ℂ _ (π g)}

/-- Centralizer of a parameter inside the dual group. -/
abbrev parameterCentralizer {D E L : Type*} [Group D] [Group E] [Group L]
    (j : D →* E) (f : L →* E) := (Subgroup.centralizer (Set.range f)).comap j

/-- A set of representatives for admissible L-parameters modulo dual-group
conjugacy. The two extra tests specify algebraicity and Jordan decomposition. -/
structure Parameters {D E W : Type*} [Group D] [Group E] [Group W]
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace W] (J : Type*) [Group J]
    (j : D →* E) (pW : E →* W) where
  algebraic : (J →* E) → Prop
  jordan : (W × J →* E) → Prop
  Class : Type p
  rep : Class → W × J →* E
  projection : ∀ a w h, pW (rep a (w,h)) = w
  continuous : ∀ a, Continuous (fun w => rep a (w,1))
  alg : ∀ a, algebraic ((rep a).comp (MonoidHom.inr W J))
  respects : ∀ a, jordan (rep a)
  classify : ∀ f : W × J →* E, (∀ w h, pW (f (w,h)) = w) →
    Continuous (fun w => f (w,1)) → algebraic (f.comp (MonoidHom.inr W J)) → jordan f →
    ∃! a, ∃ d, ∀ x, rep a x = j d * f x * (j d)⁻¹
  /-- The finite component group in the chosen refinement. -/
  component : Class → Type p
  [group : ∀ a, Group (component a)]
  [finite : ∀ a, Finite (component a)]
  quotient : ∀ a, parameterCentralizer j (rep a) →* component a
  onto : ∀ a, Function.Surjective (quotient a)
  kernel : ∀ a x, quotient a x = 1 ↔
    ∃ y ∈ connectedComponent (1 : parameterCentralizer j (rep a)),
      j (x * y⁻¹).val ∈ Subgroup.center E

attribute [instance] Parameters.group Parameters.finite

/-- A single parameter map, with one labelling of its fibers for each
Whittaker datum. -/
structure Assignment (Rep Param : Type*) (I : Param → Type*) (B : Type*) where
  parameter : Rep → Param
  label : B → ∀ π, I (parameter π)

namespace Assignment
variable {Rep Param B : Type*} {I : Param → Type*} (f : Assignment Rep Param I B)

def onFiber (b : B) (φ : Param) (π : {x // f.parameter x = φ}) : I φ :=
  π.property ▸ f.label b π.val

def IsRefined (nonarch : Prop) : Prop :=
  Function.Surjective f.parameter ∧ ∀ b φ, Function.Injective (f.onFiber b φ) ∧
    (nonarch → Function.Surjective (f.onFiber b φ))

def enhanced (b : B) (π : Rep) : Σ φ, I φ := ⟨f.parameter π, f.label b π⟩
end Assignment

section Geometry
variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (G H : GroupScheme (Spec (CommRingCat.of F)))

/-- Common adjoint quotient, tested on geometric points in characteristic zero. -/
def SameAdjoint : Prop :=
  ∃ (A : GroupScheme (Spec (CommRingCat.of F))) (f : G ⟶ A) (g : H ⟶ A),
    let a := G.affinePointsTarget f (CommAlgCat.of F K)
    let b := H.affinePointsTarget g (CommAlgCat.of F K)
    Function.Surjective a ∧ a.ker = Subgroup.center _ ∧
    Function.Surjective b ∧ b.ker = Subgroup.center _

variable [IsSepClosure F K] {W : Type v} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (J : Type w) [Group J]

/-- Ordinary inputs for one connected reductive group. No correspondence
is part of these data. -/
structure Ordinary (hG : IsConnectedReductive G) where
  D : Type r
  E : Type s
  [dualGroup : Group D]
  [extensionGroup : Group E]
  [dualTopology : TopologicalSpace D]
  [extensionTopology : TopologicalSpace E]
  S : GroupExtension D E W
  dual : DualExtension (fundamentalGroupGalois F G K hG) q S
  whittaker : Type p
  spectrum : Spectrum.{p} (ReductivePoints F G)
  params : Parameters.{p} J S.inl S.rightHom

attribute [instance] Ordinary.dualGroup Ordinary.extensionGroup Ordinary.dualTopology
  Ordinary.extensionTopology

end Geometry

section Twists
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W] {J : Type w} [Group J]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {S : GroupExtension D E W}
  {X G : Type u} [Group X] [Group G] [TopologicalSpace X]

/-- A character with its modulus and corresponding central cocycle. -/
structure Twist (ρ : Representation ℤ Γ M) where
  n : ℕ
  positive : n ≠ 0
  x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ
  t : TwoCocycle ρ
  represents : Represents ρ x t

def Twist.circle (a : Twist ρ) : PontryaginDual (TwoCocycle ρ) →ₜ* Circle where
  toFun κ := κ a.t
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    change Continuous (fun κ : TwoCocycle ρ →ₜ* Circle => κ a.t)
    exact continuous_eval_const a.t

variable (U : GroupExtension (PontryaginDual (TwoCocycle ρ)) X G)
  (hc : U.inl.range ≤ Subgroup.center X) (A : DualExtension ρ q S)

/-- The two sides of the correspondence for one cover. -/
structure Sides (J : Type w) [Group J] (a : Twist ρ) where
  spectrum : Spectrum.{p} (FinitePushout U hc a.x)
  params : Parameters.{p} J (CoveredLGroup.inl A a.t) (CoveredLGroup.projection A a.t)

variable {U hc A} {a b : Twist ρ} (P : Sides U hc A J a) (Q : Sides U hc A J b)

abbrev Sides.genuine := {π : P.spectrum.Class // Genuine (finiteExtension U hc a.x).inl P.spectrum π}
abbrev Sides.labels (φ : P.params.Class) := Irr (P.params.component φ)

/-- The input comparison of (2.6.3) and Construction 2.3.7. The cochain
goes from `b` to `a` on the L-side. The cover isomorphism goes the other way.
The circle coordinates allow the two moduli to differ. -/
structure Change (c : C(W, AnalyticDual ρ)) where
  ξ : GroupTheory.CentralPushout U hc (kernelToCenter a.circle) ≃ₜ*
    GroupTheory.CentralPushout U hc (kernelToCenter b.circle)
  fixes : ∀ z, ξ ((changeKernel U hc a.circle).inl z) = (changeKernel U hc b.circle).inl z
  projection : ∀ x, (changeKernel U hc b.circle).rightHom (ξ x) =
    (changeKernel U hc a.circle).rightHom x
  pull : Q.genuine ≃ P.genuine
  intertwines : ∀ π, ∃ e : P.spectrum.space (pull π).val ≃ₗ[ℂ] Q.spectrum.space π.val,
    ∀ x y z, ξ (changeKernelMap U hc a.circle x) =
      (changeKernel U hc b.circle).inl z * changeKernelMap U hc b.circle y →
    ∀ v, e (P.spectrum.action (pull π).val (toFinitePushout U hc a.x x) v) =
      (z : ℂ) • Q.spectrum.action π.val (toFinitePushout U hc b.x y) (e v)
  push : Q.params.Class ≃ P.params.Class
  conjugate : ∀ φ, ∃ d : D, ∀ x : W × J,
    (P.params.rep (push φ) x).val =
      S.inl d * (CoveredLGroup.κ A (c x.1) * (Q.params.rep φ x).val) * (S.inl d)⁻¹
  component : ∀ φ, Q.params.component φ ≃* P.params.component (push φ)

variable {B : Type p}

/-- Both the parameter and its Whittaker-dependent label are transported.
For the label we compare characters after identifying component groups. -/
def Compatible {c : C(W, AnalyticDual ρ)} (e : Change P Q c)
    (f : Assignment P.genuine P.params.Class P.labels B)
    (g : Assignment Q.genuine Q.params.Class Q.labels B) : Prop :=
  ∀ π, ∃ h : f.parameter (e.pull π) = e.push (g.parameter π),
    ∀ w z, (h ▸ f.label w (e.pull π) : P.labels (e.push (g.parameter π))).val
      (e.component (g.parameter π) z) = (g.label w π).val z

end Twists

section Correspondence

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) {W : Type v} [Group W] [TopologicalSpace W]
  (q : W →ₜ* (K ≃ₐ[F] K)) (J : Type w) [Group J]

/-- The ordinary refined correspondence in the given local models for
all connected reductive groups with the specified adjoint group. -/
def OrdinaryHypothesis
    (O : ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H),
      Ordinary.{u,v,w,r,s,p} F K H q J hH) (nonarch : Prop) : Prop :=
  ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H),
    SameAdjoint F K G H →
    let T := O H hH
    ∃ f : Assignment T.spectrum.Class T.params.Class
      (fun φ => Irr (T.params.component φ)) T.whittaker, f.IsRefined nonarch

end Correspondence
end Refined

open Refined

/-- Kaletha, Theorem 2.6.2, for the finite covers attached to the
pseudo-fundamental group. This is an implication for specified local
models, with the ordinary refined correspondence as its premise. -/
def RefinedCorrespondenceStatement
    (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F] [T2Space F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G)
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (J : Type w) [Group J]
    (O : ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsConnectedReductive H),
      Ordinary.{u,v,w,r,s,p} F K H q J hH)
    (_ : Nonempty (O G hG.isConnectedReductive).whittaker)
    {X : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (U : GroupExtension (PseudoFundamental F K G hG.isConnectedReductive) X (ReductivePoints F G))
    (hc : U.inl.range ≤ Subgroup.center X) (_ : TopologicalGroup.IsSES U.inl U.rightHom)
    (P : ∀ a, Sides U hc (O G hG.isConnectedReductive).dual J a)
    (change : ∀ a b c, IsBoundedCochain c → CoveredLGroup.IsTransition q b.t a.t c →
      Change (P a) (P b) c) : Prop :=
  OrdinaryHypothesis F K G q J O (TotallyDisconnectedSpace F) →
    ∃ f : ∀ a, Assignment (P a).genuine (P a).params.Class (P a).labels
        (O G hG.isConnectedReductive).whittaker,
      (∀ a, (f a).IsRefined (TotallyDisconnectedSpace F)) ∧
      ∀ a b c h h', Compatible (P a) (P b) (change a b c h h') (f a) (f b)

end Langlands.Endoscopy.Cover
