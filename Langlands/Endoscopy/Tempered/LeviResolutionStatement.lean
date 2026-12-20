import Langlands.Endoscopy.Tempered.TableOperatorDetectionStatement
import Langlands.Representation.Induction.OpenSubgroupRestriction
import Langlands.Representation.Induction.Equivalences

/-! # Inducing an operator resolution when the open subgroup meets every parabolic coset -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Induction

universe g r o j y t

namespace LeviSections
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] (A : ParabolicModel G M) (H : OpenSubgroup G)
  {V : Type r} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)

/-- The parabolic on the open subgroup. -/
abbrev Q := A.P.comap H.toSubgroup.subtype

/-- Include the normalizing character before restriction. -/
abbrev inducing := twist A.half.toMonoidHom (π.comp A.project)

abbrev restricted := openSubgroupInducingRepresentation A.P H (inducing A π)

/-- The inclusion of sections from an inducing summand using the unique
extension of a section from the open subgroup. -/
def includeSection (cover : ∀ x : G, ∃ p : A.P, ∃ h : H, x = (p : G) * h)
    {X : Type r} [AddCommGroup X] [Module ℂ X] {σ : Representation ℂ (Q A H) X}
    (inc : σ.IntertwiningMap (restricted A H π)) :
    (smoothInduced (Q A H) σ).IntertwiningMap ((A.ind π).comp H.toSubgroup.subtype) :=
  (openSubgroupInductionEquiv A.P H (inducing A π) cover).symm.toIntertwiningMap.comp
    (smoothInducedMap (Q A H) inc)

/-- Evaluate the normalized operator before applying the paired Levi extension. -/
abbrev output {w : A.Lift} (O : ParabolicModel.Operator π w)
    (f : SmoothFunctions A.P (inducing A π)) (h : H) :=
  eval A.P (inducing A (π.comp w.act.symm.toMonoidHom)) (O.normalized f) h

/-- The connected operators paired by postcomposition. -/
abbrev paired {X : Type y} [AddCommGroup X] [Module ℂ X]
    {σ τ : Representation ℂ (Q A H) X}
    (T : (smoothInduced (Q A H) σ).IntertwiningMap (smoothInduced (Q A H) τ))
    (B : τ.Equiv σ) := (smoothInducedMap (Q A H) B.toIntertwiningMap).comp T

variable {F : Type o} {Z : F → Type r} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
  {J : Type j} {Y : J → Type y} [∀ d, AddCommGroup (Y d)] [∀ d, Module ℂ (Y d)]

/-- A decomposition of the inducing representations on the intersection.
The restriction equations for the normalized maps and the diagonal equations
for the paired extensions are separate. -/
structure Decomposition (cover : ∀ x : G, ∃ p : A.P, ∃ h : H, x = (p : G) * h)
    (ρ : ∀ b, Representation ℂ M (Z b)) (w : A.Lift) (O : ∀ b, ParabolicModel.Operator (ρ b) w)
    (σ τ : ∀ d, Representation ℂ (Q A H) (Y d))
    (T : ∀ d, (smoothInduced (Q A H) (σ d)).IntertwiningMap (smoothInduced (Q A H) (τ d)))
    (B : ∀ d, (τ d).Equiv (σ d)) where
  I : F → Type t
  [fin : ∀ b, Fintype (I b)]
  X : ∀ b, I b → Type r
  [add : ∀ b k, AddCommGroup (X b k)]
  [mod : ∀ b k, Module ℂ (X b k)]
  δ : ∀ b k, Representation ℂ (Q A H) (X b k)
  inc : ∀ b k, (δ b k).IntertwiningMap (restricted A H (ρ b))
  proj : ∀ b k, Representation.IntertwiningMap (restricted A H (ρ b)) (δ b k)
  resolve : ∀ b, ∑ k, (inc b k).toLinearMap ∘ₗ (proj b k).toLinearMap = LinearMap.id
  injective : ∀ b k, Function.Injective (inc b k)
  tag : ∀ b, I b → Option J
  exchanged : ∀ b k, tag b k = none →
    (∀ x, proj b k ((O b).extension (inc b k x)) = 0) ∧
    ∀ f h, ∃ x, output A H (ρ b) (O b) (includeSection A H (ρ b) cover (inc b k) f) h = inc b k x
  fixed : ∀ b k d, tag b k = some d → ∃ e : (δ b k).Equiv (σ d),
    (∀ x, e (proj b k ((O b).extension (inc b k x))) = B d (e x)) ∧
    ∀ f h, output A H (ρ b) (O b) (includeSection A H (ρ b) cover (inc b k) f) h =
      inc b k (e.symm (eval (Q A H) (τ d) (T d (smoothInducedEquiv (Q A H) e f)) h))

attribute [instance] Decomposition.fin Decomposition.add Decomposition.mod
end LeviSections

open LeviSections

/-- The inducing resolution yields a block resolution of the full paired
operators on restriction, preserving all fixed-tag multiplicities. -/
def LeviResolutionStatement : Prop :=
  ∀ {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M) (H : OpenSubgroup G)
    (cover : ∀ x : G, ∃ p : A.P, ∃ h : H, x = (p : G) * h)
    {F : Type o} [Fintype F] {Z : F → Type r} [∀ b, AddCommGroup (Z b)] [∀ b, Module ℂ (Z b)]
    (ρ : ∀ b, Representation ℂ M (Z b)) (w : A.Lift) (O : ∀ b, ParabolicModel.Operator (ρ b) w),
    (∀ b, IsAdmissible (A.ind (ρ b))) →
    ∀ {J : Type j} [DecidableEq J] {Y : J → Type y} [∀ d, AddCommGroup (Y d)] [∀ d, Module ℂ (Y d)]
      (σ τ : ∀ d, Representation ℂ (Q A H) (Y d))
      (T : ∀ d, (smoothInduced (Q A H) (σ d)).IntertwiningMap (smoothInduced (Q A H) (τ d)))
      (B : ∀ d, (τ d).Equiv (σ d))
      (D : Decomposition.{g,r,o,j,y,t} A H cover ρ w O σ τ T B),
      ∃ S : BlockResolution.{g,j,max g y,t,o,max g r}
          (fun b => (A.ind (ρ b)).comp H.toSubgroup.subtype)
          (fun b => (O b).selfMap.toLinearMap) (fun d => smoothInduced (Q A H) (σ d))
          (fun d => paired A H (T d) (B d)),
        (∀ d, S.count d = ∑ b, ∑ k, if D.tag b k = some d then 1 else 0) ∧
        ∀ d, (∃ b k, S.tag b k = some d) ↔ ∃ b k, D.tag b k = some d

end Langlands.Endoscopy.Tempered
