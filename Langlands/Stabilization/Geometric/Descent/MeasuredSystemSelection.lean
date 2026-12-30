import Langlands.Stabilization.Geometric.Descent.MeasuredSelection

/-! # Measured inner sums from a single solution of the coefficient recursion -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}

theorem HasRationalSum.iff_eq {c : χ.SS S} {g : RationalFibre q c → ℂ} {x y : ℂ}
    (h : HasRationalSum K c g x) : HasRationalSum K c g y ↔ y = x := by
  constructor
  · intro hy
    exact (hy (fun d => d.val.2.rep) (fun d => d.val.2.mk_rep)).2.trans
      (h (fun d => d.val.2.rep) (fun d => d.val.2.mk_rep)).2.symm
  · rintro rfl
    exact h

namespace MeasuredOrbit

variable {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p)
    (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)

/-- Use the original coefficient family before normalizing any lines. -/
def problem : CoefficientCase.{u,v,w,r} F :=
  ⟨X.H, X.E.center, X.E.character χ, S, X.U, X.D, X.C⟩

structure SystemInput (B : W.RawFamilies) (f : RawInvariant χ S) : Prop where
  mem : X.problem ∈ W.cases
  finite : X.H.FiniteLocalUnipotent
  descent : X.PairDescent f (B.a mem)

theorem SystemInput.inputs {B : W.RawFamilies} {f : RawInvariant χ S}
    {X : MeasuredOrbit.{u,v,w,r} p} (J : X.SystemInput B f) : X.Inputs f :=
  ⟨J.finite, W.elliptic J.mem, B.K J.mem, B.a J.mem, B.source J.mem, J.descent⟩

theorem endoscopicValue_eq (hm : X.problem ∈ W.cases) (hdim : DescendantDimensionStatement.{u})
    (hn : ¬ CentralΓ q A (A.orbital a)) (ih : SmallerUnipotentComparison W G) :
    X.endoscopicValue = X.value := by
  have hs := hdim rationalComponentRatio F G Q X.H q p.i p.s X.l X.E
    (fun hc => hn (p.central_iff.mpr fun _ => hc))
  have he := X.C.eqOn_unipotent coefficientRecursion (W.elliptic hm) (ih _ hm hs)
  unfold endoscopicValue value JordanSlice.GermTransport.lineOrbitSum
  congr 1
  apply congrArg finsum
  funext b
  exact congrArg (_ * ·) (he (X.D.ΓunipAt_subset _ b.property))

/-- The ambient projections away from the unipotent part and one measured
presentation per class admitting a bounded lift. -/
structure SystemData (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S) : Prop where
  admissible : A.admissibleΓ (A.orbital a)
  projection : ∀ t ∈ A.Γell, A.semisimple t = A.semisimple (A.orbital a) → t ∉ A.Γunip →
    (B.a h).Projection (q := q) C t (B.K h)
  cover : ∀ d : RationalFibre q (A.semisimple (A.orbital a)),
    Nonempty (RationalFibre.BoundedRep (B.K h) d) →
      ∃ (p : RationalFibre.BoundedRep (B.K h) d) (X : MeasuredOrbit.{u,v,w,r} p),
        X.SystemInput B (B.a h)

/-- A choice of endoscopic inner sums in the given coefficient system. -/
def SystemSelection (a : χ.OrbitalClass S)
    (g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ) : Prop :=
  ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ (p : RationalFibre.BoundedRep (B.K h) d) (X : MeasuredOrbit.{u,v,w,r} p),
      X.SystemInput B (B.a h) ∧ X.endoscopicValue = g d

namespace SystemData

variable {B h} (O : SystemData B h a)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A (A.orbital a))
    (ih : SmallerUnipotentComparison W G)

include O in
theorem ambient : ProjectionData (q := q) C a (B.K h) (B.a h) := by
  refine ⟨(B.source h).unramified, O.admissible, (B.source h).good, (B.source h).adelic,
    W.elliptic h, ?_⟩
  intro t ht he
  by_cases hu : t ∈ A.Γunip
  · apply (B.source h).projection_of_unipotent ht hu
    rw [DistributionBasis.admissibleΓ, he]
    exact O.admissible
  exact O.projection t ht he hu

include O hl hp hdim hn ih in
theorem selection_iff (g : RationalFibre q (A.semisimple (A.orbital a)) → ℂ) :
    SystemSelection B h a g ↔ Selection.{u,v,w,r} A a (B.K h) (B.a h) g := by
  constructor
  · intro hg d hd
    obtain ⟨p, X, J, he⟩ := hg d hd
    exact ⟨p, X, J.inputs, (X.endoscopicValue_eq J.mem hdim hn ih).symm.trans he⟩
  · intro hg d hd
    obtain ⟨p, X, J⟩ := O.cover d hd
    exact ⟨p, X, J, (X.endoscopicValue_eq J.mem hdim hn ih).trans
      ((O.ambient.eq_value hl hp X J.inputs).symm.trans
        (O.ambient.eq_of_selection hl hp hg d hd))⟩

include O hl hp hdim hn ih in
theorem unique :
    ∃! g, SystemSelection B h a g ∧
      ∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → g d = 0 := by
  simp only [O.selection_iff hl hp hdim hn ih]
  apply O.ambient.unique hl hp
  intro d hd
  obtain ⟨p, X, J⟩ := O.cover d hd
  exact ⟨p, X, J.inputs⟩

theorem eventually_descent (q : GlobalCentralExtension G Q)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved} (B : W.RawFamilies)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
      {C : CoefficientFamilies.{u,v,w,r} A}
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
      (a : χ.OrbitalClass S), SystemData B h a → ¬ CentralΓ q A (A.orbital a) →
      SmallerUnipotentComparison W G → ∀ g, SystemSelection B h a g →
        HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEll (A.orbital a)) ∧
        (HasRationalSum (B.K h) (A.semisimple (A.orbital a)) g (C.aEndEll (A.orbital a)) ↔
          C.aEndEll (A.orbital a) = C.aEll (A.orbital a)) := by
  filter_upwards [ProjectionData.eventually_descent q hl hp] with S hs
  intro P W B χ T A C h a O hn ih g hg
  have ht := hs O.ambient g ((O.selection_iff hl hp hdim hn ih g).mp hg)
  exact ⟨ht, ht.iff_eq⟩

end SystemData
end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
