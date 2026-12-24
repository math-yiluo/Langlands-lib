import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviTorus
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometry

/-! # Diagonals on all standard weight spaces of a unitary Levi -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks
open ClassicalReflection.Tower QuasiSplitUnitary
open SplitBC (Family size Index blockPos middlePos)
open EvenOrthogonal (Cuts)
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure
open ArthurNormalization
open scoped Classical Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

universe u u' uP uA v w i g r o a y z l

namespace UnitaryBlocks

/-- Label each triangular diagonal by all positions of its restricted weight. -/
def StandardDiagonals {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    {r : ℕ} (L : Levi .linear r)
    (X : Weight r → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    (z : weilSubgroup F D) (v : Fin r → ℂ) : Prop :=
  ∀ χ ∈ standardWeights L, IndexedDiagonal ((X χ).2.val (z,1)) (fun i : ↥(fiber L χ) => v i.val)

/-- The two possible coset formulas for a torus on the absolute coordinates. -/
def StandardTorus {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    {r : ℕ} (L : Levi .linear r)
    (X : Weight r → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    (x s : base F) (t : Lattice r →+ Additive ℂˣ) : Prop :=
  (∀ (hx : x ∈ sub F D) (hc : s * x * s⁻¹ ∈ sub F D),
    StandardDiagonals F D L X (inside F D x hx) (fun j => ((t (axis j)).toMul : ℂ)) ∧
    StandardDiagonals F D L X (inside F D (s * x * s⁻¹) hc)
      (fun j => ((t (-axis j.rev)).toMul : ℂ))) ∧
  (x ∉ sub F D → (∀ j, t (axis j.rev) = -t (axis j)) ∧
    ∀ h₂ : x ^ 2 ∈ sub F D, StandardDiagonals F D L X (inside F D (x ^ 2) h₂)
      (fun j => ((t (axis j - axis j.rev)).toMul : ℂ)))

end UnitaryBlocks

/-- One torus realizes both the split central scalar and all the standard diagonals. -/
def UnitaryStandardTorusStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{u'} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (D : Extension F) (κ : D.field ≃ₐ[Padic p] E.Carrier) (b : Family) {n : ℕ} (c : Cuts n)
    (cGL : FullMap.{u',uP,uA} E), IsFullCorrespondence E cGL →
  ∀ (q : Quadratic (localWeilGroup F)) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (unitaryIndex q (size b (n - c.last))).Param)
    (e : ((L.table (unitaryIndex q (size b (n - c.last))).extension).group
      ((unitaryIndex q (size b (n - c.last))).key ψ)).X ≃ₜ* points F E b (n - c.last))
    (X : Weight (size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F E b c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) E.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points F E b (n - c.last)) U),
    IsTemperedLeviParameter F E D κ b c (GLNormalization.artinMap E cGL) q L ψ e X π τ σ →
  ∀ {B : Type l} [Field B] [Algebra B E.Carrier]
    (h : (Unitary.frame F E b n).Realizes (Unitary.level b c) (standardParabolic F E b c) B),
    Module.finrank F.Carrier D.field = 2 →
  ∀ e₀ : ReciprocityFamily F, NormalizedReciprocity F e₀ →
  ∀ x : base F, reciprocityUnits F e₀ (baseExtension F) x = -1 →
  ∀ s : base F, s ∉ sub F D →
    ∃ t : Lattice (size b n) →+ Additive ℂˣ,
      (∀ (y : (Unitary.level b c).splitCenter) v,
        π (Frame.eval h y (-1)) v = ((t y.val).toMul : ℂ) • v) ∧
      UnitaryBlocks.StandardTorus F D (Unitary.level b c) X x s t

end Langlands.Endoscopy.GenericIntertwining
