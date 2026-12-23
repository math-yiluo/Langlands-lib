import Langlands.Endoscopy.GenericIntertwining.UnitaryArtinTransfer
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals

/-! # The general linear intervals of a unitary Levi parameter -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks
open ClassicalReflection.Tower QuasiSplitUnitary
open SplitBC (Family size Index blockPos middlePos)
open EvenOrthogonal (Cuts)
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

universe u u' uP uA v w i g r o a y z l

/-- Indexed diagonals of both weights of every general linear block.
The input function specifies the diagonal value at each absolute position. -/
def UnitaryBlocks.IntervalDiagonals {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (b : Family) {n : ℕ} (c : Cuts n)
    (X : Weight (size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F D) d)
    (z : weilSubgroup F D) (v : Index b n → ℂ) : Prop :=
  ∀ (k : c.ends) (i : Fin (c.width k)),
    let χ := restrict (Unitary.level b c) (axis (blockPos b c k i))
    IndexedDiagonal ((X χ).2.val (z,1)) (fun j => v (blockPos b c k j)) ∧
    IndexedDiagonal ((X (-χ)).2.val (z,1)) (fun j => v (blockPos b c k j).rev)

open UnitaryBlocks

/-- Extend any middle values to a torus realizing the split central
character and the two coset formulas on the general linear intervals. -/
def UnitaryLeviTorusStatement : Prop :=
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
  ∀ s : base F, s ∉ sub F D → ∀ t₀ : Index b (n - c.last) → Additive ℂˣ,
    ∃ t : Lattice (size b n) →+ Additive ℂˣ,
      (∀ j, t (axis (middlePos b c j)) = t₀ j) ∧
      (∀ (y : (Unitary.level b c).splitCenter) v,
        π (Frame.eval h y (-1)) v = ((t y.val).toMul : ℂ) • v) ∧
      (∀ (hx : x ∈ sub F D) (hc : s * x * s⁻¹ ∈ sub F D),
        IntervalDiagonals F D b c X (inside F D x hx) (fun j => ((t (axis j)).toMul : ℂ)) ∧
        IntervalDiagonals F D b c X (inside F D (s * x * s⁻¹) hc)
          (fun j => ((t (-axis j.rev)).toMul : ℂ))) ∧
      (x ∉ sub F D →
        (∀ (k : c.ends) (j : Fin (c.width k)),
          t (axis (blockPos b c k j).rev) = -t (axis (blockPos b c k j))) ∧
        ∀ h₂ : x ^ 2 ∈ sub F D, IntervalDiagonals F D b c X (inside F D (x ^ 2) h₂)
          (fun j => ((t (axis j - axis j.rev)).toMul : ℂ)))

end Langlands.Endoscopy.GenericIntertwining
