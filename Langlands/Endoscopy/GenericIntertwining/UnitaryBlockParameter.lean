import Langlands.Endoscopy.GenericIntertwining.UnitaryArtinTransfer
import Langlands.Endoscopy.GenericIntertwining.PadicScalarData

/-! # The unitary parameter and its central character -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter
open ClassicalReflection.Tower QuasiSplitUnitary
open SplitBC (Family size Index blockPos middlePos)
open EvenOrthogonal (Cuts)
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Classical Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra

open ArthurNormalization LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosureWeilDeligne

universe u u' uP uA v w i g r o a y z t

/-- Realize the unitary pairs and the quadratic splitting, with the scalar
on the inducing model given by the same torus on the whole split centre. -/
def UnitaryBlockParameterStatement : Prop :=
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
  ∀ [Algebra (baseExtension F).field E.Carrier]
    (h : (Unitary.frame F E b n).Realizes (Unitary.level b c) (standardParabolic F E b c)
      (baseExtension F).field) (P : Path (Weight (size b n))),
    P.P₁ = positiveWeights (Unitary.level b c) →
  ∀ (hd : Module.finrank F.Carrier D.field = 2) (s : base F) (hs : s ∉ sub F D)
    (pair : Weight (size b n) → Pair.{u,t} F (baseExtension F)),
    UnitaryBlockPairs hd s hs (size b (n - c.last)) (Unitary.level b c) X pair →
    (∀ β, (pair β).toFiniteRepresentation.IsContinuous) →
  ∀ (χ : AdditiveCharacter F (baseExtension F)) (C : PadicClassical.Constants.{u,t} F (baseExtension F) χ)
    (S : PadicClassical.Splitting F (baseExtension F) χ), PadicClassical.Splitting.IsQuadraticOver D S →
    ∃ J : PadicClassical.Parameter.{u,t} χ C.w (Unitary.level b c) P,
      J.splitting = S ∧ J.pair = pair ∧ ∀ (y : (Unitary.level b c).splitCenter) v,
        π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
