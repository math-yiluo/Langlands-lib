import Langlands.Endoscopy.GenericIntertwining.SplitBCTorus
import Langlands.Endoscopy.GenericIntertwining.PadicSplitBlocks
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # The split classical parameter and its central character -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter
open _root_.Langlands.Endoscopy.Classification
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints
open ArthurNormalization LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open scoped Classical

universe u uP uA v w i g r o a y z t

/-- Realize the prescribed Weil–Deligne pairs of a split tempered Levi parameter
with a torus that gives the actual central action at minus one. -/
def SplitBCBlockParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family)
    {n : ℕ} (c : Cuts n) (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (b.index (n - c.last)).extension).group
      ((b.index (n - c.last)).key ψ)).X ≃ₜ* SplitBC.points b (n - c.last) F.Carrier)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (π : Representation ℂ (SplitBC.standardParabolic (b := b) F c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (SplitBC.points b (n - c.last) F.Carrier) U),
    SplitBC.IsTemperedLeviParameter F b c (GLNormalization.artinMap F cGL) L ψ e X π τ σ →
  π.IsIrreducible → ∀ (P : Path (Weight n)), P.P₁ = positiveWeights (BC.level b c) →
  ∀ (pair : Weight n → Pair.{u,t} F (baseExtension F)),
    BlockPairs (BC.level b c) X pair → (∀ β, (pair β).toFiniteRepresentation.IsContinuous) →
  ∀ (χ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,t} F (baseExtension F) χ),
    ∃ J : PadicClassical.Parameter.{u,t} χ C.w (BC.level b c) P,
      J.splitting = .split ∧ J.pair = pair ∧
      GLBlocks.Occurs.{u,uP,uA,u,u,u,y} p (BC.level b c) F.Carrier (BC.frame F b n)
        (SplitBC.standardParabolic (b := b) F c) J.torus π ∧
      letI := PadicClassical.baseAlgebra F F.Carrier
      ∀ (h : (BC.frame F b n).Realizes (BC.level b c)
          (SplitBC.standardParabolic (b := b) F c) (baseExtension F).field)
        (y : (BC.level b c).splitCenter) (v : V),
        π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
