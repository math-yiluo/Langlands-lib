import Langlands.Endoscopy.Generic.TensorComparison

/-! # Connected comparison on the original matching tests -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR ClassicalPacket Filter

universe u v w i g r o j b h z e a m p q k l d n s t

/-- The matching relation uses unaveraged tests. In each group the
normalized full trace on a lifted test reads the corresponding connected
trace on its outer average. -/
def LiftedComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P) (w' : WhittakerDatum F X.G) {s₀ : A P.I}
    (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s₀)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀) (N : Coordinates D.neg D.neg.w₀)
    [X.μ.IsMulRightInvariant] [D.pos.μ.IsMulRightInvariant] [D.neg.μ.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F)
    {O : Type m} {R : Type p} {R' : Type q} [Fintype O] [Fintype R] [Fintype R']
    (plus : R → WhittakerDatum F D.pos.G) (minus : R' → WhittakerDatum F D.neg.G)
    (A : GermModel.{h,j,z,m,k} ψ X.μ X.Q.characters O)
    (B : GermModel.{h,j,z,p,l} ψ D.pos.μ D.pos.Q.characters R)
    (B' : GermModel.{h,j,z,q,d} ψ D.neg.μ D.neg.Q.characters R')
    (T : TensorExpansion D.tensor.adm D.tensor.irr B B')
    [ContinuousSMul D.pos.G B.Y] [ContinuousSMul D.neg.G B'.Y]
    [SMulCommClass D.pos.G F B.Y] [SMulCommClass D.neg.G F B'.Y]
    {b₁ b₂ : ℕ} (f : B.Y → Fin b₁ → F) (f' : B'.Y → Fin b₂ → F)
    (r₀ : O) (forms : WeilData ψ A.β T.model.β) (Δ : O → ℂ) (c : ℕ → Fˣ)
    (L : SchwartzBruhat A.Y → SchwartzBruhat T.model.Y → Prop),
    (∀ x, (X.labels w').Reads (U.lift x) (X.θ (outerAverage U.c x))) →
    (∀ x, (D.pos.labels D.pos.w₀).Reads (V.lift x) (D.pos.θ (outerAverage V.c x))) →
    (∀ x, (D.neg.labels D.neg.w₀).Reads (N.lift x) (D.neg.θ (outerAverage N.c x))) →
    A.Orbital → GermModel.AtOrbit.{h,j,z,m,k,n} A r₀ w'.U w'.χ →
    (∀ x, GermModel.AtOrbit.{h,j,z,p,l,s} B x (plus x).U (plus x).χ) →
    (∀ y, GermModel.AtOrbit.{h,j,z,q,d,t} B' y (minus y).U (minus y).χ) →
    B.D.InvariantFiber (G := D.pos.G) f → B'.D.InvariantFiber (G := D.neg.G) f' →
    A.Symmetry U.c → B.Symmetry V.c → B'.Symmetry N.c →
    forms.Kottwitz → Δ r₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    Tendsto (fun i => (c i : F)) atTop (𝓝 0) →
    A.TransfersTo T.model c
      (fun x y => D.transfer.matching _ _ _ D.xi (U.lift x).val (productTest D V N y)) L Δ →
    Nonempty (Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,max p q,k,max l d p q} X w' D)

end Langlands.Endoscopy.Generic
