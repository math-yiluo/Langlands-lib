import Langlands.Endoscopy.CoTempered.MixedStandard
import Langlands.Endoscopy.CoTempered.MixedShift

/-! # A smaller marked summand with the prescribed tempered member -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u g r i o w t v k a l s y z
namespace MixedMember

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀)
    {x : Key K} (p : B.Presentation x) (N : p.Counts) (d : (B.packet p.residual).Occ)

/-- A one-block induction with a specified inducing occurrence. The data
identify the field, GL factor and smaller parameter. No ambient summand or
choice of tempered member for its standard module is specified. -/
structure Input where
  one : p.t = 1
  j : Fin p.t
  gl : p.gl j = c.pres.gl c.T.j
  types : ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P c.key).group b
  same : x.G.SameFamily c.T.τ.G
  same₀ : p.residual.G.SameFamily c.mark.ordinary.key.G
  field : StarCoordinates c.X.D.factors x.G c.T.base
  field₀ : StarCoordinates c.X.D.factors p.residual.G c.T.base
  trace : ∀ w d a, Matrix.trace ((B.block x.G x.field_eq (p.gl j)).val ((w,d),a)).val =
    Matrix.trace (c.X.D.factors.gl.val ((field.move w,d),a)).val
  ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) p.residual.G.degree
  inducingParam : ∃ ψ₀, aClassOf ψ₀ = p.residual.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace (ψ.val ((field₀.move w,d),a)).val
  φ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) p.residual.G.degree
  b : Λ
  size : (S.deg b).val = c.X.dim C.ρ
  m : HalfMultisegment Λ
  τ : c.mark.hnt.K₀.Irr.{g,r}
  pack : MixedStandard.Packing.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C b (B.group p.residual)
    ((B.packet p.residual).label d) m τ
  dim : W → ℕ
  ρ : ∀ j, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (dim j)
  Δ : Multiset (W × ℤ × ℕ)
  coord : MixedStandard.Coordinates c C b m τ φ ρ Δ
  realizes : R.Realizes p N
  existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b

/-- Keep the GL and normalization data while changing the two parameters
of the inducing representation. -/
def Input.factors {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {p : B.Presentation x} {N : p.Counts} {d : (B.packet p.residual).Occ}
    (I : Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C p N d) : StarFactors.{u} :=
  { c.X.D.factors with n := p.residual.G.degree, ψ₀ := I.ψ, φπ₀ := I.φ }

end MixedMember

/-- The smaller standard data determine the degree and permit a summand
with the same tempered residual and the same residual generator, even in
the odd case. The paired operator is on that summand's actual induction. -/
def MixedMemberStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseC → ∀ {x : Key K} (p : B.Presentation x) (N : p.Counts) (d : (B.packet p.residual).Occ)
    (I : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C p N d)
    (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual c.X.block = c.X.block),
    (∀ z ∈ c.X.φ₀, dual z.1 = z.1) →
    p.residual.G.degree = degree c.X.dim (MixedShift.replacement c.X C dual hρ hg).blocks.residual ∧
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E c.X.D.factors.φπ₀ I.ρ (MixedGamma.extendC C I.Δ) ∧
    ∃ (b : N.Summand ((B.packet p.residual).label d)) (D : StarData.{u,g,r,i,o})
      (T : StarKeyData D B p) (H : StarMarked R S T N ⟨d,b⟩) (P : D.I.act.IntertwiningMap D.I.act),
      D.factors = I.factors ∧ T.j = I.j ∧ D.residual = c.X.D.residual ∧ HEq D.eτ c.X.D.eτ ∧
      H.ρ = c.mark.ρ ∧ H.hnt.m₀ = I.m ∧ H.ordinary.key = c.mark.ordinary.key ∧
      HEq H.ordinary.occ c.mark.ordinary.occ ∧ HEq P (R.blockOp p T.one T.j p.flipAll
        ((B.packet p.residual).toSupport d)).selfMap ∧
      ∀ M : StarMaps D, M.paired = P → StarAt R p N ⟨d,b⟩ T M

#check MixedMemberStatement
end Langlands.Endoscopy.CoTempered
