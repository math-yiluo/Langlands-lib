import Langlands.Endoscopy.CoTempered.StarPacketFamily

/-! # Selecting the occurrence for the scalar calculation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil StandardParameter
open scoped Classical

universe u g r i o t v k a l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}

/-- The local parameters of the inducing occurrence and the irreducible GL
factor, in the common field coordinates used by the Artin factors. -/
structure StarInducing (p : B.Presentation x) where
  F : StarFactors.{u}
  one : p.t = 1
  j : Fin p.t
  base : V ≃ₜ* localWeilGroup F.F
  extension : K = none ↔ F.lift = none
  field : StarCoordinates F x.G base
  field₀ : StarCoordinates F p.residual.G base
  degree₀ : p.residual.G.degree = F.n
  ldim : B.C.lDim (p.gl j) = F.h.val * F.a.val
  adim : B.C.arthurDim (p.gl j) = F.b.val
  gl : ∀ w d a, Matrix.trace ((B.block x.G x.field_eq (p.gl j)).val ((w,d),a)).val =
    Matrix.trace (F.gl.val ((field.move w,d),a)).val
  inducingParam : ∃ ψ, aClassOf ψ = p.residual.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (F.ψ₀.val ((field₀.move w,d),a)).val

/-- Packet coordinates of the tempered representation left after taking the
positive GL segments out of a highly non-tempered standard module. -/
structure StarTempered (A : StarInducing.{u,g,r,i,o,t,v,k} p) (z : Key K) where
  same : x.G.SameFamily z.G
  temp : z.G.Tempered z.ψ
  field : StarCoordinates A.F z.G A.base
  φ : LRep nonarchimedean (weilSubgroup A.F.F A.F.E) z.G.degree
  parameter : ∃ ψ, aClassOf ψ = z.ψ.val ∧ ∀ w d a,
    Matrix.trace (ψ.val ((w,d),a)).val = Matrix.trace (φ.val (field.move w,d)).val
  gen : Option (B.P z).I
  dim : ∀ j, gen = some j → (B.P z).family.dim j = A.F.h.val * A.F.a.val
  oddGood : Odd A.F.b.val → B.C.goodType (B.P x).group (p.gl A.j) →
    ∃ j, gen = some j ∧ ∀ w d a,
      Matrix.trace ((B.block z.G z.field_eq ((B.P z).block j)).val ((w,d),a)).val =
        Matrix.trace (A.F.δ.val (field.move w,d)).val
  oddOther : Odd A.F.b.val → ¬ B.C.goodType (B.P x).group (p.gl A.j) → gen = none

/-- Standard module of the inducing occurrence and its ordinary L-parameter.
The tempered packet assertion applies to the possible central inductions,
independently of which summand of the ambient induction is selected. -/
structure StarSource (A : StarInducing.{u,g,r,i,o,t,v,k} p) (S : StandardModules.{g,r,l} Λ)
    (d : (B.packet p.residual).Occ) where
  ρ : Λ
  m₀ : HalfMultisegment Λ
  key : Key K
  same : p.residual.G.SameFamily key.G
  temp : key.G.Tempered key.ψ
  occ : (B.packet key).Occ
  standard : S.IsStandardModule ((B.packet p.residual).label d) m₀ ((B.packet key).label occ)
  coord : StarCoordinates A.F key.G A.base
  φ : LRep nonarchimedean (weilSubgroup A.F.F A.F.E) key.G.degree
  parameter : ∃ ψ, aClassOf ψ = key.ψ.val ∧ ∀ w d z,
    Matrix.trace (ψ.val ((w,d),z)).val = Matrix.trace (φ.val (coord.move w,d)).val
  weil : ∀ b : Λ, weilSubgroup A.F.F A.F.E →* ComplexGL (S.deg b)
  simple : ∀ b, (matrixObject (weil b)).IsIrreducible
  continuous : ∀ b, (matrixObject (weil b)).IsContinuous
  marked : matrixConstituents (weil ρ) = matrixConstituents A.F.ρ
  segment : ∀ s : HalfSegment Λ,
    LRep nonarchimedean (weilSubgroup A.F.F A.F.E) ((S.deg s.ρ).val * s.len.val)
  formula : ∀ s ∈ m₀, ∀ w z j k r t,
    ((segment s).val (w,z)).val (finProdFinEquiv (j,r)) (finProdFinEquiv (k,t)) =
      ((artinNorm A.F.F A.F.E).half w : ℂ) ^ s.mid *
        (weil s.ρ w).val j k * GlobalGL.arthurEntry s.len z r t
  decomposes : Realizes A.F.φπ₀ (⟨_, φ⟩ ::ₘ paired A.F.lift (m₀.map fun s => ⟨_, segment s⟩))
  tempered : ∀ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}),
    S.HNTTempered ρ A.F.a A.F.b ((B.packet key).label occ) τ →
    ∃ (z : Key K) (c : (B.packet z).Occ),
      (⟨H,τ⟩ : Σ L : LocalGroup.{g}, L.Irr.{g,r}) = ⟨B.group z,(B.packet z).label c⟩ ∧
      Nonempty (StarTempered A z)

/-- Choose a highly non-tempered occurrence, realize the two induced models
and identify the paired endomorphism for the diagram. -/
def StarSelectStatement : Prop :=
  HighlyNonTemperedExistenceStatement.{t,v,k,i,g,r,o,a,l} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {x : Key K} {p : B.Presentation x} (N : p.Counts), R.Realizes p N →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (d : (B.packet p.residual).Occ)
      (A : StarInducing.{u,g,r,i,o,t,v,k} p) (Q : StarSource A S d),
      ExistenceInputs N S Q.ρ A.F.a A.F.b →
      ∃ (s : N.Summand ((B.packet p.residual).label d)) (D : StarData.{u,g,r,i,o})
        (T : StarKeyData D B p) (H : StarMarked R S T N ⟨d,s⟩)
        (P : D.I.act.IntertwiningMap D.I.act),
        D.factors = A.F ∧ T.j = A.j ∧ HEq T.base A.base ∧ H.ρ = Q.ρ ∧
        H.hnt.m₀ = Q.m₀ ∧ H.ordinary.key = Q.key ∧ HEq H.ordinary.occ Q.occ ∧
        HEq H.ordinary.weil Q.weil ∧ HEq H.ordinary.segment Q.segment ∧
        HEq P (R.blockOp p A.one A.j p.flipAll ((B.packet p.residual).toSupport d)).selfMap ∧
        (∀ M : StarMaps D, M.paired = P → StarAt R p N ⟨d,s⟩ T M)

end Langlands.Endoscopy.CoTempered
