import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.PadicParameterRealization
import Langlands.Endoscopy.Classical.TitsEvenApplication
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # Products of normalized Weyl operators on the p-adic matrix models

Proposition 1.7.2 of AGIKMS v3 on the matrix models of `Sp_{2n}`, `SO_{2n+1}`, the
quasi-split unitary groups, the quasi-split `SO_{2m+2}` and the full `O_{2m+2}` over a
p-adic field, for Tits representatives of the Weyl elements, with the normalizing scalars
of the Weil–Deligne parameter, for same-Levi families satisfying the two instances of the
Arthur–Mok relations used in the proof.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v a l g d

/-- The product law on one frame `U` with parabolics `D`, `D'`, `D''` of the levels `L`, `M`,
`N`, for the constants `C`: for pinned lifts `r`, `s`, `t` of `a`, `b` and `ba`, an
irreducible `π` with the split central data `τ`, and the parameter `J` of a Weil–Deligne
pair with matrix model, the normalized operator of `t` is the composite of those of `r`
and `s`, for same-Levi families satisfying the two instances of the Arthur relations. -/
def ModelProduct {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ) {k : Kind} {n : ℕ}
    {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (U : Frame k n K G) (L M N : Levi k n) (D D' D'' : Parabolic G) : Prop :=
  Form L →
  ∀ (a b : Signed n), U.Allows a → U.Allows b → L.Relative M a → M.Relative N b →
  ∀ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ∀ (S : PadicClassical.Splitting F E ψ), (S = .split → ∀ α, L.galois.act α = α) →
  ∀ {m : ℕ} (φ : Pair.{u,v} F E), φ.toFiniteRepresentation.IsContinuous →
  ∀ (ρ : φ →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
    (Mo : Model L P C.w S.sign ρ ξ τ) (hs : ∀ β, IsStable φ (fibre L ρ ξ β))
    (J : PadicClassical.Parameter.{u,v} ψ C.w L P),
    J.pair = (fun β => subpair (fibre L ρ ξ β) (hs β)) → J.pinned = Mo.diagram.pin →
    J.splitting = S → J.torus = τ →
  ∀ (r : Lift D D') (s : Lift D' D'') (t : Lift D D''),
    U.Pinned L M D D' a r.rep → U.Pinned M N D' D'' b s.rep →
    U.Pinned L N D D'' (b.comp a) t.rep →
  ∀ (pr : LiftProduct r s t) {V : Type d} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V), π.IsIrreducible →
    GLBlocks.Occurs.{u,v,a,u,l,g,d} p L E.field U D τ π →
  ∀ (Rπ : SameLeviFamily D.M π) (Rπ' : SameLeviFamily D'.M (r.act π)),
    (Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback →
    (pr.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
      (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1) →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    t.normalizedOperator π Rπ B.direct =
      (D''.map (pr.cast π)).comp
        ((s.normalizedOperator (r.act π) Rπ' B.second).comp
          (r.normalizedOperator π Rπ B.first))

/-- Proposition 1.7.2 of AGIKMS v3 on the four families of p-adic matrix models, for
same-Levi families satisfying the two instances of the Arthur relations. -/
def ClassicalModelProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) (ψ : AdditiveCharacter F E)
    (C : PadicClassical.Constants.{u,v} F E ψ),
    (∀ (F₀ : PadicField.{l} p) [Algebra E.field F₀.Carrier]
      (b : SplitBC.Family) (n : ℕ) (c c' c'' : Cuts n),
      ModelProduct.{u,v,a,l,l,d} C (BC.frame F₀ b n)
        (BC.level b c) (BC.level b c') (BC.level b c'')
        (SplitBC.standardParabolic (b := b) F₀ c)
        (SplitBC.standardParabolic (b := b) F₀ c')
        (SplitBC.standardParabolic (b := b) F₀ c'')) ∧
    (∀ (F₀ : PadicField.{l} p) (E₀ : PadicField.{g} p) [Algebra F₀.Carrier E₀.Carrier]
      [Algebra.IsQuadraticExtension F₀.Carrier E₀.Carrier]
      [IsScalarTower (Padic p) F₀.Carrier E₀.Carrier] [Algebra E.field F₀.Carrier]
      (b : SplitBC.Family) (n : ℕ) (c c' c'' : Cuts n),
      letI : Algebra E.field E₀.Carrier :=
        ((algebraMap F₀.Carrier E₀.Carrier).comp (algebraMap E.field F₀.Carrier)).toAlgebra
      ModelProduct.{u,v,a,g,g,d} C (Unitary.frame F₀ E₀ b n)
        (Unitary.level b c) (Unitary.level b c') (Unitary.level b c'')
        (QuasiSplitUnitary.standardParabolic F₀ E₀ b c)
        (QuasiSplitUnitary.standardParabolic F₀ E₀ b c')
        (QuasiSplitUnitary.standardParabolic F₀ E₀ b c'')) ∧
    (∀ (F₀ : PadicField.{l} p) [Algebra E.field F₀.Carrier] (m : ℕ) (δ : F₀.Carrierˣ)
      (K : Type g) [Field K] [CharZero K] [Algebra F₀.Carrier K] (ϖ : K)
      (hϖ : ϖ ^ 2 = algebraMap F₀.Carrier K δ) (f f' f'' : StandardFlag m δ),
      letI : Algebra E.field K :=
        ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
      ModelProduct.{u,v,a,g,l,d} C (Even.frame m δ ϖ hϖ)
        (Even.level f ϖ) (Even.level f' ϖ) (Even.level f'' ϖ)
        (EvenOrthogonal.MatrixModel.standardParabolic F₀ f)
        (EvenOrthogonal.MatrixModel.standardParabolic F₀ f')
        (EvenOrthogonal.MatrixModel.standardParabolic F₀ f'')) ∧
    ∀ (F₀ : PadicField.{l} p) [Algebra E.field F₀.Carrier] (m : ℕ) (δ : F₀.Carrierˣ)
      (K : Type g) [Field K] [CharZero K] [Algebra F₀.Carrier K] (ϖ : K)
      (hϖ : ϖ ^ 2 = algebraMap F₀.Carrier K δ) (f f' f'' : StandardFlag m δ)
      (D D' D'' : Parabolic (Even.fullPoints m δ)),
      D.P = Even.fullP f → D.M = Even.fullM f → D.N = Even.fullN f →
      D'.P = Even.fullP f' → D'.M = Even.fullM f' → D'.N = Even.fullN f' →
      D''.P = Even.fullP f'' → D''.M = Even.fullM f'' → D''.N = Even.fullN f'' →
      letI : Algebra E.field K :=
        ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
      ModelProduct.{u,v,a,g,l,d} C (Even.fullFrame m δ ϖ hϖ)
        (Even.fullLevel f ϖ) (Even.fullLevel f' ϖ) (Even.fullLevel f'' ϖ) D D' D''

end Langlands.Endoscopy.GenericIntertwining
