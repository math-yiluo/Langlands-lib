import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement

/-! # The inverse law for normalized Weyl operators on the p-adic matrix models

The inverse specialization of Proposition 1.7.2 of AGIKMS v3 on the matrix models of
`Sp_{2n}`, `SO_{2n+1}`, the quasi-split unitary groups, the quasi-split `SO_{2m+2}` and
the full `O_{2m+2}` over a p-adic field: for Tits representatives of Weyl elements `w`
and `w⁻¹`, with the normalizing scalars of the Weil–Deligne parameter,
`R(w⁻¹, wπ) ∘ R(w, π) = 1`, for same-Levi families satisfying the two instances of the
Arthur–Mok relations used in the proof and `R_{P|P} = 1`.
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

/-- The inverse law on one frame `U` with parabolics `D`, `D'` of the levels `L`, `M`, for
the constants `C`: for signed permutations `a` from `L` to `M` and `b` from `M` back to
`L` with `b ∘ a = 1`, pinned lifts `r` of `a` and `s` of `b`, a lift `t` of the identity
with representative `1` and `t̃ = s̃ r̃ z` (`pr : LiftProduct r s t`), an irreducible `π`
with the split central data `τ` and the parameter `J` of a Weil–Deligne pair with matrix
model, and same-Levi families satisfying the two instances of the Arthur relations and
`R_{D|D} = 1`, the normalized operator of `s` with scalar `B.second` after that of `r`
with scalar `B.first` is the identity on sections. -/
def ModelInverse {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ) {k : Kind} {n : ℕ}
    {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (U : Frame k n K G) (L M : Levi k n) (D D' : Parabolic G) : Prop :=
  Form L →
  ∀ (a b : Signed n), U.Allows a → U.Allows b → L.Relative M a → M.Relative L b →
    b.comp a = ⟨Equiv.refl (Fin n), fun _ => false⟩ →
  ∀ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M L a b P x c → ClassicalFold.Realizes L M L a b A R →
  ∀ (S : PadicClassical.Splitting F E ψ), (S = .split → ∀ α, L.galois.act α = α) →
  ∀ {m : ℕ} (φ : Pair.{u,v} F E), φ.toFiniteRepresentation.IsContinuous →
  ∀ (ρ : φ →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
    (Mo : Model L P C.w S.sign ρ ξ τ) (hs : ∀ β, IsStable φ (fibre L ρ ξ β))
    (J : PadicClassical.Parameter.{u,v} ψ C.w L P),
    J.pair = (fun β => subpair (fibre L ρ ξ β) (hs β)) → J.pinned = Mo.diagram.pin →
    J.splitting = S → J.torus = τ →
  ∀ (r : Lift D D') (s : Lift D' D) (t : Lift D D),
    U.Pinned L M D D' a r.rep → U.Pinned M L D' D b s.rep → t.rep = 1 →
  ∀ (pr : LiftProduct r s t) {V : Type d} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ D.M V), π.IsIrreducible →
    GLBlocks.Occurs.{u,v,a,u,l,g,d} p L E.field U D τ π →
  ∀ (Rπ : SameLeviFamily D.M π) (Rπ' : SameLeviFamily D'.M (r.act π)),
    (Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback →
    (∀ f : D.sections π, Rπ D.toLevi D.toLevi f = f) →
    (pr.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
      (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1) →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    ∀ (f : D.sections π) (y : G),
      D.eval (s.act (r.act π))
          (s.normalizedOperator (r.act π) Rπ' B.second
            (r.normalizedOperator π Rπ B.first f)) y =
        D.eval π f y

/-- The inverse specialization of Proposition 1.7.2 of AGIKMS v3 on the four families of
p-adic matrix models, for same-Levi families satisfying the two instances of the Arthur
relations and `R_{D|D} = 1`. -/
def ClassicalModelInverseStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) (ψ : AdditiveCharacter F E)
    (C : PadicClassical.Constants.{u,v} F E ψ),
    (∀ (F₀ : PadicField.{l} p) [Algebra E.field F₀.Carrier]
      (b : SplitBC.Family) (n : ℕ) (c c' : Cuts n),
      ModelInverse.{u,v,a,l,l,d} C (BC.frame F₀ b n)
        (BC.level b c) (BC.level b c')
        (SplitBC.standardParabolic (b := b) F₀ c)
        (SplitBC.standardParabolic (b := b) F₀ c')) ∧
    (∀ (F₀ : PadicField.{l} p) (E₀ : PadicField.{g} p) [Algebra F₀.Carrier E₀.Carrier]
      [Algebra.IsQuadraticExtension F₀.Carrier E₀.Carrier]
      [IsScalarTower (Padic p) F₀.Carrier E₀.Carrier] [Algebra E.field F₀.Carrier]
      (b : SplitBC.Family) (n : ℕ) (c c' : Cuts n),
      letI : Algebra E.field E₀.Carrier :=
        ((algebraMap F₀.Carrier E₀.Carrier).comp (algebraMap E.field F₀.Carrier)).toAlgebra
      ModelInverse.{u,v,a,g,g,d} C (Unitary.frame F₀ E₀ b n)
        (Unitary.level b c) (Unitary.level b c')
        (QuasiSplitUnitary.standardParabolic F₀ E₀ b c)
        (QuasiSplitUnitary.standardParabolic F₀ E₀ b c')) ∧
    (∀ (F₀ : PadicField.{l} p) [Algebra E.field F₀.Carrier] (m : ℕ) (δ : F₀.Carrierˣ)
      (K : Type g) [Field K] [CharZero K] [Algebra F₀.Carrier K] (ϖ : K)
      (hϖ : ϖ ^ 2 = algebraMap F₀.Carrier K δ) (f f' : StandardFlag m δ),
      letI : Algebra E.field K :=
        ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
      ModelInverse.{u,v,a,g,l,d} C (Even.frame m δ ϖ hϖ)
        (Even.level f ϖ) (Even.level f' ϖ)
        (EvenOrthogonal.MatrixModel.standardParabolic F₀ f)
        (EvenOrthogonal.MatrixModel.standardParabolic F₀ f')) ∧
    ∀ (F₀ : PadicField.{l} p) [Algebra E.field F₀.Carrier] (m : ℕ) (δ : F₀.Carrierˣ)
      (K : Type g) [Field K] [CharZero K] [Algebra F₀.Carrier K] (ϖ : K)
      (hϖ : ϖ ^ 2 = algebraMap F₀.Carrier K δ) (f f' : StandardFlag m δ)
      (D D' : Parabolic (Even.fullPoints m δ)),
      D.P = Even.fullP f → D.M = Even.fullM f → D.N = Even.fullN f →
      D'.P = Even.fullP f' → D'.M = Even.fullM f' → D'.N = Even.fullN f' →
      letI : Algebra E.field K :=
        ((algebraMap F₀.Carrier K).comp (algebraMap E.field F₀.Carrier)).toAlgebra
      ModelInverse.{u,v,a,g,l,d} C (Even.fullFrame m δ ϖ hϖ)
        (Even.fullLevel f ϖ) (Even.fullLevel f' ϖ) D D'

end Langlands.Endoscopy.GenericIntertwining
