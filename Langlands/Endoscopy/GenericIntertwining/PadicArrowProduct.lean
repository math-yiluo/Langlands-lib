import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement
import Langlands.Endoscopy.GenericIntertwining.RelativeInversions

/-! # P-adic product with a single multiplier on each Weyl arrow -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix MatrixWeight OppositeRoot Aubert.General WeilDeligneRepresentation.LinearAlgebra
open CoTempered.WeylInversions (move)
open scoped Classical

universe u v a l g d

/-- The factor λ⁻¹ε of a single arrow. Both inversion sets use the target
positive system in the negativity test. -/
def PadicClassical.arrow {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ) {k : Kind} {n : ℕ}
    (L M : Levi k n) (S : PadicClassical.Splitting F E ψ) (pair : Weight n → Pair.{u,v} F E)
    (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) (a : Signed n) : ℂˣ :=
  RelativeInversions.multiplier L M
    (fun β => conditionalEpsilonValue F C.e C.ε C.system E ψ C.μ.val (pair β) (hc β) C.Φ (1/2))
    (fun z => ((S.root C.μ (shape L z)).toRank C.e C.ε C.system C.μ).factor) a

open PadicClassical (arrow)

/-- Specialize the model product using one matrix realization on all positive
weights. The operator of the second arrow uses the transported pair. -/
def PadicArrowProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ψ : AdditiveCharacter F E} (C : PadicClassical.Constants.{u,v} F E ψ) {k : Kind} {n : ℕ}
    {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (U : Frame k n K G) (L M N : Levi k n) (D D' D'' : Parabolic G),
    ModelProduct.{u,v,a,l,g,d} C U L M N D D' D'' →
    L.Standard → M.Standard → N.Standard → Form L → Form M →
  ∀ (a b : Signed n), U.Allows a → U.Allows b → L.Relative M a → M.Relative N b →
  ∀ (S : PadicClassical.Splitting F E ψ), (S = .split → ∀ α, L.galois.act α = α) →
  ∀ {m : ℕ} (φ : Pair.{u,v} F E), φ.toFiniteRepresentation.IsContinuous →
  ∀ (ρ : φ →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ),
    (∃ Q : Path (Weight n), Q.returning = positiveWeights L ∧ Nonempty (Model L Q C.w S.sign ρ ξ τ)) →
  ∀ (hs : ∀ β, IsStable φ (fibre L ρ ξ β)),
    let pair := fun β => subpair (fibre L ρ ξ β) (hs β)
    ∀ (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
      (r : Lift D D') (s : Lift D' D'') (t : Lift D D''),
      U.Pinned L M D D' a r.rep → U.Pinned M N D' D'' b s.rep →
      U.Pinned L N D D'' (b.comp a) t.rep →
    ∀ (pr : LiftProduct r s t) {V : Type d} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ D.M V), π.IsIrreducible →
      GLBlocks.Occurs.{u,v,a,u,l,g,d} p L E.field U D τ π →
    ∀ (Rπ : SameLeviFamily D.M π) (Rπ' : SameLeviFamily D'.M (r.act π)),
      (Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback →
      (pr.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
        (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1) →
      t.normalizedOperator π Rπ (arrow C L N S pair hc (b.comp a)) =
        (D''.map (pr.cast π)).comp
          ((s.normalizedOperator (r.act π) Rπ'
            (arrow C M N S (pair ∘ move a.inverse) (fun β => hc (move a.inverse β)) b)).comp
            (r.normalizedOperator π Rπ (arrow C L M S pair hc a)))

end Langlands.Endoscopy.GenericIntertwining
