import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Rational.SteinbergRootRepresentatives

/-! # Chevalley systems and Chevalley–Steinberg systems of root parametrizations -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

namespace Langlands.GroupScheme

namespace SplitPinning

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- KP Definition 2.9.8, in terms of root parametrizations. A family `x` of root
parametrizations, one for every root of the split pinning `p`, is a Chevalley system when
for every root `α` the parametrization of `-α` at `-1` gives both factors of the normalizing
opposite pair around `x_α(1)` (so `x_α(1) x_{-α}(-1) x_α(1)` is the element `w(X_α)`), and
conjugation by `w(X_α)` carries `x_β(1)` to `x_{s_α β}(±1)` for all roots `α` and `β` (the set
`{±X_β}` is preserved by `w(X_α)`). The first condition is a condition on the group and applies
to every split pinning. The root subgroups and the points `w(X_α)` come from the simply
connected cover of the derived group, and in the Lie algebra of that cover the first condition
is KP's condition `[X_α, X_{-α}] = H_α`; in the Lie algebra of the group itself `H_α` can vanish
(`PGL₂` in characteristic two). -/
def IsChevalleySystem (p : SplitPinning G) (x : ∀ α : p.rootIndex, p.RootParametrization α) :
    Prop :=
  (∀ α α' : p.rootIndex, p.rootDatum.root α' = -p.rootDatum.root α →
    RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root α) (x α).unitPoint
      ((x α').unitPoint⁻¹, (x α').unitPoint⁻¹)) ∧
  ∀ α β β' : p.rootIndex, p.rootDatum.root β' = p.rootDatum.reflection α (p.rootDatum.root β) →
    (x α).reflectionRepresentative.point * (x β).unitPoint *
          ((x α).reflectionRepresentative.point)⁻¹ = (x β').unitPoint ∨
      (x α).reflectionRepresentative.point * (x β).unitPoint *
          ((x α).reflectionRepresentative.point)⁻¹ = ((x β').unitPoint)⁻¹

end SplitPinning

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance instIsAffineHomBaseChange_chevalleySteinbergSystem :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

namespace GaloisCompatiblePinningData

variable (P : GaloisCompatiblePinningData k K G)

/-- The `k`-automorphism `σ` of `K` carries the root `α` of the pinning to the root `β`: the
ordinary Galois transform of the character `α` of the base-changed descended torus is `β`. -/
def IsGaloisImage (σ : K ≃ₐ[k] K) (α β : P.pinning.rootIndex) : Prop :=
  characterLattice.congr P.torusIso (P.pinning.rootDatum.root β) =
    characterLattice.galoisRepresentation k K P.torus σ
      (characterLattice.congr P.torusIso (P.pinning.rootDatum.root α))

/-- The root `β` is the sum of two distinct roots `δ` and `δ'` conjugate under a
`k`-automorphism of `K`. When `K/k` is Galois and the torus of the pinning is the centralizer of
a maximal split torus, these are the absolute roots whose restriction to the maximal split torus
is divisible (type R3 in KP §2.6(c)). For a non-normal `K` the group `Aut_k(K)` can be too small
to see this conjugacy. -/
def IsConjugateSum (β δ δ' : P.pinning.rootIndex) : Prop :=
  δ ≠ δ' ∧ (∃ τ : K ≃ₐ[k] K, P.IsGaloisImage τ δ δ') ∧
    P.pinning.rootDatum.root β = P.pinning.rootDatum.root δ + P.pinning.rootDatum.root δ'

/-- A family of root parametrizations refines the weak Chevalley system of the pinning: at each
simple root it is the normalized root map of the pinning, up to the sign of the coordinate
(KP Proposition 2.9.11(1)). -/
def RefinesPinning (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α) : Prop :=
  ∀ a : P.pinning.base.support,
    (x a).unitPoint = (P.rootMaps a).unitPoint ∨ (x a).unitPoint = ((P.rootMaps a).unitPoint)⁻¹

/-- The weak Chevalley system `{±x_α}` is stable under `Aut_k(K)`: every `k`-automorphism `σ`
of `K` carries `x_α(1)` to `x_β(±1)` when it carries `α` to `β`. When `K/k` is Galois this is
KP Definition 2.9.12, since `Θ = Gal(k_s/k)` then acts through its surjection onto
`Gal(K/k)`. -/
def IsGaloisStableUpToSign (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α) :
    Prop :=
  ∀ (σ : K ≃ₐ[k] K) (α β : P.pinning.rootIndex), P.IsGaloisImage σ α β →
    rationalConjugate k K G σ (x α).unitPoint = (x β).unitPoint ∨
      rationalConjugate k K G σ (x α).unitPoint = ((x β).unitPoint)⁻¹

open Classical in
/-- The invariance properties of a Chevalley–Steinberg system under `Aut_k(K)`, for the
coordinate-one points of a family of root parametrizations. When `K/k` is Galois these are the
properties of KP Lemma 2.9.14 used in KP Definition 2.9.15.
1. If `α` is not a sum `δ + δ'` as in `IsConjugateSum` (for `K/k` Galois and a maximally split
   torus: its restriction is of type R1 or R2) and `σ ∈ Aut_k(K)` carries `α` to `β`, then
   `σ(x_α(1)) = x_β(1)`.
2. If `β = δ + δ'` as in `IsConjugateSum` (type R3) and `σ` fixes `β`, then
   `σ(x_β(1)) = x_β(ε(σ))`, where `ε(σ) = 1` if `σ` fixes `δ` and `ε(σ) = -1` otherwise: the
   nontrivial character of the stabilizer of `β` trivial on the stabilizer of `δ`. -/
def IsSteinbergInvariant (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α) :
    Prop :=
  (∀ (σ : K ≃ₐ[k] K) (α β : P.pinning.rootIndex), P.IsGaloisImage σ α β →
    (∀ δ δ' : P.pinning.rootIndex, ¬ P.IsConjugateSum α δ δ') →
    rationalConjugate k K G σ (x α).unitPoint = (x β).unitPoint) ∧
  ∀ (σ : K ≃ₐ[k] K) (β δ δ' : P.pinning.rootIndex), P.IsConjugateSum β δ δ' →
    P.IsGaloisImage σ β β →
    rationalConjugate k K G σ (x β).unitPoint =
      if P.IsGaloisImage σ δ δ then (x β).unitPoint else ((x β).unitPoint)⁻¹

/-- A Chevalley–Steinberg system for the Galois-compatible pinning `P`: a Chevalley system of
root parametrizations of the split pinning over `K` with the invariance properties
`IsSteinbergInvariant` under `Aut_k(K)`. When `K/k` is Galois this is KP Definition 2.9.15.
Whether it refines the weak Chevalley system of the pinning is the separate condition
`RefinesPinning`. -/
def IsChevalleySteinbergSystem
    (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α) : Prop :=
  P.pinning.IsChevalleySystem x ∧ P.IsSteinbergInvariant x

end GaloisCompatiblePinningData

end Langlands.GroupScheme
