import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Group.GL.OneBlockShape
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof

/-! # Associativity of products of genuine representations -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Remark 4.9 for a character equal to the central character, combined
with the triviality of induction along a single block, for the Kazhdan–Patterson covers `G s`
of `GL_s(F)` with parameter `c`. Let `π` be an irreducible genuine representation of `G m` on
whose centre `G m` acts through `ω`, and let `τ` be a metaplectic tensor product of the one-term
family `(π)` on the covered Levi of the one-block shape of `m`, for the character `ω`. Then the
normalized induction of `τ` along the one-block shape is isomorphic to `π`. -/
def KPOneBlockProductStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (m : ℕ) (hm : 0 < m)
      (π : KPGenuineSmoothRep.{u, u} (G m) (D m).topology ε),
      (letI := (D m).topology; π.obj.IsIrreducible) →
      ∀ (ω : Subgroup.center (G m).Extension →* ℂˣ),
      (letI := (D m).topology
        ∀ (z : Subgroup.center (G m).Extension) (v : π.obj),
          π.obj.representation (z : (G m).Extension) v = (ω z : ℂ) • v) →
      ∀ (μ : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (oneBlock m hm) (fun i => K ((oneBlock m hm).size i)) H c)
          (G m) (MonoidHom.id (rootsOfUnity n F)) ((oneBlock m hm).leviEmbedding F))
        (τ : KPGenuineLeviSmoothRep.{u, u} (G m) (D m).topology ε (oneBlock m hm)),
        IsGenuineMetaplecticTensorProduct (oneBlock m hm) n (G m) hn (D m) ε
          (fun i => K ((oneBlock m hm).size i)) H c μ hA
          (fun i => D ((oneBlock m hm).size i)) Nat.one_pos (fun _ => π) ω τ →
        Nonempty ((kpNormalizedInduction (G m) (D m) hn ε (oneBlock m hm)).obj τ ≅ π)

/-- Kaplan, Lapid and Zou, relation (5.3) of Proposition 5.2(4) for irreducible outer factors,
for the Kazhdan–Patterson covers `G s` of `GL_s(F)` with parameter `c`. Let `C` be a nonempty
block shape of `r` and `S` a refinement of each of its blocks into nonempty block shapes. Let
`φ i l` be irreducible genuine representations of the covers of the refined blocks and `X i`
irreducible genuine representations of the covers of the blocks of `C`. For each block `i` of `C`,
let `τS i` be a metaplectic tensor product of `(φ i l)_l` on the covered Levi of `S i`, for any
character of the centre of `G (C.size i)`. Let `τC` be a metaplectic tensor product of `(X i)_i`
on the covered Levi of `C` and `τB` one of the concatenated family `(φ i l)_(i, l)` on the
covered Levi of the flattened shape `C.flatten S`, both for the same character `ω` of the centre
of `G r`. Write `IS i` for the normalized induction of `τS i` in `G (C.size i)`, and `IC`, `IB` for
the normalized inductions of `τC`, `τB` in `G r`.

* If every `X i` is a subrepresentation of `IS i`, then `IC` is a subrepresentation of `IB`.
* If every `X i` is a quotient of `IS i`, then `IC` is a quotient of `IB`.
* If every `X i` is isomorphic to `IS i`, then `IC` is isomorphic to `IB`. -/
def KPProductAssociativityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (C : BlockShape r) (hC : 0 < C.length)
      (S : Geometric.BlockRefinement C) (hS : ∀ i, 0 < (S i).length)
      (φ : ∀ (i : Fin C.length) (l : Fin (S i).length),
        KPGenuineSmoothRep.{u, u} (G ((S i).size l)) (D ((S i).size l)).topology ε),
      (∀ i l, letI := (D ((S i).size l)).topology; (φ i l).obj.IsIrreducible) →
      ∀ (X : ∀ i : Fin C.length,
          KPGenuineSmoothRep.{u, u} (G (C.size i)) (D (C.size i)).topology ε),
      (∀ i, letI := (D (C.size i)).topology; (X i).obj.IsIrreducible) →
      ∀ (mS : ∀ i, NormalizedTwoCocycle.MapData
            (blockLeviCocycle (S i) (fun l => K ((S i).size l)) H c)
            (G (C.size i)) (MonoidHom.id (rootsOfUnity n F)) ((S i).leviEmbedding F))
        (ωS : ∀ i, Subgroup.center (G (C.size i)).Extension →* ℂˣ)
        (τS : ∀ i,
          KPGenuineLeviSmoothRep.{u, u} (G (C.size i)) (D (C.size i)).topology ε (S i)),
      (∀ i, IsGenuineMetaplecticTensorProduct (S i) n (G (C.size i)) hn (D (C.size i)) ε
          (fun l => K ((S i).size l)) H c (mS i) hA (fun l => D ((S i).size l)) (hS i)
          (φ i) (ωS i) (τS i)) →
      ∀ (mC : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F))
        (hB : 0 < (C.flatten S).length)
        (mB : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (C.flatten S) (fun k => K ((C.flatten S).size k)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F)) ((C.flatten S).leviEmbedding F))
        (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (τC : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C)
        (τB : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε (C.flatten S)),
        IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε
          (fun i => K (C.size i)) H c mC hA (fun i => D (C.size i)) hC X ω τC →
        IsGenuineMetaplecticTensorProduct (C.flatten S) n (G r) hn (D r) ε
          (fun k => K ((C.flatten S).size k)) H c mB hA (fun k => D ((C.flatten S).size k)) hB
          (fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) ω τB →
        let IS := fun i =>
          (kpNormalizedInduction (G (C.size i)) (D (C.size i)) hn ε (S i)).obj (τS i)
        let IC := (kpNormalizedInduction (G r) (D r) hn ε C).obj τC
        let IB := (kpNormalizedInduction (G r) (D r) hn ε (C.flatten S)).obj τB
        ((∀ i, letI := (D (C.size i)).topology; (X i).obj.IsSubrepresentation (IS i).obj) →
          letI := (D r).topology; IC.obj.IsSubrepresentation IB.obj) ∧
        ((∀ i, letI := (D (C.size i)).topology; (X i).obj.IsQuotient (IS i).obj) →
          letI := (D r).topology; IC.obj.IsQuotient IB.obj) ∧
        ((∀ i, Nonempty (X i ≅ IS i)) → Nonempty (IC ≅ IB))

end Langlands.KazhdanPatterson
