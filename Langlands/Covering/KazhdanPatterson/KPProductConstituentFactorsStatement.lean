import Langlands.Covering.KazhdanPatterson.KPProductAssociativityStatement

/-! # Irreducible subrepresentations and quotients of regrouped products -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 5.2(1) (exactness of the product in each factor) combined
with relation (5.3) of Proposition 5.2(4), for the Kazhdan–Patterson covers `G s` of `GL_s(F)`
with parameter `c`. Let `C` be a nonempty block shape of `r` and `S` a refinement of each of its
blocks into nonempty block shapes. Let `φ i l` be irreducible genuine representations of the
covers of the refined blocks. For each block `i` of `C`, let `τS i` be a metaplectic tensor
product of `(φ i l)_l` on the covered Levi of `S i`, for any character of the centre of
`G (C.size i)`, and write `IS i` for its normalized induction in `G (C.size i)`. Let `τB` be a
metaplectic tensor product of the concatenated family `(φ i l)_(i, l)` on the covered Levi of the
flattened shape `C.flatten S`, for a character `ω` of the centre of `G r`, and `IB` its normalized
induction in `G r`. Fix comparison data `mC` for the block Levi cocycle of `C`. Let `Z` be an
irreducible genuine representation of `G r`.

* If `Z` is a subrepresentation of `IB`, there are irreducible subquotients `X i` of the `IS i`
  and a metaplectic tensor product `τC` of `(X i)_i` on the covered Levi of `C`, for `mC` and `ω`,
  such that `Z` is a subrepresentation of the normalized induction of `τC`.
* If `Z` is a quotient of `IB`, the same holds with `Z` a quotient of the normalized induction
  of `τC`. -/
def KPProductConstituentFactorsStatement : Prop :=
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
        (τB : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε (C.flatten S)),
        IsGenuineMetaplecticTensorProduct (C.flatten S) n (G r) hn (D r) ε
          (fun k => K ((C.flatten S).size k)) H c mB hA (fun k => D ((C.flatten S).size k)) hB
          (fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) ω τB →
        let IS := fun i =>
          (kpNormalizedInduction (G (C.size i)) (D (C.size i)) hn ε (S i)).obj (τS i)
        let IB := (kpNormalizedInduction (G r) (D r) hn ε (C.flatten S)).obj τB
        -- `X` are irreducible subquotients of the `IS i` and `τC` is a metaplectic tensor
        -- product of them on the covered Levi of `C`, for `mC` and `ω`.
        let IsFactorization : (∀ i : Fin C.length,
            KPGenuineSmoothRep.{u, u} (G (C.size i)) (D (C.size i)).topology ε) →
            KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C → Prop := fun X τC =>
          (∀ i, letI := (D (C.size i)).topology
            (X i).obj.IsIrreducible ∧ (X i).obj.IsSubquotient (IS i).obj) ∧
          IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε
            (fun i => K (C.size i)) H c mC hA (fun i => D (C.size i)) hC X ω τC
        ∀ Z : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε,
          (letI := (D r).topology; Z.obj.IsIrreducible) →
          ((letI := (D r).topology; Z.obj.IsSubrepresentation IB.obj) →
            ∃ X τC, IsFactorization X τC ∧
              letI := (D r).topology
              Z.obj.IsSubrepresentation ((kpNormalizedInduction (G r) (D r) hn ε C).obj τC).obj) ∧
          ((letI := (D r).topology; Z.obj.IsQuotient IB.obj) →
            ∃ X τC, IsFactorization X τC ∧
              letI := (D r).topology
              Z.obj.IsQuotient ((kpNormalizedInduction (G r) (D r) hn ε C).obj τC).obj)

end Langlands.KazhdanPatterson
