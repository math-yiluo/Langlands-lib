import Langlands.Covering.KazhdanPatterson.KPMultisegmentSelectedProducts
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumeration
import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductBlockIso
import Langlands.Covering.KazhdanPatterson.KPSegmentDegree
import Langlands.Covering.KazhdanPatterson.KPSegment
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Classification.SegmentHeadJacquetStatement
import Langlands.Representation.Geometric.WeylDefinitions
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Group.GL.OneBlockShape
import Langlands.Covering.KazhdanPatterson.KPTripleProducts

/-! # Independence of ordered products from the permitted enumeration -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

universe u

section Properties

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

set_option hygiene false in
local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- Associativity of products for isomorphic outer factors (Kaplan, Lapid and Zou, relation
(5.3) of Proposition 5.2(4)), for the covers `G s` obtained from an arbitrary family of cocycles
`K s` twisted by the determinant twist of `H` and `c`. Let `C` be a nonempty block shape of `r`
and `S` a refinement of each block of `C` into a nonempty block shape. Let `φ i l` be irreducible
genuine representations of the covers of the refined blocks and `X i` irreducible genuine
representations of the covers of the blocks of `C`. Let `τS i` be a metaplectic tensor product
of `(φ i l)_l` on the covered Levi of `S i` for some character `ωS i`, and let `τC` and `τB` be
metaplectic tensor products of `(X i)_i` on the covered Levi of `C` and of the concatenated family
`(φ i l)_(i, l)` on the covered Levi of `C.flatten S`, both for the same character `ω`. If every
`X i` is isomorphic to the normalized induction of `τS i`, then the normalized inductions of `τC`
and `τB` are isomorphic. For the Kazhdan–Patterson family this is the third assertion of
`KPProductAssociativityStatement`. -/
def KPProductAssociativityProperty (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : Prop :=
  ∀ (r : ℕ) (C : BlockShape r) (hC : 0 < C.length)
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
    (∀ i, Nonempty (X i ≅
      (kpNormalizedInduction (G (C.size i)) (D (C.size i)) hn ε (S i)).obj (τS i))) →
    Nonempty ((kpNormalizedInduction (G r) (D r) hn ε C).obj τC ≅
      (kpNormalizedInduction (G r) (D r) hn ε (C.flatten S)).obj τB)

/-- Commutation of irreducible products (Kaplan, Lapid and Zou, Proposition 5.2(5)), for the
covers `G s` obtained from an arbitrary family of cocycles `K s` twisted by the determinant twist
of `H` and `c`. Let `π₁, …, πₖ` be irreducible genuine representations of the covers of the
blocks of a nonempty block shape `B`, and let `τ` and `τ'` be metaplectic tensor products of
`(π₁, …, πₖ)` on the covered Levi of `B` and of `(πₖ, …, π₁)` on the covered Levi of the reversed
shape, for the same character `ω`. If the normalized induction of `τ` is irreducible, it is
isomorphic to the normalized induction of `τ'`. For the Kazhdan–Patterson family this is
`KPIrreducibleProductCommutationStatement`. -/
def KPProductCommutationProperty (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : Prop :=
  ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (G (B.size i)) (D (B.size i)).topology ε),
    (∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible) →
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (m' : NormalizedTwoCocycle.MapData
        (blockLeviCocycle B.reverse (fun i => K (B.reverse.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.reverse.leviEmbedding F))
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B)
      (τ' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε B.reverse),
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
        (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
      IsGenuineMetaplecticTensorProduct B.reverse n (G r) hn (D r) ε
        (fun i => K (B.reverse.size i)) H c m' hA (fun i => D (B.reverse.size i)) hB
        (fun i => π i.rev) ω τ' →
      letI := (D r).topology
      ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ).obj.IsIrreducible →
      Nonempty ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ ≅
        (kpNormalizedInduction (G r) (D r) hn ε B.reverse).obj τ')

/-- Products of two representations chosen by `R` for segments that are not weakly linked are
irreducible (Kaplan, Lapid and Zou, Proposition 7.4, irreducibility assertion). The product is the
normalized induction, along the ordered two-block shape `(deg Δ₁, deg Δ₂)` of the rank
`N = deg Δ₁ + deg Δ₂`, of a metaplectic tensor product of the two chosen representations for any
character of the centre. For the choices `Z(Δ)` and `L(Δ)` of the Kazhdan–Patterson family this
follows from the unlinked irreducibility implication in each branch of the first assertion of
`KPTwoSegmentProductStatement`. -/
def KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs {hn : (n : F) ≠ 0}
    {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) : Prop :=
  ∀ Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
    ¬ KPCuspidalSegment.IsWeaklyLinked Δ₁ Δ₂ →
    ∀ (X₁ : KPGenuineSmoothRep.{u, u} (G Δ₁.val.degree) (D Δ₁.val.degree).topology ε)
      (X₂ : KPGenuineSmoothRep.{u, u} (G Δ₂.val.degree) (D Δ₂.val.degree).topology ε),
    R Δ₁ X₁ → R Δ₂ X₂ →
    ∀ (N : ℕ) (h : Δ₁.val.degree + Δ₂.val.degree = N)
      (ω : Subgroup.center (G N).Extension →* ℂˣ)
      (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos
            Δ₂.val.degree_pos h)
          (fun i => K ((BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos
            Δ₂.val.degree_pos h).size i)) H c)
        (G N) (MonoidHom.id (rootsOfUnity n F))
        ((BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos
          Δ₂.val.degree_pos h).leviEmbedding F))
      (τ : KPGenuineLeviSmoothRep.{u, u} (G N) (D N).topology ε
        (BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos Δ₂.val.degree_pos h)),
      IsGenuineMetaplecticTensorProduct
        (BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos Δ₂.val.degree_pos h)
        n (G N) hn (D N) ε
        (fun i => K ((BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos
          Δ₂.val.degree_pos h).size i)) H c m hA
        (fun i => D ((BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos
          Δ₂.val.degree_pos h).size i)) Nat.zero_lt_two
        (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
          Δ₁.val.degree_pos Δ₂.val.degree_pos h X₁ X₂) ω τ →
      letI := (D N).topology
      ((kpNormalizedInduction (G N) (D N) hn ε
        (BlockShape.ofPair Δ₁.val.degree Δ₂.val.degree Δ₁.val.degree_pos Δ₂.val.degree_pos
          h)).obj τ).obj.IsIrreducible

end Properties

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {R : KPSegmentRepresentationChoice hn hA K H c D ε}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

omit [NeZero n] in
/-- A genuine representation of the cover of `GL_s(F)` is heterogeneously equal to a genuine
representation of the cover of `GL_r(F)` when `s = r`. -/
theorem KPGenuineSmoothRep.exists_heq_of_eq {s r : ℕ}
    (h : s = r) (Y : KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε) :
    ∃ Y' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, HEq Y Y' := by
  subst h
  exact ⟨Y, HEq.rfl⟩

omit [NeZero n] in
/-- Irreducibility is transported along a heterogeneous equality of genuine representations of
covers of general linear groups of equal ranks. -/
theorem KPGenuineSmoothRep.isIrreducible_of_heq {s r : ℕ}
    (h : s = r) {Y : KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε}
    {Y' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hY : HEq Y Y')
    (hirr : letI := (D s).topology; Y.obj.IsIrreducible) :
    letI := (D r).topology; Y'.obj.IsIrreducible := by
  subst h
  cases eq_of_heq hY
  exact hirr

namespace KPMultisegmentOrdering

/-- In positive degree, two ordered products along the same enumeration, for a coherent choice
and the same central character, are isomorphic. -/
theorem IsProductOf.nonempty_iso (hR : R.IsCoherent)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε}
    (hP : d.IsProductOf R ω P) (hP' : d.IsProductOf R ω P') : Nonempty (P ≅ P') := by
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨j⟩⟩ := hP.exists_of_pos hr
  obtain ⟨_, π', hπ', m', τ', hτ', ⟨j'⟩⟩ := hP'.exists_of_pos hr
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε d.shape π π' := fun i =>
    hR.weaklyEquivalent (d.segments i) (π i) (π' i) (hπ i) (hπ' i)
  have hirr (i : Fin d.shape.length) :
      letI := (D (d.shape.size i)).topology; (π' i).obj.IsIrreducible :=
    hR.isIrreducible (d.segments i) (π' i) (hπ' i)
  obtain ⟨i⟩ := kpInduced_iso_of_weakBlockEquivalence hn hA K H c D ε d.shape hd hweak hirr
    hr hskew hrad htorus m m' ω τ τ' hτ hτ'
  exact ⟨j ≪≫ i ≪≫ j'.symm⟩

omit [NeZero n] in
/-- The scalar power values of a concatenated family multiply block by block. -/
private theorem prod_kpScalarPowerValue_flatten {r : ℕ} (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i))
    (ψ : ∀ (i : Fin C.length) (l : Fin (e i).length),
      KPGenuineSmoothRep.{u, u} (G ((e i).shape.size l)) (D ((e i).shape.size l)).topology ε)
    (a : Fˣ) :
    ∏ k : Fin (flatten C e).length,
        kpScalarPowerValue (ψ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) a =
      ∏ i, ∏ l, kpScalarPowerValue (ψ i l) a :=
  (Fintype.prod_equiv finSigmaFinEquiv.symm _
    (fun q : (i : Fin C.length) × Fin (e i).length => kpScalarPowerValue (ψ q.1 q.2) a)
    fun _ => rfl).trans (Fintype.prod_sigma' fun i l => kpScalarPowerValue (ψ i l) a)

/-- Regrouping an ordered product along a concatenation of enumerations. Suppose that each
piece `e i` has an irreducible ordered product `X i`. Then an ordered product along the
concatenation is the product of the `X i` along the block shape of the pieces, and conversely
such a product of the `X i` is an ordered product along the concatenation. -/
theorem exists_isProductOf_flatten_iff (hR : R.IsCoherent)
    (hassoc : KPProductAssociativityProperty hn hA K H c D ε)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i))
    (X : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} (G (C.size i)) (D (C.size i)).topology ε)
    (hXirr : ∀ i, letI := (D (C.size i)).topology; (X i).obj.IsIrreducible)
    (ωS : ∀ i, Subgroup.center (G (C.size i)).Extension →* ℂˣ)
    (hX : ∀ i, (e i).IsProductOf R (ωS i) (X i))
    (mC : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun i => K (C.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ) :
    (∀ P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, (flatten C e).IsProductOf R ω P →
      ∃ τC : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C,
        IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε (fun i => K (C.size i)) H c mC
          hA (fun i => D (C.size i)) (CuspidalSupport.length_pos_of_pos C hr) X ω τC ∧
        Nonempty (P ≅ (kpNormalizedInduction (G r) (D r) hn ε C).obj τC)) ∧
    (∀ τC : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C,
      IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε (fun i => K (C.size i)) H c mC
          hA (fun i => D (C.size i)) (CuspidalSupport.length_pos_of_pos C hr) X ω τC →
      ∃ P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε, (flatten C e).IsProductOf R ω P ∧
        Nonempty (P ≅ (kpNormalizedInduction (G r) (D r) hn ε C).obj τC)) := by
  have hC := CuspidalSupport.length_pos_of_pos C hr
  have hdf := (flatten C e).length_pos_of_degree_pos hr
  choose hdi ψ hψR mS τS hτS hiso using fun i => (hX i).exists_of_pos (C.positive i)
  let S : Geometric.BlockRefinement C := fun i => (e i).shape
  have hψirr (i : Fin C.length) (l : Fin (S i).length) :
      letI := (D ((S i).size l)).topology; (ψ i l).obj.IsIrreducible :=
    hR.isIrreducible ((e i).segments l) (ψ i l) (hψR i l)
  let φ : ∀ k : Fin (flatten C e).shape.length, KPGenuineSmoothRep.{u, u}
      (G ((flatten C e).shape.size k)) (D ((flatten C e).shape.size k)).topology ε :=
    fun k => ψ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hφR (k : Fin (flatten C e).length) : R ((flatten C e).segments k) (φ k) :=
    hψR (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hφirr (k : Fin (flatten C e).shape.length) :
      letI := (D ((flatten C e).shape.size k)).topology; (φ k).obj.IsIrreducible :=
    hψirr (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  have hsvX (i : Fin C.length) (a : Fˣ) :
      kpScalarPowerValue (X i) a = ∏ l, kpScalarPowerValue (ψ i l) a := by
    obtain ⟨m₀, hm₀⟩ := hcmp (C.positive i) (S i)
    exact (kpScalarPowerValue_eq_character (X i) (hXirr i) (ωS i) (hX i).hasCentralCharacter
      hA a).trans ((kpTensor_centralCharacter_values (S i) (hdi i) (C.positive i) m₀ hm₀ hskew
        hrad htorus (ψ i) (hψirr i) (mS i) (ωS i) (τS i) (hτS i)).2 a)
  have hprod (a : Fˣ) :
      ∏ k, kpScalarPowerValue (φ k) a = ∏ i, kpScalarPowerValue (X i) a :=
    (prod_kpScalarPowerValue_flatten C e ψ a).trans
      (Finset.prod_congr rfl fun i _ => (hsvX i a).symm)
  obtain ⟨mB, hmB⟩ := hcmp hr (flatten C e).shape
  obtain ⟨mC₀, hmC₀⟩ := hcmp hr C
  constructor
  · intro P hP
    obtain ⟨_, π, hπ, m, τ, hτ, ⟨j⟩⟩ := hP.exists_of_pos hr
    have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε (flatten C e).shape π φ := fun k =>
      hR.weaklyEquivalent ((flatten C e).segments k) (π k) (φ k) (hπ k) (hφR k)
    have hτφ := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences
      (flatten C e).shape n (G r) hn (D r) ε (fun k => K ((flatten C e).shape.size k)) H c m hA
      (fun k => D ((flatten C e).shape.size k)) hdf hweak hτ
    have hv := kpTensor_centralCharacter_values (flatten C e).shape hdf hr mB hmB hskew hrad
      htorus φ hφirr m ω τ hτφ
    obtain ⟨τC, hτC⟩ := exists_kpTensor_of_centralCharacter_values C hC hr mC₀ hmC₀ hskew hrad
      htorus X hXirr mC ω ⟨hv.1, fun a => (hv.2 a).trans (hprod a)⟩
    obtain ⟨i⟩ := hassoc r C hC S hdi ψ hψirr X hXirr mS ωS τS hτS mC hdf m ω τC τ hτC hτφ hiso
    exact ⟨τC, hτC, ⟨j ≪≫ i.symm⟩⟩
  · intro τC hτC
    have hv := kpTensor_centralCharacter_values C hC hr mC₀ hmC₀ hskew hrad htorus X hXirr mC ω
      τC hτC
    obtain ⟨τ, hτ⟩ := exists_kpTensor_of_centralCharacter_values (flatten C e).shape hdf hr mB
      hmB hskew hrad htorus φ hφirr mB ω ⟨hv.1, fun a => (hv.2 a).trans (hprod a).symm⟩
    obtain ⟨i⟩ := hassoc r C hC S hdi ψ hψirr X hXirr mS ωS τS hτS mC hdf mB ω τC τ hτC hτ hiso
    exact ⟨(kpNormalizedInduction (G r) (D r) hn ε (flatten C e).shape).obj τ,
      Or.inl ⟨hdf, φ, hφR, mB, τ, hτ, ⟨Iso.refl _⟩⟩, ⟨i.symm⟩⟩

/-- Reversing an irreducible ordered product. If an ordered product along `d` is irreducible,
the reversed enumeration has an isomorphic ordered product for the same central character. -/
theorem IsProductOf.exists_reverse (hR : R.IsCoherent)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε}
    (hX : d.IsProductOf R ω X) (hXirr : letI := (D r).topology; X.obj.IsIrreducible) :
    ∃ X' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε,
      d.reverse.IsProductOf R ω X' ∧ Nonempty (X ≅ X') := by
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨j⟩⟩ := hX.exists_of_pos hr
  have hirr (i : Fin d.shape.length) :
      letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    hR.isIrreducible (d.segments i) (π i) (hπ i)
  obtain ⟨m₀, hm₀⟩ := hcmp hr d.shape
  obtain ⟨m', hm'⟩ := hcmp hr d.shape.reverse
  have hv := kpTensor_centralCharacter_values d.shape hd hr m₀ hm₀ hskew hrad htorus π hirr m ω
    τ hτ
  let π' : ∀ i : Fin d.shape.reverse.length, KPGenuineSmoothRep.{u, u}
      (G (d.shape.reverse.size i)) (D (d.shape.reverse.size i)).topology ε := fun i => π i.rev
  have hirr' (i : Fin d.shape.reverse.length) :
      letI := (D (d.shape.reverse.size i)).topology; (π' i).obj.IsIrreducible :=
    hirr i.rev
  have hprod (a : Fˣ) :
      ∏ i, kpScalarPowerValue (π i) a = ∏ i, kpScalarPowerValue (π' i) a :=
    Fintype.prod_equiv Fin.revPerm _ _ fun i =>
      congrArg (fun k => kpScalarPowerValue (π k) a) (Fin.rev_rev i).symm
  obtain ⟨τ', hτ'⟩ := exists_kpTensor_of_centralCharacter_values d.shape.reverse hd hr m' hm'
    hskew hrad htorus π' hirr' m' ω ⟨hv.1, fun a => (hv.2 a).trans (hprod a)⟩
  have hInd : letI := (D r).topology
      ((kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ).obj.IsIrreducible := by
    let := (D r).topology
    exact SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso j) hXirr
  obtain ⟨i⟩ := hcomm r d.shape hd π hirr m m' ω τ τ' hτ hτ' hInd
  exact ⟨(kpNormalizedInduction (G r) (D r) hn ε d.shape.reverse).obj τ',
    Or.inl ⟨hd, π', fun i => hπ i.rev, m', τ', hτ', ⟨Iso.refl _⟩⟩, ⟨j ≪≫ i⟩⟩

/-- An enumeration with a single segment has an irreducible ordered product, namely a chosen
representation of that segment, for its central character. -/
theorem exists_isProductOf_of_length_eq_one (hR : R.IsCoherent)
    (hone : KPOneBlockProductFor hn hA K H c D ε)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) (g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hg : g.length = 1) :
    ∃ (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
      g.IsProductOf R ω X ∧ (letI := (D r).topology; X.obj.IsIrreducible) := by
  have hd : 0 < g.length := by omega
  have hi₀ (i : Fin g.length) : i = ⟨0, hd⟩ := Fin.ext (by have := i.isLt; omega)
  have hsize : g.shape.size ⟨0, hd⟩ = r :=
    (Fintype.sum_eq_single (f := g.shape.size) ⟨0, hd⟩ fun i hi => absurd (hi₀ i) hi).symm.trans
      g.shape.sum_eq
  choose π hπ using fun i : Fin g.length => hR.exists_rep (g.segments i)
  obtain ⟨X, hX⟩ := KPGenuineSmoothRep.exists_heq_of_eq hsize (π ⟨0, hd⟩)
  have hXirr : letI := (D r).topology; X.obj.IsIrreducible :=
    KPGenuineSmoothRep.isIrreducible_of_heq hsize hX
      (hR.isIrreducible (g.segments ⟨0, hd⟩) (π ⟨0, hd⟩) (hπ ⟨0, hd⟩))
  obtain ⟨ω, hω⟩ := exists_centralCharacter_of_irreducible_genuine (K := K) (H := H) (c := c)
    (D := D) (r := r) X hXirr
  obtain ⟨μ, hμ⟩ := hcmp hr (oneBlock r hr)
  obtain ⟨τ, hτ⟩ := exists_kpTensor_of_centralCharacter_values (oneBlock r hr) Nat.one_pos
    hr μ hμ hskew hrad htorus (fun _ => X) (fun _ => hXirr) μ ω
    ⟨genuine_of_hasScalarCharacter X hXirr ω hω, fun a =>
      (kpScalarPowerValue_eq_character X hXirr ω hω hA a).symm.trans
        (Fin.prod_univ_one (fun _ => kpScalarPowerValue X a)).symm⟩
  obtain ⟨k⟩ := hone r hr X hXirr ω hω μ τ hτ
  obtain ⟨m', -⟩ := hcmp hr g.shape
  have hshape : oneBlock r hr = g.shape :=
    BlockShape.ext_of_size hg.symm fun i =>
      hsize.symm.trans (congrArg g.shape.size (hi₀ _).symm)
  obtain ⟨τ', hτ', ⟨k'⟩⟩ := exists_kpTensor_of_shape_eq hshape Nat.one_pos hd (fun _ => X) π
    (fun _ i' _ => by
      have h := hi₀ i'
      subst h
      exact hX.symm)
    μ m' ω τ hτ
  exact ⟨ω, X, Or.inl ⟨hd, π, hπ, m', τ', hτ', ⟨k.symm ≪≫ k'⟩⟩, hXirr⟩

omit [NeZero n] in
/-- An ordered product of chosen representations of two segments that are not weakly linked is
irreducible. -/
theorem IsProductOf.isIrreducible_of_pair (hR : R.IsCoherent)
    (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} (hr : 0 < r) {g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    {a b : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hg : List.ofFn g.segments = [a, b])
    (hab : ¬ KPCuspidalSegment.IsWeaklyLinked a b)
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hP : g.IsProductOf R ω P) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  have hl : g.length = 2 := by simpa using congrArg List.length hg
  have h₀ : 0 < g.length := by omega
  have h₁ : 1 < g.length := by omega
  have ha : g.segments ⟨0, h₀⟩ = a :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hg (by rw [List.length_ofFn]; omega))
  have hb : g.segments ⟨1, h₁⟩ = b :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hg (by rw [List.length_ofFn]; omega))
  have hsizes : a.val.degree + b.val.degree = r := by
    have h := g.multisegment_degree
    rw [KPMultisegmentOrdering.multisegment, hg, KPMultisegment.degree_coe] at h
    simpa using h
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨j⟩⟩ := hP.exists_of_pos hr
  obtain ⟨X₁, hX₁⟩ := KPGenuineSmoothRep.exists_heq_of_eq
    (congrArg (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.val.degree) ha)
    (π ⟨0, h₀⟩)
  obtain ⟨X₂, hX₂⟩ := KPGenuineSmoothRep.exists_heq_of_eq
    (congrArg (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.val.degree) hb)
    (π ⟨1, h₁⟩)
  have hR₁ : R a X₁ := hR.of_support_eq (g.segments ⟨0, h₀⟩) a
    (congrArg (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.val.support) ha)
    (π ⟨0, h₀⟩) X₁ hX₁ (hπ ⟨0, h₀⟩)
  have hR₂ : R b X₂ := hR.of_support_eq (g.segments ⟨1, h₁⟩) b
    (congrArg (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.val.support) hb)
    (π ⟨1, h₁⟩) X₂ hX₂ (hπ ⟨1, h₁⟩)
  have hshape : g.shape = BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos
      b.val.degree_pos hsizes :=
    BlockShape.ext_of_size hl fun i => by
      rcases i with ⟨_ | _ | k, hk⟩
      · exact congrArg (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.val.degree) ha
      · exact congrArg (fun Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε => Δ.val.degree) hb
      · exact absurd hk (by change ¬ k + 2 < g.length; omega)
  obtain ⟨m'', -⟩ := hcmp hr (BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos
    b.val.degree_pos hsizes)
  obtain ⟨τ'', hτ'', ⟨k⟩⟩ := exists_kpTensor_of_eq_ofPair a.val.degree_pos b.val.degree_pos
    hsizes hshape hd π X₁ X₂
    (fun i hi => (congr_arg_heq π (Fin.ext hi : i = ⟨0, h₀⟩)).trans hX₁)
    (fun i hi => (congr_arg_heq π (Fin.ext hi : i = ⟨1, h₁⟩)).trans hX₂)
    m m'' ω τ hτ
  have hirr := hpair a b hab X₁ X₂ hR₁ hR₂ r hsizes ω m'' τ'' hτ''
  let := (D r).topology
  exact SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso (j ≪≫ k).symm) hirr

/-- A group of one segment, or of two segments that are not weakly linked, has an irreducible
ordered product. -/
theorem exists_isProductOf_of_group (hR : R.IsCoherent)
    (hone : KPOneBlockProductFor hn hA K H c D ε)
    (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) (g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    {a b : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hab : ¬ KPCuspidalSegment.IsWeaklyLinked a b)
    (hg : (∃ x, List.ofFn g.segments = [x]) ∨ List.ofFn g.segments = [a, b]) :
    ∃ (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
      g.IsProductOf R ω X ∧ (letI := (D r).topology; X.obj.IsIrreducible) := by
  rcases hg with ⟨x, hx⟩ | hx
  · exact exists_isProductOf_of_length_eq_one hR hone hcmp hskew hrad htorus hr g
      (by simpa using congrArg List.length hx)
  · obtain ⟨m, -⟩ := hcmp hr g.shape
    obtain ⟨ω, P, hP⟩ := exists_isProductOf hR hr g m hskew hrad htorus
    exact ⟨ω, P, hP, hP.isIrreducible_of_pair hR hpair hcmp hr hx hab⟩

/-- Exchanging two adjacent segments that are not weakly linked. An ordered product along an
enumeration `s ++ a :: b :: t` is isomorphic to an ordered product along an enumeration
`s ++ b :: a :: t`, for the same central character. -/
theorem IsProductOf.exists_swap (hR : R.IsCoherent)
    (hassoc : KPProductAssociativityProperty hn hA K H c D ε)
    (hone : KPOneBlockProductFor hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (s t : List (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (a b : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (hd : List.ofFn d.segments = s ++ a :: b :: t)
    (hab : ¬ KPCuspidalSegment.IsWeaklyLinked a b)
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hP : d.IsProductOf R ω P) :
    ∃ (d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
      (P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
      List.ofFn d'.segments = s ++ b :: a :: t ∧ d'.IsProductOf R ω P' ∧ Nonempty (P ≅ P') := by
  obtain ⟨C, e, rfl, hlist, hgroups⟩ := d.exists_flatten_of_adjacent s t a b hd
  have hC := CuspidalSupport.length_pos_of_pos C hr
  choose ωS X hX hXirr using fun i =>
    exists_isProductOf_of_group hR hone hpair hcmp hskew hrad htorus (C.positive i) (e i) hab
      (hgroups i)
  choose X' hX' hXX' using fun i =>
    (hX i).exists_reverse hR hcomm hcmp hskew hrad htorus (C.positive i) (hXirr i)
  have hX'irr (i : Fin C.length) :
      letI := (D (C.size i)).topology; (X' i).obj.IsIrreducible := by
    let := (D (C.size i)).topology
    exact SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso (hXX' i).some) (hXirr i)
  obtain ⟨mC, -⟩ := hcmp hr C
  obtain ⟨τC, hτC, ⟨j⟩⟩ := (exists_isProductOf_flatten_iff hR hassoc hcmp hskew hrad htorus hr
    C e X hXirr ωS hX mC ω).1 P hP
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε C X X' := fun i =>
    letI := (D (C.size i)).topology
    isKPWeaklyEquivalent_of_iso _ _ _ _ n hn ε (hXX' i).some
  have hτC' := IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences C n (G r) hn (D r) ε
    (fun i => K (C.size i)) H c mC hA (fun i => D (C.size i)) hC hweak hτC
  obtain ⟨P', hP', ⟨j'⟩⟩ := (exists_isProductOf_flatten_iff hR hassoc hcmp hskew hrad htorus hr
    C (fun i => (e i).reverse) X' hX'irr ωS hX' mC ω).2 τC hτC'
  exact ⟨_, P', hlist, hP', ⟨j ≪≫ j'.symm⟩⟩

/-- Changing the presentation of each segment of an enumeration, keeping supports, gives an
enumeration of the same total degree. -/
theorem exists_ofFn_eq_of_forall₂_support {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    {l : List (KPCuspidalSegment.{u, u} hn hA K H c D ε)}
    (hl : List.Forall₂ (fun a b => a.val.support = b.val.support) (List.ofFn d.segments) l) :
    ∃ d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r, List.ofFn d₁.segments = l := by
  have hlen : d.length = l.length := by simpa using hl.length_eq
  have hsupp (i' : Fin l.length) :
      (d.segments (Fin.cast hlen.symm i')).val.support = (l.get i').val.support := by
    have h := hl.get (i := i'.val) (by rw [List.length_ofFn, hlen]; exact i'.isLt) i'.isLt
    rw [List.get_ofFn] at h
    exact h
  refine ⟨⟨l.length, l.get, ?_⟩, List.ofFn_get l⟩
  calc ∑ i, (l.get i).val.degree
      = ∑ i : Fin l.length, (d.segments (Fin.cast hlen.symm i)).val.degree :=
        Finset.sum_congr rfl fun i _ =>
          (KPCuspidalSegment.degree_eq_of_support_eq (hsupp i)).symm
    _ = ∑ i, (d.segments i).val.degree :=
        Fin.sum_congr' (fun i => (d.segments i).val.degree) hlen.symm
    _ = r := d.degree_sum

/-- Changing the presentation of each segment of an enumeration, keeping supports, keeps every
ordered product in positive degree. -/
theorem IsProductOf.of_forall₂_support (hR : R.IsCoherent) {r : ℕ} (hr : 0 < r)
    {d d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (hl : List.Forall₂ (fun a b => a.val.support = b.val.support)
      (List.ofFn d.segments) (List.ofFn d₁.segments))
    (m₁ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d₁.shape (fun i => K (d₁.shape.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (d₁.shape.leviEmbedding F))
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε} (hP : d.IsProductOf R ω P) :
    d₁.IsProductOf R ω P := by
  have hlen : d.length = d₁.length := by simpa using hl.length_eq
  have hsupp (i : Fin d.length) :
      (d.segments i).val.support = (d₁.segments (Fin.cast hlen i)).val.support := by
    have h := hl.get (i := i.val) (by rw [List.length_ofFn]; exact i.isLt)
      (by rw [List.length_ofFn, ← hlen]; exact i.isLt)
    rw [List.get_ofFn, List.get_ofFn] at h
    exact h
  have hsupp' (i' : Fin d₁.length) :
      (d.segments (Fin.cast hlen.symm i')).val.support = (d₁.segments i').val.support := by
    have h := hl.get (i := i'.val) (by rw [List.length_ofFn, hlen]; exact i'.isLt)
      (by rw [List.length_ofFn]; exact i'.isLt)
    rw [List.get_ofFn, List.get_ofFn] at h
    exact h
  have hshape : d.shape = d₁.shape := BlockShape.ext_of_size hlen fun i =>
    KPCuspidalSegment.degree_eq_of_support_eq (hsupp i)
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨j⟩⟩ := hP.exists_of_pos hr
  have hd₁ : 0 < d₁.length := hlen ▸ hd
  have hex (i' : Fin d₁.length) := KPGenuineSmoothRep.exists_heq_of_eq
    (show d.shape.size (Fin.cast hlen.symm i') = d₁.shape.size i' from
      KPCuspidalSegment.degree_eq_of_support_eq (hsupp' i'))
    (π (Fin.cast hlen.symm i'))
  choose π' hπ' using hex
  have hπ'R (i' : Fin d₁.length) : R (d₁.segments i') (π' i') :=
    hR.of_support_eq (d.segments (Fin.cast hlen.symm i')) (d₁.segments i') (hsupp' i')
      (π (Fin.cast hlen.symm i')) (π' i') (hπ' i') (hπ (Fin.cast hlen.symm i'))
  obtain ⟨τ', hτ', ⟨k⟩⟩ := exists_kpTensor_of_shape_eq hshape hd hd₁ π π'
    (fun i i' hii' => (congr_arg_heq π (Fin.ext hii' : i = Fin.cast hlen.symm i')).trans (hπ' i'))
    m m₁ ω τ hτ
  exact Or.inl ⟨hd₁, π', hπ'R, m₁, τ', hτ', ⟨j ≪≫ k⟩⟩

/-- Ordered products along two allowed enumerations of the same segments, for a coherent choice
and the same central character, are isomorphic in positive degree, provided every weakly linked
pair of segments is in weak precedence order in one of the two directions. -/
theorem IsProductOf.nonempty_iso_of_sameSegments (hR : R.IsCoherent)
    (hassoc : KPProductAssociativityProperty hn hA K H c D ε)
    (hone : KPOneBlockProductFor hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hlink : ∀ a b : KPCuspidalSegment.{u, u} hn hA K H c D ε,
      KPCuspidalSegment.IsWeaklyLinked a b → a.WeaklyPrecedes b ∨ b.WeaklyPrecedes a)
    {r : ℕ} (hr : 0 < r) {d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (hd : d.IsPrecedenceOrdered) (hd' : d'.IsPrecedenceOrdered)
    (hsame : d.multisegment.SameSegments d'.multisegment)
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {P P' : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε}
    (hP : d.IsProductOf R ω P) (hP' : d'.IsProductOf R ω P') : Nonempty (P ≅ P') := by
  obtain ⟨l, hl, hreach⟩ := d.exists_support_replacement_of_sameSegments d' hsame hd hd'
  obtain ⟨d₁, hd₁⟩ := d.exists_ofFn_eq_of_forall₂_support hl
  obtain ⟨m₁, _⟩ := hcmp hr d₁.shape
  have hl₁ : List.Forall₂ (fun a b => a.val.support = b.val.support)
      (List.ofFn d.segments) (List.ofFn d₁.segments) := by
    rw [hd₁]
    exact hl
  have hP₁ : d₁.IsProductOf R ω P := hP.of_forall₂_support hR hr hl₁ m₁
  have key := hreach.preserves
    (P := fun l' => ∃ (d₂ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
      (Q : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
      List.ofFn d₂.segments = l' ∧ d₂.IsProductOf R ω Q ∧ Nonempty (P ≅ Q))
    (fun s t a b hab hba h => by
      obtain ⟨d₂, Q, hd₂, hQ, ⟨e⟩⟩ := h
      have hlinked : ¬ KPCuspidalSegment.IsWeaklyLinked a b := fun hw =>
        (hlink a b hw).elim hab hba
      obtain ⟨d₃, Q', hd₃, hQ', ⟨e'⟩⟩ := hQ.exists_swap hR hassoc hone hcomm hpair hcmp hskew
        hrad htorus hr s t a b hd₂ hlinked
      exact ⟨d₃, Q', hd₃, hQ', ⟨e ≪≫ e'⟩⟩)
    ⟨d₁, P, hd₁, hP₁, ⟨Iso.refl _⟩⟩
  obtain ⟨d₂, Q, hd₂, hQ, ⟨e⟩⟩ := key
  have hQ' : d'.IsProductOf R ω Q := ext_of_ofFn_eq hd₂ ▸ hQ
  obtain ⟨e'⟩ := hQ'.nonempty_iso hR hskew hrad htorus hr hP'
  exact ⟨e ≪≫ e'⟩

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
