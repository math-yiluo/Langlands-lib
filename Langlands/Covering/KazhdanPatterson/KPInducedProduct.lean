import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPMultisegmentScalarCompatibility
import Langlands.Covering.KazhdanPatterson.KPTensorExistence
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison

/-! # Products of genuine representations along block shapes

For a block shape `B` of `r`, a family `π` of genuine representations of the covers of the
blocks of `B` and a character `ω` of the centre of the cover of `GL_r(F)`, the predicate
`IsKPInducedProduct` says that a representation is isomorphic to the normalized induction along
`B` of a witness `τ` of `IsGenuineMetaplecticTensorProduct`: an irreducible genuine
representation of the covered Levi subgroup on which the centre acts through `ω` and which
receives a nonzero intertwiner from the tensor product of the restrictions of the `π i` to the
determinant-power subgroups.

For irreducible factors and a character `ω` compatible with them, such a witness is the
metaplectic tensor product `(π₁ ⊗ ⋯ ⊗ πₖ)_ω` of Kaplan, Lapid and Zou, (4.8), and the predicate
says that the representation is isomorphic to their Bernstein–Zelevinsky product
`(π₁ × ⋯ × πₖ)_ω` (§5.2). For reducible factors the predicate is not the source's product: the
witness is always irreducible. In the split case `n = 1` with one block of size one, the factor
`1 ⊕ 1` and the trivial character, the source product is `1 ⊕ 1`, while the predicate holds for
the trivial representation `1` (the projection `1 ⊕ 1 → 1` is a nonzero intertwiner) and fails
for `1 ⊕ 1`, since induction along one block does not change the witness.

The lemmas below give the calculus of the predicate: transport along isomorphisms and equal
shapes, change of factors within their isomorphism classes, uniqueness up to isomorphism for
irreducible factors, the central character of a product, and existence of a product from the
scalar values of irreducible factors. In the lemmas, "a product" means a representation
satisfying `IsKPInducedProduct`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Product

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- `P` is isomorphic to the normalized induction along the block shape `B` of a genuine
representation `τ` of the covered Levi subgroup satisfying `IsGenuineMetaplecticTensorProduct`
for the family `π` and the character `ω` of the centre of the cover of `GL_r(F)`, relative to
some comparison cochain between the block cocycle and the cocycle of rank `r`: `τ` is
irreducible, the centre acts on it through `ω`, and some intertwiner from the tensor product of
the restrictions of the `π i` to the determinant-power subgroups into the restriction of `τ` is
nonzero. For irreducible `π i` this says that `P` is isomorphic to the Bernstein–Zelevinsky
product `(π₁ × ⋯ × πₖ)_ω` of Kaplan, Lapid and Zou, §5.2; for reducible factors it differs from
that product (see the module documentation). -/
def IsKPInducedProduct {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε) : Prop :=
  letI := (D r).topology
  ∃ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B),
    IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
        (fun i => D (B.size i)) hB π ω τ ∧
      Nonempty ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ ≅ P)

variable {hn hA K H c D ε}

namespace IsKPInducedProduct

variable {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
  {π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε}
  {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {P P' : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}

/-- The normalized induction of a witness of `IsGenuineMetaplecticTensorProduct` satisfies
`IsKPInducedProduct`. -/
theorem of_isGenuineMetaplecticTensorProduct
    {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)}
    {τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B}
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π ω τ) :
    IsKPInducedProduct hn hA K H c D ε B hB π ω
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ) :=
  ⟨m, τ, hτ, ⟨Iso.refl _⟩⟩

/-- A representation isomorphic to a product is a product. -/
theorem of_iso (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) (e : P ≅ P') :
    IsKPInducedProduct hn hA K H c D ε B hB π ω P' := by
  obtain ⟨m, τ, hτ, ⟨i⟩⟩ := h
  exact ⟨m, τ, hτ, ⟨i ≪≫ e⟩⟩

/-- Products transport along an equality of block shapes with matching families. -/
theorem of_shape_eq {B' : BlockShape r} (hBB' : B = B') (hB' : 0 < B'.length)
    {π' : ∀ i : Fin B'.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B'.size i)) (D (B'.size i)).topology ε}
    (hπ : HEq π π') (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) :
    IsKPInducedProduct hn hA K H c D ε B' hB' π' ω P := by
  subst hBB'
  obtain rfl := eq_of_heq hπ
  exact h

/-- A product has central character `ω`. -/
theorem hasScalarCharacter (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) :
    letI := (D r).topology
    HasScalarCharacter P.obj.representation (Subgroup.center (𝒢 r).Extension).subtype ω := by
  obtain ⟨m, τ, hτ, ⟨i⟩⟩ := h
  exact kpInduced_hasCentralCharacter (hn := hn) ω P τ hτ.2.1 ⟨i.symm⟩

/-- Replacing the factors of a product by isomorphic representations gives the same product. -/
theorem of_factor_iso
    {π' : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε}
    (e : ∀ i, Nonempty (π i ≅ π' i)) (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P) :
    IsKPInducedProduct hn hA K H c D ε B hB π' ω P := by
  obtain ⟨m, τ, hτ, hP⟩ := h
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε B π π' := fun i => by
    let := (D (B.size i)).topology
    exact isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (e i).some
  refine ⟨m, τ, ?_, hP⟩
  exact IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences B n (𝒢 r) hn
    (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB hweak hτ

variable [NeZero n]

/-- Two products of the same irreducible family at the same central character are isomorphic. -/
theorem nonempty_iso (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (h' : IsKPInducedProduct hn hA K H c D ε B hB π ω P') :
    Nonempty (P ≅ P') := by
  obtain ⟨m, τ, hτ, ⟨i⟩⟩ := h
  obtain ⟨m', τ', hτ', ⟨i'⟩⟩ := h'
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε B π π := fun i => by
    let := (D (B.size i)).topology
    exact isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (Iso.refl _)
  obtain ⟨j⟩ := kpInduced_iso_of_weakBlockEquivalence hn hA K H c D ε B hB hweak hirr hr hskew
    hrad htorus m m' ω τ τ' hτ hτ'
  exact ⟨i.symm ≪≫ j ≪≫ i'⟩

/-- The scalar values of a product of irreducible factors: its central character `ω` is genuine,
and at the canonical lift of `a ^ n I` it takes the product over the blocks of the scalars by
which the lifts of `a ^ n I` act on the factors. Here `m₀` is any comparison with trivial
cochain. -/
theorem blockScalar
    (h : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (hm₀ : ∀ g, m₀.cochain g = 1) (hr : 0 < r)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin r → Fˣ,
      (K r).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v) :
    (∀ a, ω ⟨inl (𝒢 r) a, (𝒢 r).inl_mem_center a⟩ = ε.val a) ∧
      ∀ a : Fˣ, (ω ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩ : ℂ) =
        ∏ i, kpBlockScalar B π a i := by
  obtain ⟨m, τ, hτ, -⟩ := h
  have hτ₀ := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m m₀ hA (fun i => D (B.size i)) hB π ω τ).mp hτ
  exact (kpBlockTensor_compatible_iff_blockScalar B m₀ hm₀ hB hr π hirr hskew hrad hσ ω).mp
    (centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
      (fun i => K (B.size i)) H c m₀ hA (fun i => D (B.size i)) hB π hirr ω τ hτ₀)

/-- A product of irreducible factors exists for every genuine character `ω` of the centre whose
value at the canonical lift of `a ^ n I` is the product of the block scalars, given a comparison
`m` with trivial cochain. -/
theorem exists_of_blockScalar
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) (hr : 0 < r)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (hσ : ∀ t v : Fin r → Fˣ,
      (K r).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v)
    (hgen : ∀ a, ω ⟨inl (𝒢 r) a, (𝒢 r).inl_mem_center a⟩ = ε.val a)
    (hscalar : ∀ a : Fˣ,
      (ω ⟨scalarPowerLift (𝒢 r) n a, scalarPowerLift_mem_center (𝒢 r) n hA a⟩ : ℂ) =
        ∏ i, kpBlockScalar B π a i) :
    ∃ P, IsKPInducedProduct hn hA K H c D ε B hB π ω P := by
  have hω := (kpBlockTensor_compatible_iff_blockScalar (hn := hn) (hA := hA) B m hm hB hr π hirr
    hskew hrad hσ ω).mpr ⟨hgen, hscalar⟩
  obtain ⟨τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π hirr ω hω
  exact ⟨_, of_isGenuineMetaplecticTensorProduct hτ⟩

end IsKPInducedProduct

end Product

end Langlands.KazhdanPatterson

