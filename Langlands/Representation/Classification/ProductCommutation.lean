import Langlands.Representation.Classification.LeftReducedHomVanishing
import Langlands.Representation.Classification.MoeglinWaldspurgerHeadMoves
import Langlands.Representation.Classification.MoeglinWaldspurgerProductMoves
import Langlands.Representation.Classification.TadicBlockRing
import Langlands.Representation.Classification.SegmentProductOrderedAssembly

/-!
# Commuting a factor past a normalized product

Normalized products of arbitrary block shapes are written as binary products up to rank
transport, and a representation `Z` that commutes (up to rank transport) with every block
of a normalized product commutes with the whole product.
-/

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory

namespace Langlands.Classification.ProductCommutation

open GeneralLinear PadicField.TopologicalData MoeglinWaldspurger.Derivation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Shapes

/-- A one-block product is its block, up to rank transport. -/
theorem castIso_product_single {n : ℕ} (B : BlockShape n) (hB : B.length = 1)
    (V : letI := T.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (i : Fin B.length) :
    CastIso T (letI := T.topology; (T.normalizedProductInductionFunctor B).obj V) (V i) := by
  let := T.topology
  let E := (T.singleBlockNormalizedProductEquiv B hB (fun j => (V j).representation)
    (fun j => (V j).isSmooth) i).trans
      (SegmentProductOrderedAssembly.rankCastEquiv T (B.singleBlock_size hB i) (V i))
  exact (castIso_of_iso (SmoothRep.mkIso E)).trans
    (castIso_generalLinearRankCast (B.singleBlock_size hB i) (V i)).symm

/-- A product of at least two blocks is the binary product of its first block and the
product of the others, up to rank transport. -/
theorem castIso_product_head {n k : ℕ} (B : BlockShape n) (h : B.length = k + 2)
    (V : letI := T.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier)) :
    CastIso T (letI := T.topology; (T.normalizedProductInductionFunctor B).obj V)
      (letI := T.topology;
        (T.binaryNormalizedProductFunctor (B.headRank h) (B.tailRank h)).obj
          (V (B.headIndex h), (T.normalizedProductInductionFunctor (B.tailShape h)).obj
            (fun j => V (B.tailIndex h j)))) := by
  let := T.topology
  obtain ⟨e⟩ := TadicBlockRing.nonempty_iso_binary F T B h V
  exact (castIso_of_iso e).trans (castIso_generalLinearRankCast _ _).symm

/-- A product of exactly two blocks is their binary product, up to rank transport. -/
theorem castIso_product_two {n : ℕ} (B : BlockShape n) (h : B.length = 0 + 2)
    (V : letI := T.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier)) :
    CastIso T (letI := T.topology; (T.normalizedProductInductionFunctor B).obj V)
      (letI := T.topology;
        (T.binaryNormalizedProductFunctor (B.size (B.headIndex h))
          (B.size (B.tailIndex h 0))).obj (V (B.headIndex h), V (B.tailIndex h 0))) := by
  let := T.topology
  refine (castIso_product_head T B h V).trans ((CastIso.refl _).binary ?_)
  exact castIso_product_single T (B.tailShape h) rfl _ (0 : Fin (0 + 1))

/-- A product of exactly three blocks is the right-nested binary product of its blocks, up
to rank transport. -/
theorem castIso_product_three {n : ℕ} (B : BlockShape n) (h : B.length = 1 + 2)
    (V : letI := T.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier)) :
    CastIso T (letI := T.topology; (T.normalizedProductInductionFunctor B).obj V)
      (letI := T.topology;
        (T.binaryNormalizedProductFunctor (B.size (B.headIndex h))
          (B.size (B.tailIndex h 0) + B.size (B.tailIndex h 1))).obj (V (B.headIndex h),
          (T.binaryNormalizedProductFunctor (B.size (B.tailIndex h 0))
            (B.size (B.tailIndex h 1))).obj (V (B.tailIndex h 0), V (B.tailIndex h 1)))) := by
  let := T.topology
  refine (castIso_product_head T B h V).trans ((CastIso.refl _).binary ?_)
  exact castIso_product_two T (B.tailShape h) rfl _

/-- Twisting commutes with the literal rank transport. -/
theorem castIso_twist_cast {r s : ℕ} (h : r = s)
    (A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (z : ℂ) :
    CastIso T (letI := T.topology;
        A.twist (T.determinantComplexPower r z) (T.isOpen_ker_determinantComplexPower r z))
      (letI := T.topology;
        (h ▸ A).twist (T.determinantComplexPower s z)
          (T.isOpen_ker_determinantComplexPower s z)) := by
  subst h
  exact CastIso.refl _

/-- Twisting commutes with the literal rank transport, for equal parameters. -/
theorem castIso_twist_cast' {r s : ℕ} (h : r = s)
    (A : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (z z' : ℂ) (hz : z = z') :
    CastIso T (letI := T.topology;
        A.twist (T.determinantComplexPower r z) (T.isOpen_ker_determinantComplexPower r z))
      (letI := T.topology;
        (h ▸ A).twist (T.determinantComplexPower s z')
          (T.isOpen_ker_determinantComplexPower s z')) := by
  subst h hz
  exact CastIso.refl _

end Shapes

section Commutation

/-- `Z` commutes with `R`: `Z × R ≅ R × Z` up to rank transport. -/
def Commutes {z r : ℕ}
    (Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear z F.Carrier))
    (R : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)) :
    Prop :=
  CastIso T (letI := T.topology; (T.binaryNormalizedProductFunctor z r).obj (Z, R))
    (letI := T.topology; (T.binaryNormalizedProductFunctor r z).obj (R, Z))

variable {T}

theorem Commutes.of_castIso {z r r' : ℕ}
    {Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear z F.Carrier)}
    {R : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)}
    {R' : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r' F.Carrier)}
    (hZ : Commutes T Z R) (h : CastIso T R R') : Commutes T Z R' :=
  (((CastIso.refl Z).binary h).symm.trans hZ).trans (h.binary (CastIso.refl Z))

/-- A factor commuting with both factors of a binary product commutes with the product. -/
theorem Commutes.binary {z r₁ r₂ : ℕ} (hz : 0 < z) (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    {Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear z F.Carrier)}
    {R₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r₁ F.Carrier)}
    {R₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r₂ F.Carrier)}
    (c₁ : Commutes T Z R₁) (c₂ : Commutes T Z R₂) :
    Commutes T Z (letI := T.topology; (T.binaryNormalizedProductFunctor r₁ r₂).obj (R₁, R₂)) := by
  let := T.topology
  have a1 := (castIso_assoc hz h₁ h₂ Z R₁ R₂).symm
  have a2 := CastIso.binary c₁ (CastIso.refl R₂)
  have a3 := castIso_assoc h₁ hz h₂ R₁ Z R₂
  have a4 := CastIso.binary (CastIso.refl R₁) c₂
  have a5 := (castIso_assoc h₁ h₂ hz R₁ R₂ Z).symm
  exact (((a1.trans a2).trans a3).trans a4).trans a5

/-- A factor commuting with every block of a normalized product commutes with the product. -/
theorem Commutes.product {z : ℕ} (hz : 0 < z)
    {Z : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear z F.Carrier)} :
    ∀ (k : ℕ) {n : ℕ} (B : BlockShape n) (_ : B.length = k + 1)
      (V : letI := T.topology
        ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier)),
      (∀ i, Commutes T Z (V i)) →
      Commutes T Z (letI := T.topology; (T.normalizedProductInductionFunctor B).obj V)
  | 0, n, B, hB, V, hV =>
    (hV ⟨0, by omega⟩).of_castIso (castIso_product_single T B hB V ⟨0, by omega⟩).symm
  | k + 1, n, B, hB, V, hV => by
    let := T.topology
    have ih := Commutes.product hz k (B.tailShape hB) rfl (fun j => V (B.tailIndex hB j))
      (fun j => hV _)
    exact (Commutes.binary hz (B.headRank_pos hB) (B.tailRank_pos hB) (hV _) ih).of_castIso
      (castIso_product_head T B hB V).symm

end Commutation

end Langlands.Classification.ProductCommutation
