import Langlands.Covering.KazhdanPatterson.KPProductAssociativityStatement
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence

/-! # A product with one factor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open GaloisCohomology (UnitsModPow mem_unitsPow)

attribute [local instance] trivialCoefficientAction

universe u

section Induction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction inside the entire covered standard Levi is the original object. -/
def kpLeviInduction_identityIso (J : Finset (Fin (r - 1)))
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J)) :
    letI := D.topology
    (kpLeviInduction σ D hn (Finset.Subset.rfl : J ⊆ J)).obj X ≅ X := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact Aubert.General.leviFullInductionIso (kpStandardLevi_isClosed σ D hn J)
    (kpStandardLevi_mono σ (Finset.Subset.rfl : J ⊆ J))
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.Subset.rfl : J ⊆ J))
    (kpStandardUnipotent_isClosed σ D hn J) rfl X ≪≫
      Aubert.General.conjugationFunctorOneIso _ X

end Induction

section OneBlock

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ} (hs : 0 < s)
  (κ₀ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : LocalSplitData (projection (κ₀.pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option quotPrecheck false
local notation "σ" => κ₀.pointwiseMul (determinantTwist H c)
local notation "B₁" => oneBlock s hs

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- On the one-block shape the block Levi cocycle is the cocycle of the cover, read through the
Levi embedding. -/
theorem blockLeviCocycle_oneBlock_apply (g h : (B₁).Levi F) :
    blockLeviCocycle B₁ (fun _ => κ₀) H c (g, h) =
      (σ) ((B₁).leviEmbedding F g, (B₁).leviEmbedding F h) := by
  rw [Langlands.Classification.QuotientHom.oneBlock_leviEmbedding,
    Langlands.Classification.QuotientHom.oneBlock_leviEmbedding]
  change (∏ i : Fin (B₁).length, κ₀ (g i, h i)) *
      torusPairing H c (blockDeterminants B₁ g) (blockDeterminants B₁ h) =
    κ₀ (g ⟨0, Nat.one_pos⟩, h ⟨0, Nat.one_pos⟩) *
      H (GeneralLinear.determinant (g ⟨0, Nat.one_pos⟩))
        (GeneralLinear.determinant (h ⟨0, Nat.one_pos⟩)) ^ c
  have hprod : ∀ {M : Type u} [CommMonoid M] (f : Fin (B₁).length → M),
      ∏ i, f i = f ⟨0, Nat.one_pos⟩ := fun f => Fin.prod_univ_one f
  have hfilter : (Finset.univ : Finset (Fin (B₁).length × Fin (B₁).length)).filter
      (fun ij => ij.1 < ij.2) = ∅ := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_lt]
    exact le_of_eq (Subsingleton.elim (α := Fin 1) _ _)
  congr 1
  · exact hprod (M := rootsOfUnity n F) (fun i => κ₀ (g i, h i))
  · rw [torusPairing_apply, hfilter, Finset.prod_empty, one_mul, hprod, hprod]
    rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The comparison of the one-block Levi cocycle with the cover with trivial cochain. -/
def oneBlockTrivialMapData :
    NormalizedTwoCocycle.MapData (blockLeviCocycle B₁ (fun _ => κ₀) H c) (σ)
      (MonoidHom.id (rootsOfUnity n F)) ((B₁).leviEmbedding F) where
  cochain := fun _ => 1
  equivariant := fun _ _ => rfl
  compatible := fun g h => by
    change blockLeviCocycle B₁ (fun _ => κ₀) H c (g, h) * 1 =
      1 * 1 * (σ) ((B₁).leviEmbedding F g, (B₁).leviEmbedding F h)
    rw [blockLeviCocycle_oneBlock_apply, mul_one, one_mul, one_mul]

local notation "e₁" => kpShapeLeviEquiv σ D Finset.univ (kpRootShape_univ_eq_oneBlockShape s hs)

/-- Normalized induction along the one-block shape of the Jacquet module along that shape is
the original representation. -/
def oneBlockInductionJacquetIso (π : letI := D.topology; GenuineSmoothRep.{u, u, u} (inl σ) ε) :
    (kpNormalizedInduction σ D hn ε B₁).obj ((kpNormalizedJacquet σ D hn ε B₁).obj π) ≅ π := by
  letI : TopologicalSpace (σ).Extension := D.topology
  let W := kpWholeLeviEquiv σ D
  let J := (kpNormalizedJacquet σ D hn ε B₁).obj π
  let I := (kpNormalizedInduction σ D hn ε B₁).obj J
  let a := kpNormalizedInductionShapeIso σ D hn ε Finset.univ
    (kpRootShape_univ_eq_oneBlockShape s hs) J
  let b := kpLeviInduction_identityIso σ D hn Finset.univ (SmoothRep.pullback e₁ J.obj)
  let c' := (SmoothRep.pullbackFunctor e₁).mapIso (oneBlockJacquetIso hs κ₀ hn H c D ε π)
  let d := SmoothRep.pullbackSymmIso (e₁).symm (SmoothRep.pullback W π.obj)
  let k : SmoothRep.pullback W I.obj ≅ SmoothRep.pullback W π.obj := a ≪≫ b ≪≫ c' ≪≫ d
  exact ObjectProperty.isoMk _ ((SmoothRep.pullbackSymmIso W I.obj).symm ≪≫
    (SmoothRep.pullbackFunctor W.symm).mapIso k ≪≫ SmoothRep.pullbackSymmIso W π.obj)

end OneBlock

section HilbertSymbol

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
private theorem hilbertSymbol_choice_skew (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have h : KTheory.hilbertNormResiduePairing hζ b a =
      (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with rfl | rfl
  · exact h
  · exact congrArg Inv.inv h

include hH in
private theorem hilbertSymbol_choice_radical (a : Fˣ) :
    (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a := by
  let symbol := KTheory.hilbertNormResiduePairing hζ
  let q := KTheory.pairingOnUnitPowerQuotient n symbol
  have hp : Function.Injective q := (KTheory.hilbertNormResidue_localLaws hζ).2.1
  have radical : (∀ b, symbol a b = 1) ↔ ∃ z, z ^ n = a := by
    constructor
    · intro ha
      have h : q (a : UnitsModPow F n) = q 1 := by
        apply MonoidHom.ext
        intro b
        induction b using QuotientGroup.induction_on with
        | H b =>
          simp only [map_one, MonoidHom.one_apply]
          exact ha b
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff _).mp (hp h))
    · rintro ⟨z, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply]
      exact Subtype.ext (symbol z b).property
  rcases hH with rfl | rfl
  · exact radical
  · simpa only [symbol, MonoidHom.inv_apply, inv_eq_one] using radical

end HilbertSymbol

set_option maxHeartbeats 1000000 in
/-- Kaplan, Lapid and Zou, Remark 4.9 with the character equal to the central character, for
the one-block shape. -/
theorem kpOneBlockProduct : KPOneBlockProductStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε m hm π hπ ω hω μ τ hτ
  let : TopologicalSpace (G m).Extension := (D m).topology
  have hskew := hilbertSymbol_choice_skew hζ H hH
  have hrad := hilbertSymbol_choice_radical hζ H hH
  have hskew' (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [hskew a b, inv_inv, inv_mul_cancel]
  have hdiag (s : ℕ) (t v : Fin s → Fˣ) :
      (G s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
    have hg : steinbergKPCocycle (hc s) (ψ s) n hn hA H c = G s :=
      steinbergKPCocycle_eq_twist_zero (hc s) (ψ s) hn hA H c
    rw [← hg]
    exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
      (fun i x y => hψ s (TypeARoot.simple i) x y) hskew' t v
  let J := (kpNormalizedJacquet (G m) (D m) hn ε (oneBlock m hm)).obj π
  have hJ₁ : IsGenuineMetaplecticTensorProduct (oneBlock m hm) n (G m) hn (D m) ε
      (fun i => K ((oneBlock m hm).size i)) H c (oneBlockTrivialMapData hm (K m) H c) hA
      (fun i => D ((oneBlock m hm).size i)) Nat.one_pos (fun _ => π) ω J :=
    isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape K hn H c ε D hA hm (oneBlock m hm) rfl
      (oneBlockTrivialMapData hm (K m) H c) (fun _ => rfl) Nat.one_pos (fun _ => π) π HEq.rfl
      hπ ω hω
  have hJ := (isGenuineMetaplecticTensorProduct_iff_of_comparison (oneBlock m hm) n (G m) hn
    (D m) ε (fun i => K ((oneBlock m hm).size i)) H c (oneBlockTrivialMapData hm (K m) H c) μ hA
    (fun i => D ((oneBlock m hm).size i)) Nat.one_pos (fun _ => π) ω J).mp hJ₁
  obtain ⟨eJ⟩ := nonempty_iso_of_isGenuineMetaplecticTensorProduct (oneBlock m hm) n (G m) hn
    (D m) ε (fun i => K ((oneBlock m hm).size i)) H c μ hA (fun i => D ((oneBlock m hm).size i))
    Nat.one_pos (fun _ => π) hm (hdiag m) (fun i => hdiag ((oneBlock m hm).size i)) hskew hrad
    (fun _ => hπ) ω J τ hJ hτ
  exact ⟨(kpNormalizedInduction (G m) (D m) hn ε (oneBlock m hm)).mapIso eJ.symm ≪≫
    oneBlockInductionJacquetIso hm (K m) hn H c (D m) ε π⟩

end Langlands.KazhdanPatterson
