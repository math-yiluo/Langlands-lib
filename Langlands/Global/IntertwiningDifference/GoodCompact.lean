import Langlands.Global.AdelicCompatibleIwasawaCompact
import Langlands.Global.InfiniteAdelicMaximalCompactConjugacy
import Langlands.Global.AdelicEisensteinRootHyperplaneCompactReduction
import Langlands.Global.AdelicGroupProduct
import Langlands.Global.InfinitePlaceLeviIwasawaProof
import Langlands.Global.IntegralIwasawaFamilyReduction
import Langlands.GroupScheme.IntegralModel.MaximalCompact
import Langlands.Global.FinitePlaceIwasawaStatement

/-! # A maximal compact with Iwasawa coverage and a prescribed infinite projection -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.CompactIwasawa

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- The image in `G(𝔸_∞)` of a maximal compact subgroup of `G(𝔸)` under the infinite projection
is a maximal compact subgroup of `G(𝔸_∞)`. -/
theorem IsMaximalCompactSubgroup.isMaximalCompact_map_infinite
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsMaximalCompactSubgroup F G K) :
    IsMaximalCompact (K.map (infinite F G).toMonoidHom) := by
  refine ⟨?_, fun L hL hle => ?_⟩
  · rw [Subgroup.coe_map]
    exact hK.1.image (infinite F G).continuous
  · apply le_antisymm _ hle
    intro y hy
    let Kf := K.map (finite F G).toMonoidHom
    have hKf : IsCompact (Kf : Set (FiniteAdelicGroupPoints F G)) :=
      hK.1.image (finite F G).continuous
    let B := (L.prod Kf).comap (split F G).toMonoidHom
    have hB : IsCompact (B : Set (AdelicGroupPoints F G)) :=
      (split F G).toHomeomorph.isCompact_preimage.mpr (hL.prod hKf)
    have hKB : K ≤ B := fun g hg => ⟨hle ⟨g, hg, rfl⟩, ⟨g, hg, rfl⟩⟩
    have hBK := hK.2 B hB hKB
    have hmem : pair F G y 1 ∈ B := by
      change infinite F G (pair F G y 1) ∈ L ∧ finite F G (pair F G y 1) ∈ Kf
      rw [infinite_pair, finite_pair]
      exact ⟨hy, Kf.one_mem⟩
    rw [hBK] at hmem
    exact ⟨pair F G y 1, hmem, infinite_pair F G _ _⟩

variable [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
/-- Let `G` be connected reductive, `K` a maximal compact subgroup of `G(𝔸)` and `p₀ : P₀ → G` a
parabolic subgroup with rational Levi `l₀`. Given the finite-place Iwasawa input, there is a
maximal compact subgroup `L` with Iwasawa coverage for `P₀` (`P₀(𝔸) L = G(𝔸)`) and the same
infinite projection as `K`: assemble a maximal compact from local Iwasawa compacts and conjugate
it at the infinite places. Nothing is asserted about the intersections of `L` with Levi
subgroups. -/
theorem exists_iwasawaCompact_infinite_eq
    (hfin : FinitePlaceGroupPoints.ParabolicIwasawaStatement.{u}) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {P₀ M₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine P₀.X.left] (p₀ : P₀ ⟶ G) [IsClosedImmersion p₀.hom.hom.left]
    (hp₀ : IsParabolicSubgroup p₀) (l₀ : M₀ ⟶ P₀) (hl₀ : IsRationalLeviSubgroup l₀)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsMaximalCompactSubgroup F G K) :
    ∃ L : Subgroup (AdelicGroupPoints F G), IsMaximalCompactSubgroup F G L ∧
      IsIwasawaCompact p₀ L ∧
      K.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom := by
  obtain ⟨Kint, hKint⟩ := IntegralIwasawaFamily.existenceStatement_of_maximalCompact
    IntegralModel.maximalCompactStatement F G hG _ _ hp₀
  obtain ⟨Kloc, -, hK₀⟩ := AdelicSiegelFactors.exists_leviCompatible_parabolicIwasawaCompact F G
    P₀ p₀ M₀ l₀ (InfinitePlaceGroupPoints.leviCompatibleIwasawaStatement F G hG _ _ hp₀ _ _ hl₀)
    (hfin F G hG _ _ hp₀) Kint hKint
  set K₀ := CoordinateCompactAssembly.coordinateSubgroup
    (fun v => (atPlace F G v).toMonoidHom) Kloc with hK₀def
  have hmax₀ : IsMaximalCompactSubgroup F G K₀ := hK₀.1
  have hIw₀ : IsIwasawaCompact p₀ K₀ := hK₀.isIwasawaCompact
  obtain ⟨s, hs⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G
    (K₀.map (infinite F G).toMonoidHom) (K.map (infinite F G).toMonoidHom) hG
    hmax₀.isMaximalCompact_map_infinite hK.isMaximalCompact_map_infinite
  refine ⟨K₀.map (MulAut.conj (ofInfinite F G s)).toMonoidHom, hmax₀.map_conj _, ?_, ?_⟩
  · have h := hIw₀.conjInv (ofInfinite F G s)⁻¹
    rwa [inv_inv] at h
  · rw [map_infinite_map_conj_ofInfinite, hs]

end Langlands.Global.AdelicGroupPoints
