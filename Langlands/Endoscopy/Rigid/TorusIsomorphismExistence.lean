import Langlands.Endoscopy.Rigid.TorusIotaSurjective
import Langlands.Endoscopy.Rigid.TorusTateNakayama.FundamentalCocycle
import Langlands.Endoscopy.Rigid.TorusTateNakayama.LevelHoms
import Langlands.Endoscopy.Rigid.TateNakayamaStatement

/-!
# Existence of Kaletha's isomorphism `ι` for tori (Theorem 4.8)
-/

universe u

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit Transgression ProfiniteCohomology GaloisCohomology
open ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- For a local invariant `inv` and a canonical `u`-extension `W`, the maps `iotaMap` of a
section datum with the canonical class form a family `ι` with the properties of
`IsKalethaTorusFamily`. -/
theorem exists_isKalethaTorusFamily [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) {W : UExtension F K} (hW : W.IsCanonical inv) :
    ∃ iota : TorusFamily W, IsKalethaTorusFamily inv W iota := by
  have : CharZero F := charZero_of_isLocalInvariant hinv
  obtain ⟨D, hD⟩ := hW.exists_sectionDatum
  have hspl : ∀ j : Level F K, ∃ α : (K ≃ₐ[F] K) → LevelMaps j,
      IsLocallyConstant α ∧ D.IsLevelSplitting j α := by
    intro j
    obtain ⟨c, hc⟩ := exists_isFundamentalCocycle hinv j
    obtain ⟨α, hα, hαs, -⟩ := exists_isLevelSplitting_of_isFundamentalCocycle hinv D hD j hc
    exact ⟨α, hα, hαs⟩
  refine ⟨fun X hX => Equiv.ofBijective (iotaMap D hspl X hX)
    ⟨iotaMap_injective D hspl hinv hD hX
        (exists_eq_zsmul_of_cocharacterEval_eq_one hX.isTorus),
      iotaMap_surjective D hspl hinv hD hX (exists_cocharacter_of_levelU hX.isTorus)
        (exists_eq_zsmul_of_cocharacterEval_eq_one hX.isTorus_bar)⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX a b
    exact iotaMap_add D hspl hX a b
  · intro X X' hX hX' f fbar g hz hq y y' ybar hy hy'
    exact iotaMap_natural D hspl hX hX' f fbar g hz hq y y' ybar hy hy'
  · intro X hX hZ y lam hy i c hc hY
    exact iotaMap_tateNakayama D hspl hinv hD hX hZ y lam hy i c hc hY
  · intro X hX y ybar i hy hfix hnorm hrange zc hzc
    exact iotaMap_lifts D hspl hX y ybar i hy hfix hnorm hrange zc hzc

/-- Theorem 4.8 of Kaletha (2016): for the canonical extension there is a family of
isomorphisms `ι` with the properties of `IsKalethaTorusFamily`. -/
theorem torusIsomorphismExistence : TorusIsomorphismExistenceStatement.{u} := by
  intro F K _ _ _ _ inv hinv W hW
  exact exists_isKalethaTorusFamily hinv hW

end Langlands.Endoscopy.Rigid
