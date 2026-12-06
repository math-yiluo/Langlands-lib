import Langlands.BaseChange.SatakeTwoBlockSection
import Langlands.BaseChange.TwistedVanDijk.Groups

/-! # The normalized spherical section on a block parabolic -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric NestedInductionProof
open RankinSelberg Unramified TwistedVanDijk
open scoped NNReal

universe u

private theorem flatten_singleton_refinement {n : ℕ} (B : BlockShape n) :
    B.flatten (fun i => BlockShape.singletons (B.size i)) = BlockShape.singletons n := by
  let S : BlockRefinement B := fun i => BlockShape.singletons (B.size i)
  have hlength : (B.flatten S).length = n := B.sum_eq
  have hsize (i : Fin (B.flatten S).length) : (B.flatten S).size i = 1 := rfl
  generalize B.flatten S = C at hlength hsize ⊢
  rcases C with ⟨len, size, positive, sum_eq⟩
  dsimp only at hlength hsize
  subst len
  have he : size = fun _ => 1 := funext hsize
  subst size
  rfl

private theorem parabolicHalfModulus_cast {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {n : ℕ} {B C : BlockShape n} (h : B = C) (g : B.parabolic F.Carrier)
    (hg : g.val ∈ C.parabolic F.Carrier) :
    F.canonicalTopologicalData.parabolicHalfModulus B g =
      F.canonicalTopologicalData.parabolicHalfModulus C ⟨g.val, hg⟩ := by
  subst C
  rfl

private theorem determinant_singleton_projection {R : Type u} [CommRing R] {n : ℕ}
    (g : (BlockShape.singletons n).parabolic R) (j : Fin n) :
    (GeneralLinear.determinant ((BlockShape.singletons n).leviProjection R g j) : R) =
      g.val j j := by
  change ((BlockShape.singletons n).leviProjection R g j).val.det = _
  rw [Matrix.det_fin_one, BlockShape.leviProjection_apply, BlockShape.singletons_index]

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {k t : ℕ} {m : Fin k → ℕ} (h : ∑ i, (m i + 1) = t + 1)

local notation "B" => succBlockShape m h
local notation "T" => PadicField.canonicalTopologicalData F

set_option maxHeartbeats 1300000 in
private theorem sphericalSection_of_upperBlocks (z : Fin (t + 1) → ℂˣ)
    (L : (B).Levi F.Carrier) (U : (B).unipotentSubgroup F.Carrier)
    (hL : ∀ i, (L i).val.IsUpperTriangular) :
    sphericalPrincipalSeriesSection F z (parabolicProduct B (L, U)).val =
      ((T).leviHalfModulus B L : ℂ) *
        ∏ i : Fin k, sphericalPrincipalSeriesSection F (fun a => z ((B).index i a)) (L i) := by
  let S : BlockRefinement B := fun i => BlockShape.singletons ((B).size i)
  let g := parabolicProduct B (L, U)
  have hProj : (B).leviProjection F.Carrier g = L := leviProjection_parabolicProduct B (L, U)
  have hRef : L ∈ refinedParabolic F.Carrier B S :=
    (mem_refinedParabolic F.Carrier B S L).mpr fun i =>
      (BlockShape.singletons ((B).size i)).mem_parabolic_of_isUpperTriangular (L i) (hL i)
  let bR : refinedParabolic F.Carrier B S := ⟨L, hRef⟩
  have hPrMem : (B).leviProjection F.Carrier g ∈ refinedParabolic F.Carrier B S :=
    hProj.symm ▸ hRef
  have hFlat : g.val ∈ ((B).flatten S).parabolic F.Carrier := by
    rw [← composedParabolic_flatten F.Carrier B S]
    exact (Parabolic.mem_leviPreimage_iff _ _ _ _).mpr ⟨g.property, hPrMem⟩
  have he : (B).flatten S = borelShape t := flatten_singleton_refinement B
  let bFlat : ((B).flatten S).parabolic F.Carrier := ⟨g.val, hFlat⟩
  let bBor : (borelShape t).parabolic F.Carrier := ⟨g.val, he ▸ hFlat⟩
  let bBlock (i : Fin k) : (borelShape (m i)).parabolic F.Carrier :=
    refinedParabolicEval F.Carrier B S i bR
  let d := ((B).flatten S).leviProjection F.Carrier bFlat
  have hProjFlat : flattenedLeviEquiv F.Carrier B S d =
      refinedLeviProjection F.Carrier B S bR := by
    have hp := flattenedLeviEquiv_leviProjection F.Carrier B S g.val hFlat g.property hPrMem
    have hPoint : (⟨(B).leviProjection F.Carrier g, hPrMem⟩ : refinedParabolic F.Carrier B S) =
        bR := Subtype.ext hProj
    rwa [hPoint] at hp
  have hMod := DFunLike.congr_fun ((T).composedLeviModulus_flattened B S) d
  have hHalf := congrArg
    (Jacquet.complexCharacter (Jacquet.positiveHalfCharacter (MonoidHom.id (ℝ≥0ˣ)))) hMod
  change (T).composedLeviHalfModulus B S (flattenedLeviEquiv F.Carrier B S d) =
    (T).parabolicHalfModulus ((B).flatten S) bFlat at hHalf
  have hFactor : (T).parabolicHalfModulus (borelShape t) bBor =
      (T).leviHalfModulus B L * ∏ i : Fin k, (T).parabolicHalfModulus (borelShape (m i)) (bBlock i) := by
    rw [← parabolicHalfModulus_cast F he bFlat bBor.property, ← hHalf, hProjFlat,
      (T).composedLeviHalfModulus_eq, MonoidHom.mul_apply, (T).refinedOuterHalfModulus_projection]
    exact congrArg ((T).leviHalfModulus B L * ·) ((T).refinedParabolicHalfModulus_eq_prod B S bR)
  let χ (j : Fin (t + 1)) : ℂ := character F (z j)
    (GeneralLinear.determinant ((borelShape t).leviProjection F.Carrier bBor j))
  let χBlock (i : Fin k) (a : Fin (m i + 1)) : ℂ := character F (z ((B).index i a))
    (GeneralLinear.determinant ((borelShape (m i)).leviProjection F.Carrier (bBlock i) a))
  have hχ (i : Fin k) (a : Fin (m i + 1)) : χ ((B).index i a) = χBlock i a := by
    apply congrArg (fun q : F.Carrierˣ => (character F (z ((B).index i a)) q : ℂ))
    apply Units.ext
    exact (determinant_singleton_projection bBor ((B).index i a)).trans
      ((BlockShape.leviProjection_apply B F.Carrier g i a a).symm.trans
        ((congrArg (fun Q : (B).Levi F.Carrier => Q i a a) hProj).trans
          (determinant_singleton_projection (bBlock i) a).symm))
  have hProd : ∏ j, χ j = ∏ i, ∏ a, χBlock i a := by
    rw [← Fintype.prod_sigma']
    exact (Fintype.prod_equiv (B).indexEquiv _ _ (fun q => (hχ q.1 q.2).symm)).symm
  change sphericalPrincipalSeriesSection F z bBor.val = _
  rw [sphericalPrincipalSeriesSection_borel F z bBor, hFactor, Units.val_mul, Units.coe_prod]
  change (((T).leviHalfModulus B L : ℂ) * ∏ i : Fin k,
      ((T).parabolicHalfModulus (borelShape (m i)) (bBlock i) : ℂ)) * (∏ j, χ j) = _
  rw [hProd, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (sphericalPrincipalSeriesSection_borel F (fun a => z ((B).index i a)) (bBlock i)).symm

/-- In standard block coordinates the normalized spherical principal series section equals
the product of the sections on the blocks times the parabolic half modulus. -/
def SatakeBlockSectionStatement (z : Fin (t + 1) → ℂˣ) : Prop :=
  ∀ (L : (B).Levi F.Carrier) (U : (B).unipotentSubgroup F.Carrier),
    sphericalPrincipalSeriesSection F z (parabolicProduct B (L, U)).val =
      ((T).leviHalfModulus B L : ℂ) *
        ∏ i : Fin k, sphericalPrincipalSeriesSection F (fun a => z ((B).index i a)) (L i)

set_option maxHeartbeats 1100000 in
theorem satakeBlockSection (z : Fin (t + 1) → ℂˣ) : SatakeBlockSectionStatement F h z := by
  intro L U
  have hdec (i : Fin k) : ∃ (b : GeneralLinear (m i + 1) F.Carrier),
      b.val.IsUpperTriangular ∧ ∃ q ∈ sphericalOpenSubgroup F (m i), L i = b * q :=
    Iwasawa.exists_upperTriangular_mul (ValuativeRel.valuation F.Carrier) (L i)
  choose b hb q hq hL using hdec
  have hL' : L = b * q := funext hL
  let U' : (B).unipotentSubgroup F.Carrier :=
    ⟨(B).leviEmbedding F.Carrier q * U.val * ((B).leviEmbedding F.Carrier q)⁻¹, by
      simpa only [map_inv, inv_inv] using leviEmbedding_conj_mem_unipotentSubgroup B q⁻¹ U.property⟩
  have hg : (parabolicProduct B (L, U)).val =
      (parabolicProduct B (b, U')).val * (B).leviEmbedding F.Carrier q := by
    simp only [coe_parabolicProduct, hL', map_mul, U']
    group
  have hK : (B).leviEmbedding F.Carrier q ∈ sphericalOpenSubgroup F t := by
    change (B).leviEmbedding F.Carrier q ∈ Conductor.integralSubgroup _ t
    apply (Conductor.mem_integralSubgroup _ t _).mpr
    apply (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp
    refine (leviEmbedding_mem_integralGL_iff B q).mpr fun i => ?_
    exact (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      ((Conductor.mem_integralSubgroup _ (m i) (q i)).mp (hq i))
  have hδ : (T).leviHalfModulus B q = 1 := by
    apply ((T).leviHalfModulus_eq_one B q).mpr
    rw [(T).leviModulus_apply]
    simp only [determinantNorm_eq_one_of_mem_spherical F (hq _), one_pow, div_one,
      Finset.prod_const_one]
  rw [hg, sphericalPrincipalSeriesSection_rightInvariant F z _
    ⟨(B).leviEmbedding F.Carrier q, hK⟩, sphericalSection_of_upperBlocks F h z b U' hb]
  congr 1
  · rw [hL', map_mul, hδ, mul_one]
  · apply Finset.prod_congr rfl
    intro i _
    rw [hL i]
    exact (sphericalPrincipalSeriesSection_rightInvariant F (fun a => z ((B).index i a))
      (b i) ⟨q i, hq i⟩).symm

end Langlands.BaseChange
