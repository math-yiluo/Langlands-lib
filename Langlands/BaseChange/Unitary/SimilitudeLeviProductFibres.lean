import Langlands.BaseChange.Unitary.SimilitudeLeviProductFactors
import Langlands.TraceFormula.PiTwistedOrbitalProduct

/-! # Ordinary and twisted fibres in similitude Levi product coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.GeneralLinear Langlands.Shimura Langlands.TraceFormula

open private scalarMatrixUnits scalarMatrixUnits_commute from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates
open private ambientOfBlocks ambientOfBlocks_injective matrixUnit_eq_ambientOfBlocks
  exists_ambientOfBlocks_iff blockSimilitudes_of_ambientOfBlocks from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductNorm
open private matrixUnitCoordinates from Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (B : BlockShape n)

private def leviProductEquivWithMiddle (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
    {H : Type*} [Group H] [TopologicalSpace H] (e : C.middleBlockSimilitudes B ≃ₜ* H) :
    C.standardLevi P ≃ₜ* (∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M) × H :=
  (C.leviProductEquiv B P hP hB).trans
    { toMulEquiv := (MulEquiv.refl _).prodCongr e.toMulEquiv
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }

/-- Product coordinates with the middle block realized as a smaller similitude group. -/
def leviProductEquivMiddle (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (i : MiddleBlock B) :
    C.standardLevi P ≃ₜ*
      (∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M) × (C.antidiagonalRank (B.size i.val)).G :=
  C.leviProductEquivWithMiddle B P hP hB (C.middleBlockEquivContinuous B i)

/-- Product coordinates with just the multiplier in the absence of a middle block. -/
def leviProductEquivMultiplier (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (h : IsEmpty (MiddleBlock B)) :
    C.standardLevi P ≃ₜ* (∀ j : LeadingBlock B, GeneralLinear (B.size j.val) C.M) × Sˣ :=
  C.leviProductEquivWithMiddle B P hP hB (C.middleBlockEquivMultiplierContinuous B h)

@[simp] theorem leviProductEquivMiddle_leading (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (i : MiddleBlock B)
    (x : C.standardLevi P) (j : LeadingBlock B) :
    (C.leviProductEquivMiddle B P hP hB i x).1 j = C.leviBlocks B P hP x j.val := rfl

@[simp] theorem leviProductEquivMiddle_middle (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (i : MiddleBlock B)
    (x : C.standardLevi P) :
    (C.leviProductEquivMiddle B P hP hB i x).2 = C.leviMiddleProjection B P hP hB i x := rfl

@[simp] theorem leviProductEquivMultiplier_leading (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (h : IsEmpty (MiddleBlock B))
    (x : C.standardLevi P) (j : LeadingBlock B) :
    (C.leviProductEquivMultiplier B P hP hB h x).1 j = C.leviBlocks B P hP x j.val := rfl

@[simp] theorem leviProductEquivMultiplier_multiplier (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (h : IsEmpty (MiddleBlock B))
    (x : C.standardLevi P) :
    (C.leviProductEquivMultiplier B P hP hB h x).2 = C.multiplier x.val := rfl

/-- Two Levi elements have the same multiplier and are conjugate by a
block-diagonal ambient matrix. -/
def IsLeviStablyConjugate (P : StandardLeviShape C.unitary) (x y : C.standardLevi P) : Prop :=
  C.multiplier x.val = C.multiplier y.val ∧
    ∃ h : C.H, (∀ w, MulEquiv.piUnits h w ∈ (P.blocks w).leviSubgroup (C.unitary.B w)) ∧
      MulAut.conj h (C.matrixUnit x.val) = C.matrixUnit y.val

private theorem isLeviStablyConjugate_iff_allBlocks (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (x y : C.standardLevi P) :
    C.IsLeviStablyConjugate P x y ↔
      C.multiplier x.val = C.multiplier y.val ∧
      ∀ i, IsConj (C.leviBlocks B P hP x i) (C.leviBlocks B P hP y i) := by
  classical
  let xs := C.leviBlocks B P hP x
  let ys := C.leviBlocks B P hP y
  have he (t : B.Levi C.M) :
      MulAut.conj (ambientOfBlocks C B t) (ambientOfBlocks C B xs) = ambientOfBlocks C B ys ↔
        ∀ i, MulAut.conj (t i) (xs i) = ys i := by
    simp only [MulAut.conj_apply, ← map_inv, ← map_mul, (ambientOfBlocks_injective C B).eq_iff]
    exact funext_iff
  unfold IsLeviStablyConjugate
  rw [matrixUnit_eq_ambientOfBlocks C B P hP x, matrixUnit_eq_ambientOfBlocks C B P hP y]
  apply and_congr_right'
  constructor
  · rintro ⟨g, hg, hgn⟩ i
    obtain ⟨t, rfl⟩ := (exists_ambientOfBlocks_iff C B g).mpr (by
      simpa only [hP] using hg)
    exact isConj_iff.mpr ⟨t i, (he t).mp hgn i⟩
  · intro h
    choose t ht using fun i => isConj_iff.mp (h i)
    refine ⟨ambientOfBlocks C B t, ?_, (he t).mpr ht⟩
    simpa only [hP] using
      (exists_ambientOfBlocks_iff C B (ambientOfBlocks C B t)).mp ⟨t, rfl⟩

private theorem isLeviStablyConjugate_iff_retainedBlocks (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (x y : C.standardLevi P) :
    C.IsLeviStablyConjugate P x y ↔
      C.multiplier x.val = C.multiplier y.val ∧
      (∀ i : LeadingBlock B, IsConj (C.leviBlocks B P hP x i.val) (C.leviBlocks B P hP y i.val)) ∧
      (∀ i : MiddleBlock B, IsConj (C.leviBlocks B P hP x i.val) (C.leviBlocks B P hP y i.val)) := by
  rw [C.isLeviStablyConjugate_iff_allBlocks B P hP]
  constructor
  · rintro ⟨hμ, h⟩
    exact ⟨hμ, fun i => h i.val, fun i => h i.val⟩
  · rintro ⟨hμ, hlead, hmid⟩
    refine ⟨hμ, fun i => ?_⟩
    rcases lt_trichotomy i i.rev with hi | hi | hi
    · exact hlead ⟨i, hi⟩
    · exact hmid ⟨i, hi⟩
    · let xs := C.leviBlocks B P hP x
      let ys := C.leviBlocks B P hP y
      let μ := C.multiplier y.val
      have hx : (xs, μ) ∈ C.blockSimilitudes B hB := by
        dsimp only [μ]
        rw [← hμ]
        exact blockSimilitudes_of_ambientOfBlocks C B hB (matrixUnit_eq_ambientOfBlocks C B P hP x)
      have hy : (ys, μ) ∈ C.blockSimilitudes B hB :=
        blockSimilitudes_of_ambientOfBlocks C B hB (matrixUnit_eq_ambientOfBlocks C B P hP y)
      have hrev : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
      obtain ⟨t, ht⟩ := isConj_iff.mp (hlead ⟨i.rev, hrev⟩)
      let T := C.inverseAdjointOppositeBlock B hB i
      let s := scalarMatrixUnits C (B.size i) μ
      have hxi : xs i = s * T (xs i.rev) := (C.mem_blockSimilitudes_iff B hB (xs, μ)).mp hx i
      have hyi : ys i = s * T (ys i.rev) := (C.mem_blockSimilitudes_iff B hB (ys, μ)).mp hy i
      change t * xs i.rev * t⁻¹ = ys i.rev at ht
      refine isConj_iff.mpr ⟨T t, ?_⟩
      change T t * xs i * (T t)⁻¹ = ys i
      rw [hxi, hyi, ← ht]
      simp only [map_mul, map_inv, ← mul_assoc]
      exact congrArg (fun z => z * T (xs i.rev) * (T t)⁻¹)
        (scalarMatrixUnits_commute C (B.size i) μ (T t)).eq.symm

private theorem isStablyConjugate_middle_iff (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
    (x y : C.standardLevi P) (i : MiddleBlock B) :
    (C.antidiagonalRank (B.size i.val)).IsStablyConjugate
        (C.leviMiddleProjection B P hP hB i x) (C.leviMiddleProjection B P hP hB i y) ↔
      C.multiplier x.val = C.multiplier y.val ∧
      IsConj (C.leviBlocks B P hP x i.val) (C.leviBlocks B P hP y i.val) := by
  rw [IsStablyConjugate, C.multiplier_leviMiddleProjection, C.multiplier_leviMiddleProjection]
  apply and_congr Iff.rfl
  let D := C.antidiagonalRank (B.size i.val)
  let e := matrixUnitCoordinates D
  rw [isConj_iff]
  apply e.exists_congr
  intro t
  rw [← e.injective.eq_iff]
  change e (MulAut.conj t (D.matrixUnit (C.leviMiddleProjection B P hP hB i x))) =
    D.linearMatrix (C.leviMiddleProjection B P hP hB i y) ↔ _
  simp only [MulAut.conj_apply, map_mul, map_inv]
  change e t * (C.antidiagonalRank (B.size i.val)).linearMatrix
      (C.leviMiddleProjection B P hP hB i x) * (e t)⁻¹ =
    (C.antidiagonalRank (B.size i.val)).linearMatrix (C.leviMiddleProjection B P hP hB i y) ↔ _
  rw [C.linearMatrix_leviMiddleProjection, C.linearMatrix_leviMiddleProjection]
  rfl

/-- For a Levi with a middle block, the ordinary stable fibre is the
product of the leading conjugacy classes and the middle stable fibre. -/
theorem isLeviStablyConjugate_iff_productMiddle (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (x y : C.standardLevi P) (i : MiddleBlock B) :
    C.IsLeviStablyConjugate P x y ↔
      let e := C.leviProductEquivMiddle B P hP hB i
      (∀ j, IsConj ((e x).1 j) ((e y).1 j)) ∧
      (C.antidiagonalRank (B.size i.val)).IsStablyConjugate (e x).2 (e y).2 := by
  dsimp only
  change C.IsLeviStablyConjugate P x y ↔
    (∀ j : LeadingBlock B, IsConj (C.leviBlocks B P hP x j.val) (C.leviBlocks B P hP y j.val)) ∧
    (C.antidiagonalRank (B.size i.val)).IsStablyConjugate
      (C.leviMiddleProjection B P hP hB i x) (C.leviMiddleProjection B P hP hB i y)
  rw [C.isLeviStablyConjugate_iff_retainedBlocks B P hP hB, C.isStablyConjugate_middle_iff B P hP hB]
  constructor
  · rintro ⟨hμ, hlead, hmid⟩
    exact ⟨hlead, hμ, hmid i⟩
  · rintro ⟨hlead, hμ, hmid⟩
    refine ⟨hμ, hlead, fun j => ?_⟩
    obtain rfl : j = i := Subsingleton.elim _ _
    exact hmid

/-- Without a middle block, the ordinary stable fibre is the product of the
leading conjugacy classes and the singleton multiplier. -/
theorem isLeviStablyConjugate_iff_productMultiplier (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (x y : C.standardLevi P)
    (h : IsEmpty (MiddleBlock B)) :
    C.IsLeviStablyConjugate P x y ↔
      let e := C.leviProductEquivMultiplier B P hP hB h
      (∀ j, IsConj ((e x).1 j) ((e y).1 j)) ∧ (e x).2 = (e y).2 := by
  dsimp only
  change C.IsLeviStablyConjugate P x y ↔
    (∀ j : LeadingBlock B, IsConj (C.leviBlocks B P hP x j.val) (C.leviBlocks B P hP y j.val)) ∧
    C.multiplier x.val = C.multiplier y.val
  rw [C.isLeviStablyConjugate_iff_retainedBlocks B P hP hB]
  exact ⟨fun ⟨hμ, hlead, _⟩ => ⟨hlead, hμ⟩, fun ⟨hlead, hμ⟩ => ⟨hμ, hlead, h.elim⟩⟩

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) (B : BlockShape n)

/-- The product isomorphism carries the cyclic generator to the actions of
the leading blocks and the smaller similitude datum. -/
theorem leviProductEquivMiddle_leviAction (P : StandardLeviShape E.base.unitary)
    (hPL : ∀ w, (E.upperLeviShape P).blocks w = B) (hB : B.reverse = B)
    (i : SimilitudeModel.MiddleBlock B) [NeZero (B.size i.val)]
    (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    let e := E.upper.leviProductEquivMiddle B (E.upperLeviShape P) hPL hB i
    let θ := piTwist (fun j : SimilitudeModel.LeadingBlock B =>
      (E.linearBlockAction (B.size j.val)).toMonoidHom)
    e (E.leviAction P δ) =
      θ.prodMap (E.antidiagonalRank (B.size i.val)).action.toMonoidHom (e δ) := by
  dsimp only
  apply Prod.ext
  · funext j
    exact E.leviBlocks_leviAction B P hPL δ j.val
  · exact E.leviMiddleProjection_leviAction B P hPL hB i δ

/-- With no middle block the cyclic action on the last factor is the
generator on multiplier units. -/
theorem leviProductEquivMultiplier_leviAction (P : StandardLeviShape E.base.unitary)
    (hPL : ∀ w, (E.upperLeviShape P).blocks w = B) (hB : B.reverse = B)
    (h : IsEmpty (SimilitudeModel.MiddleBlock B)) (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    let e := E.upper.leviProductEquivMultiplier B (E.upperLeviShape P) hPL hB h
    let θ := piTwist (fun j : SimilitudeModel.LeadingBlock B =>
      (E.linearBlockAction (B.size j.val)).toMonoidHom)
    e (E.leviAction P δ) =
      θ.prodMap (Units.map E.generator.toRingHom.toMonoidHom) (e δ) := by
  dsimp only
  apply Prod.ext
  · funext j
    exact E.leviBlocks_leviAction B P hPL δ j.val
  · exact E.leviProductMultiplier_leviAction B P hPL hB h δ

/-- The twisted fibre in product coordinates consists of the leading norm
fibres and the norm fibre of the smaller similitude datum. -/
theorem isLeviNormOf_iff_productMiddle (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (hB : B.reverse = B) (γ : E.base.standardLevi P)
    (δ : E.upper.standardLevi (E.upperLeviShape P)) (i : SimilitudeModel.MiddleBlock B)
    [NeZero (B.size i.val)] :
    E.IsLeviNormOf P γ δ ↔
      let x := E.base.leviProductEquivMiddle B P hP hB i γ
      let y := E.upper.leviProductEquivMiddle B (E.upperLeviShape P) hPL hB i δ
      (∀ j : SimilitudeModel.LeadingBlock B,
        IsConj (E.linearBlockExtend (B.size j.val) (x.1 j))
          (orderedNorm (E.linearBlockAction (B.size j.val)) E.degree (y.1 j))) ∧
      (E.antidiagonalRank (B.size i.val)).IsNormOf x.2 y.2 := by
  dsimp only
  simp only [isConj_iff]
  exact E.isLeviNormOf_iff_leading_middle B P hP hPL hB γ δ i

/-- In the absence of a middle block the last twisted fibre is the fibre
of the determinant norm on the multiplier units. -/
theorem isLeviNormOf_iff_productMultiplier (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (hB : B.reverse = B) (γ : E.base.standardLevi P)
    (δ : E.upper.standardLevi (E.upperLeviShape P)) (h : IsEmpty (SimilitudeModel.MiddleBlock B)) :
    E.IsLeviNormOf P γ δ ↔
      let x := E.base.leviProductEquivMultiplier B P hP hB h γ
      let y := E.upper.leviProductEquivMultiplier B (E.upperLeviShape P) hPL hB h δ
      (∀ j : SimilitudeModel.LeadingBlock B,
        IsConj (E.linearBlockExtend (B.size j.val) (x.1 j))
          (orderedNorm (E.linearBlockAction (B.size j.val)) E.degree (y.1 j))) ∧
      x.2 = E.scalarNorm y.2 := by
  dsimp only
  simp only [isConj_iff]
  exact E.isLeviNormOf_iff_leading_multiplier B P hP hPL hB h γ δ

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
