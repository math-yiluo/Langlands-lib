import Langlands.Endoscopy.Transfer.TwistedNormalization

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer TwistedTransferFactor
open scoped SimultaneousTransfer.PointInstances
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  (N : NormData α θ) {E : Auxiliary θ φ}

omit [CharZero F] in
private theorem twist_ne : N.twistRoot ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos N.nonzero)).ne'

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem extend_mul (b : N.Pairs E → ℂˣ) (c : ℂˣ) (δ : Regular φ) (x : rationalPoints G) :
    N.extend E (fun z => c * b z) δ x = (c : ℂ) * N.extend E b δ x := by
  classical
  unfold NormData.extend
  split
  · rfl
  · rw [mul_zero]

variable [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  (D : Source α) (S : Stable E) (R : RelativeTerms F (N.Pairs E)) (n : Convention)

private theorem realize (B : Bifactor F (N.Pairs E)) (hB : RelativeAgreement B R n)
    (b : N.Pairs E → ℂˣ) (hb : IsAbsolute R n b) (hl : FactorLaw N D S b) (e : ℂˣ) :
    ∃ A : Factors N D S, A.relative = B ∧
      (∀ x, N.twistRoot * (A.Δ x : ℂ) = (e : ℂ) * (b x : ℂ)) ∧
      rawFactor A = coefficient N E b e := by
  let c := e / Units.mk0 N.twistRoot (twist_ne N)
  have hc : N.twistRoot * (c : ℂ) = e := by
    change N.twistRoot * ((e : ℂ) / N.twistRoot) = (e : ℂ)
    exact mul_div_cancel₀ _ (twist_ne N)
  refine ⟨⟨B, fun z => c * b z, ?_, ?_⟩, rfl, ?_, ?_⟩
  · intro x y
    rw [← div_eq_mul_inv, mul_div_mul_left_eq_div, hb x y, hB x y]
  · intro δ ε z hz x p
    rw [extend_mul, extend_mul, hl δ ε z hz x p]
    ac_rfl
  · intro x
    change N.twistRoot * ((c : ℂ) * (b x : ℂ)) = _
    rw [← mul_assoc, hc]
  · funext δ p
    simp only [rawFactor, coefficient, extend_mul, ← mul_assoc, hc]

variable {N D S}

private theorem raw_mem (A : Factors N D S) (δ : Regular φ) (p : Regular α) :
    rawFactor A δ p ≠ 0 ↔ p.val ∈ N.locus E δ := by
  classical
  have h : deltaIV α E δ p ≠ 0 :=
    div_ne_zero (D.discriminant_ne_zero p) (E.discriminant_ne_zero δ)
  unfold rawFactor NormData.extend
  split
  · rename_i hp
    exact iff_of_true (mul_ne_zero (mul_ne_zero (twist_ne N) (Units.ne_zero _)) h) hp
  · rename_i hp
    simp [hp]

private theorem raw_ratio (A : Factors N D S) (x y : N.Pairs E) :
    rawFactor A x.val.1 (sourcePoint N E x) / rawFactor A y.val.1 (sourcePoint N E y) =
      ((A.relative.relative x y * (discriminant N E D.reductive D.finiteOrder x /
        discriminant N E D.reductive D.finiteOrder y) : ℂˣ) : ℂ) := by
  classical
  have ext (z : N.Pairs E) : N.extend E A.Δ z.val.1 z.val.2 = (A.Δ z : ℂ) := by
    rw [NormData.extend, dite_eq_left z.property]
  rw [rawFactor, rawFactor, ← A.ratio]
  simp only [sourcePoint, ext, Units.val_mul, Units.val_div_eq_div_val,
    Units.val_inv_eq_inv_val, discriminant, Units.val_mk0]
  rw [← div_mul_div_comm, mul_div_mul_left _ _ (twist_ne N), div_eq_mul_inv (A.Δ x : ℂ)]

private theorem raw_iff (A : Factors N D S) :
    IsRaw N E D.reductive D.finiteOrder R n (rawFactor A) ↔
      RelativeAgreement A.relative R n := by
  unfold IsRaw RelativeAgreement
  rw [and_iff_right (raw_mem A)]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [raw_ratio, RelativeTerms.rawRelative, Units.val_inj, mul_left_inj]

private theorem proportional (A : Factors N D S) (h : RelativeAgreement A.relative R n)
    (Δ : Regular φ → Regular α → ℂ) (hΔ : IsRaw N E D.reductive D.finiteOrder R n Δ) :
    ∃ c : ℂˣ, Δ = (c : ℂ) • rawFactor A := by
  classical
  have hA := (raw_iff R n A).mpr h
  have off (δ : Regular φ) (p : Regular α) (hp : p.val ∉ N.locus E δ) :
      Δ δ p = 0 ∧ rawFactor A δ p = 0 :=
    ⟨not_ne_iff.mp (mt (hΔ.1 δ p).mp hp), not_ne_iff.mp (mt (hA.1 δ p).mp hp)⟩
  by_cases hex : Nonempty (N.Pairs E)
  · obtain ⟨o⟩ := hex
    let q := sourcePoint N E o
    have ha : rawFactor A o.val.1 q ≠ 0 := (hA.1 _ _).mpr o.property
    have hb : Δ o.val.1 q ≠ 0 := (hΔ.1 _ _).mpr o.property
    refine ⟨Units.mk0 _ (div_ne_zero hb ha), ?_⟩
    funext δ p
    change Δ δ p = (Δ o.val.1 q / rawFactor A o.val.1 q) * rawFactor A δ p
    by_cases hp : p.val ∈ N.locus E δ
    · let x : N.Pairs E := ⟨(δ, p.val), hp⟩
      have ratio : Δ δ p / Δ o.val.1 q = rawFactor A δ p / rawFactor A o.val.1 q :=
        (hΔ.2 x o).trans (hA.2 x o).symm
      rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm (Δ o.val.1 q)]
      exact (div_eq_div_iff hb ha).mp ratio
    · rw [(off δ p hp).1, (off δ p hp).2, mul_zero]
  · refine ⟨1, ?_⟩
    funext δ p
    obtain ⟨h₁,h₂⟩ := off δ p (fun hp => hex ⟨⟨(δ, p.val), hp⟩⟩)
    simp [h₁,h₂]

omit [CharZero F] in
private theorem scale (A : Factors N D S) (c : ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ) :
    Matches A f g ↔ MatchesWith N D S ((c : ℂ) • rawFactor A) f ((c : ℂ) • g) := by
  unfold Matches MatchesWith
  refine and_congr_right fun _ => forall_congr' fun δ => and_congr_right fun _ =>
    forall_congr' fun U => forall_congr' fun T => ?_
  have left : stableOrbitalIntegral S δ.val T ((c : ℂ) • g) =
      (c : ℂ) * stableOrbitalIntegral S δ.val T g := by
    rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [auxiliaryOrbital, auxiliaryOrbital, map_smul]
    exact integral_const_mul _ _
  have right : transferSum D ((c : ℂ) • rawFactor A) δ.val U f =
      (c : ℂ) * transferSum D (rawFactor A) δ.val U f := by
    simp only [transferSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [left, right, mul_right_inj' c.ne_zero]

/-- Normalizing the joint factor and comparing matching for every raw scalar. -/
theorem twistedNormalization : TwistedNormalizationStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ _ _ _ _ _ α θ φ N D E S R n
  refine ⟨realize N D S R n, fun A => ⟨raw_iff R n A, ?_⟩⟩
  intro h Δ hΔ
  obtain ⟨c, rfl⟩ := proportional R n A h Δ hΔ
  refine ⟨⟨c, rfl, scale A c⟩, ?_⟩
  constructor
  · intro h f
    obtain ⟨g,hg⟩ := h f
    exact ⟨_, (scale A c f g).mp hg⟩
  · intro h f
    obtain ⟨g,hg⟩ := h f
    refine ⟨(c : ℂ)⁻¹ • g, (scale A c f _).mpr ?_⟩
    rwa [smul_inv_smul₀ c.ne_zero]

end Langlands.Endoscopy.Transfer
