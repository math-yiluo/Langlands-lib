import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMIndexStatement
import Langlands.Shimura.PEL.HarrisTaylorCMComplexDegreeProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameDegreeProof
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Batteries.Tactic.OpenPrivate

/-! # The two CM polarization determinants in integral coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AbelianVariety Langlands.PrimeLocalIntegers Langlands.Global
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct Matrix WithZero

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel

open private Langlands.Shimura.PEL.KottwitzPointCount.val_unit_nat from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualWittValuation
open private Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel.away_unit from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualCMPeriod

/-- Record both changes of variable and absorb the normalization sign
into the integral Gram matrix. -/
private theorem period_det {M Λ R : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup Λ]
    [Module ℤ Λ] [Fintype R] [DecidableEq R]
    (b : Module.Basis R ℚ M) (w : Module.Basis R ℤ Λ) (f : M ≃ₗ[ℚ] ℚ ⊗[ℤ] Λ)
    (E : LinearMap.BilinForm ℤ Λ) (ψ : LinearMap.BilinForm ℚ M) (q : ℚ)
    (hf : -((E.baseChange ℚ).comp f.toLinearMap f.toLinearMap) = q • ψ)
    {N : ℕ} (hdeg : (Matrix.of (fun i j => E (w i) (w j))).det.natAbs = N) :
    let G := Matrix.of (fun i j => ψ (b i) (b j))
    let D := LinearMap.toMatrix b (w.baseChange ℚ) f.toLinearMap
    D.det ≠ 0 ∧ ∃ z : ℤ, z.natAbs = N ∧ q ^ Fintype.card R * G.det = D.det * z * D.det := by
  intro G D
  have hD : LinearMap.toMatrix (w.baseChange ℚ) b f.symm.toLinearMap * D = 1 := by
    unfold D
    rw [← LinearMap.toMatrix_comp, show f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id by ext; simp,
      LinearMap.toMatrix_id]
  have hD' := congrArg Matrix.det hD
  rw [Matrix.det_mul, Matrix.det_one] at hD'
  refine ⟨right_ne_zero_of_mul_eq_one hD', ?_⟩
  let A := Matrix.of (fun i j => E (w i) (w j))
  refine ⟨(-A).det, ?_, ?_⟩
  · rw [Matrix.det_neg, Int.natAbs_mul, Int.natAbs_pow]
    simpa only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul] using hdeg
  have hA : LinearMap.BilinForm.toMatrix (w.baseChange ℚ) (E.baseChange ℚ) =
      (algebraMap ℤ ℚ).mapMatrix A := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul, one_mul,
      ← Algebra.algebraMap_eq_smul_one]
    rfl
  have hmat : q • G = Dᵀ * (algebraMap ℤ ℚ).mapMatrix (-A) * D := by
    have hg : G = LinearMap.BilinForm.toMatrix b ψ := by
      ext i j
      exact (LinearMap.BilinForm.toMatrix_apply b ψ i j).symm
    rw [hg]
    rw [← map_smul, ← hf, map_neg, LinearMap.BilinForm.toMatrix_comp (w.baseChange ℚ),
      hA, map_neg, Matrix.mul_neg, Matrix.neg_mul]
  have he := congrArg Matrix.det hmat
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    ← RingHom.map_det, algebraMap_int_eq] at he
  exact he

section Orders
variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "F" => FractionRing (WittVector p k)

private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

private theorem order_nat {n : ℕ} (hn : n ≠ 0) : wittOrder p k n = padicValNat p n := by
  obtain ⟨m, a, ha, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have ha' : a ≠ 0 := fun h => ha (h ▸ dvd_zero p)
  rw [padicValNat.mul (pow_ne_zero m hp.out.ne_zero) ha', padicValNat.pow,
    padicValNat_self, padicValNat.eq_zero_of_not_dvd ha, Nat.cast_mul, Nat.cast_pow,
    wittOrder, map_mul, map_pow, Langlands.Shimura.PEL.KottwitzPointCount.val_unit_nat p _ (wittValuation_p p k) a ha,
    wittValuation_p, mul_one, WithZero.log_pow, WithZero.log_exp]
  simp

private theorem order_int {z : ℤ} {N : ℕ} (hN : 0 < N) (hz : z.natAbs = N) :
    wittOrder p k z = padicValNat p N := by
  rw [← order_nat p k hN.ne']
  rcases Int.natAbs_eq z with he | he <;> rw [hz] at he
  · rw [he, Int.cast_natCast]
  · rw [he, Int.cast_neg, Int.cast_natCast, wittOrder, Valuation.map_neg]; rfl

private theorem compare_orders {R : Type} [Fintype R] [DecidableEq R]
    (G D : Matrix R R ℚ) (O : Matrix R R F) {N : ℕ} (hN : 0 < N) (q : ℚ) (hq : 0 < q)
    (hG : D.det ≠ 0 ∧ ∃ z : ℤ, z.natAbs = N ∧ q ^ Fintype.card R * G.det = D.det * z * D.det)
    (hO : ((q : F) • O).det ≠ 0 ∧ wittOrder p k ((q : F) • O).det = padicValNat p N) :
    G.det ≠ 0 ∧ O.det ≠ 0 ∧ wittOrder p k (algebraMap ℚ F G.det) =
      wittOrder p k O.det + 2 * wittOrder p k (algebraMap ℚ F D.det) := by
  obtain ⟨hd, z, hz, hdet⟩ := hG
  have hz' : z ≠ 0 := fun h => by simp [h] at hz; omega
  have hg := right_ne_zero_of_mul (hdet.symm ▸ mul_ne_zero (mul_ne_zero hd
    (Int.cast_ne_zero.mpr hz')) hd : q ^ Fintype.card R * G.det ≠ 0)
  rw [Matrix.det_smul] at hO
  have ho := right_ne_zero_of_mul hO.1
  refine ⟨hg, ho, ?_⟩
  have hq' := pow_ne_zero (Fintype.card R) (Rat.cast_ne_zero (α := F) |>.mpr hq.ne')
  have hd' : algebraMap ℚ F D.det ≠ 0 := (map_ne_zero _).mpr hd
  have he := congrArg (fun x : ℚ => wittOrder p k (algebraMap ℚ F x)) hdet
  rw [map_mul, map_pow, map_mul, map_mul, map_intCast, show algebraMap ℚ F q = (q : F) by simp,
    wittOrder_mul p k hq' ((map_ne_zero _).mpr hg),
    wittOrder_mul p k (mul_ne_zero hd' (Int.cast_ne_zero.mpr hz')) hd',
    wittOrder_mul p k hd' (Int.cast_ne_zero.mpr hz'), order_int p k hN hz,
    ← hO.2, wittOrder_mul p k hq' ho] at he
  omega

end Orders

/-- Evaluate the constant degree on a Witt basis after clearing the
same rational multiplier in every entry of the frame operator. -/
private theorem frame_order {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k]
    [CharP k p] [PerfectRing k p] (P : Prerequisites.{0})
    {B : AbelianScheme (Spec (.of k))} (Y : DualWitness B)
    (d : VirtualDieudonne.FiniteSource p k) (c : d.D.CoherentDual)
    (μ : Hom0 B (Y.dual P)) (q : ℚ) (N : ℕ) (g : B ⟶ Y.dual P)
    (he : homToHom0 g = q • μ) (hg : IsIsogeny g) (hdeg : HasConstantDegree (hom g) N) :
    let Δ := d.withDual c
    let op := VirtualDatum.frameOperator (P := P) (B := B) (Y := Y) (Δ := Δ)
      (VirtualDatum.weilTowerIso P Y Δ) μ
    let F := FractionRing (WittVector p k)
    ∀ {R : Type} [Fintype R] [DecidableEq R]
      (v : Module.Basis R (WittVector p k) (Δ.realization.obj (B.pDivisibleGroup p)).X),
      let e := (v.baseChange F).dualBasis
      let O := Matrix.of (fun i j => e i (op (e j)))
      ((q : F) • O).det ≠ 0 ∧ wittOrder p k ((q : F) • O).det = padicValNat p N := by
  intro Δ op F R _ _ v e O
  have : ConnectedSpace (Y.dual P).X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Y.dual P).X.hom
  obtain ⟨z⟩ := (inferInstance : Nonempty (Y.dual P).X.left)
  let t := VirtualDatum.weilTowerIso P Y Δ
  let op' := VirtualDatum.frameOperator (P := P) (B := B) (Y := Y) (Δ := Δ) t (homToHom0 g)
  have hmat : (q : F) • O = Matrix.of (fun i j => e i (op' (e j))) := by
    ext i j
    change (q : F) * e i (op (e j)) = e i (op' (e j))
    dsimp only [op', op, VirtualDatum.frameOperator, LinearMap.comp_apply]
    erw [he, Δ.pull_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [hmat, ← hdeg z]
  exact VirtualDatum.frameDegree P Y d c t g hg z v


theorem exists_geometricPeriod_index : GeometricPeriodIndexStatement := by
  intro M hM hnum hcm p hp θ r g T k hk halg hc hchar hperfect P compatibility h hAway u H d cD
  let J := InitialPolarization.ofDvr P T.trait.model
  have : ConnectedSpace (Spec (.of T.trait.R)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum T.trait.R))
  obtain ⟨n, N, a, ha⟩ := InitialPolarization.averageDegree J T.modelAction H
  let f := regularCMFrame T.complexAction
    (T.trait.model.hasRelativeDimension_baseChange _ T.trait.dimension T.complexPoint)
    T.Φ.two_mul_card.symm u
  obtain ⟨Ω, Ω', ⟨F⟩, hform, hdet⟩ := InitialPolarization.complexDegree
    (J.pull T.complexPoint) T.complexAction H (ha.pull T.complexPoint) compatibility hAway u f
  refine ⟨f, Ω, ?_, ?_⟩
  · rw [← T.modelAction_geometric k]
    let ψ := u.normalizedRegularForm T.complexAction f Ω
    let t := Over.mk (𝟙 ComplexBase)
    let pt := Over.mk (𝟙 (Spec (.of k)))
    let s := Spec.map (CommRingCat.ofHom (residue T.trait.R))
    let bmap := Spec.map (CommRingCat.ofHom (algebraMap (ResidueField T.trait.R) k))
    let A : HarrisGeometricPoint (Spec (.of T.trait.R)) :=
      { Ω := ℂ, hom := ((Over.map T.complexPoint).obj t).hom }
    let B : HarrisGeometricPoint (Spec (.of T.trait.R)) :=
      { Ω := k, hom := ((Over.map s).obj ((Over.map bmap).obj pt)).hom }
    let G := J.regularAwayPull T.modelAction ψ compatibility hAway T.complexPoint t F
    let H' := J.regularAwaySpecialize T.modelAction ψ compatibility hAway
      (Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel.away_unit T)
      ((Over.map T.complexPoint).obj t) ((Over.map s).obj ((Over.map bmap).obj pt)) A B rfl rfl G
    let I := (J.regularAwayPull T.modelAction ψ compatibility hAway s
      ((Over.map bmap).obj pt)).symm H'
    exact ⟨((J.pull s).regularAwayPull ((rationalBaseChangeEnd s T.trait.model).comp
      T.modelAction) ψ compatibility hAway bmap pt).symm I⟩
  intro R hR hR' b v w G e O D
  let := u.periodModule T.complexAction
  let := u.periodModule_isScalarTower T.complexAction
  let L := T.geometricPolarization k P
  let μ := L.W.cmAverage P (T.geometricAction k) (homToHom0 L.lam) H
  let ψ := InitialPolarization.averageForm (u.normalizedRegularForm T.complexAction f Ω) H
  have hs : ∃ g', L.IsAverageModel (T.geometricAction k).toRatAlgHom H n N g' := by
    rw [← T.modelAction_geometric k]
    exact ⟨_, (ha.pull (Spec.map (CommRingCat.ofHom (residue T.trait.R)))).pull
      (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField T.trait.R) k)))⟩
  obtain ⟨g', hq, hN, he, hg, hdeg⟩ := hs
  refine compare_orders p k G D O hN n hq ?_ ?_
  · exact period_det b w (f.restrictScalars ℚ) Ω'.integralForm ψ n hform (hdet w)
  · exact frame_order (B := T.geometric k) P L.W d cD μ n N g' he hg hdeg v

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualCMModel
