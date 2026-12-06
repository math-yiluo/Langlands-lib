import Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationStatement
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator

/-! # Block commutation on the number field Kazhdan–Patterson covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open KTheory Langlands.Global
open Langlands.Automorphic (blockShapeSingleEmbedding)
open Langlands.Covering.GenuineAutomorphic
open Matrix (SpecialLinearGroup)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

/-- The level cochain still gives an equivalence after determinant pullback and twist. -/
private def kpLevelNormalizationEquiv {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
    (σ : CentralTwoCocycle (SpecialLinearGroup (Fin (r + 1)) F) A)
    {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)} (s : J →* σ.Extension)
    (H : Fˣ →* Fˣ →* A) (c : ℤ) :
    (kpPullbackCocycle (σ.levelNormalizedCocycle s) H c).Extension ≃*
      (kpPullbackCocycle σ H c).Extension := by
  let d := determinantEmbedding (r := r) (R := F)
  let b := σ.levelCochain s
  let τ := σ.levelNormalizedCocycle s
  let m : NormalizedTwoCocycle.MapData (kpPullbackCocycle τ H c) (kpPullbackCocycle σ H c)
      (MonoidHom.id A) (MonoidHom.id (GeneralLinear r F)) :=
    { cochain := b ∘ d
      equivariant := fun _ _ => rfl
      compatible := fun g h => by
        have hb : τ (d g, d h) * b (d g * d h) = b (d g) * b (d h) * σ (d g, d h) :=
          (σ.levelNormalizationMapData s).compatible (d g) (d h)
        let t := determinantTwist H (c + 1) (g, h)
        change (τ (d g, d h) * t) * b (d (g * h)) = b (d g) * b (d h) * (σ (d g, d h) * t)
        rw [map_mul d, mul_right_comm (a := τ (d g, d h)), hb, mul_assoc] }
  exact m.toMulEquiv Function.bijective_id Function.bijective_id

set_option maxHeartbeats 800000 in
private theorem localBlockCommute {F A : Type u} [Field F] [CommGroup A] {r : ℕ}
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ρ : (typeASteinbergProjection r F).ker →* A)
    {J : Subgroup (SpecialLinearGroup (Fin (r + 1)) F)}
    (s : J →* (steinbergPushoutCocycle hc ρ).Extension)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (H : Fˣ →* Fˣ →* A) (c : ℤ) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hcoeff : ∀ (α : TypeARoot (r + 1)) (a b : Fˣ),
      ρ (typeASteinbergDefect α a b) = (H a b)⁻¹)
    (B : BlockShape r) {i j : Fin B.length} (hij : i ≠ j)
    (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F)
    (a : Fˣ) (hg : determinant g = a ^ n) :
    let τ := kpPullbackCocycle ((steinbergPushoutCocycle hc ρ).levelNormalizedCocycle s) H c
    ∀ x y : τ.Extension, x.right = ambientBlock B i g → y.right = ambientBlock B j h →
      Commute x y := by
  intro τ x y hx hy
  let level := kpLevelNormalizationEquiv (steinbergPushoutCocycle hc ρ) s H c
  let bruhat := steinbergKPCocycle_equiv hc ρ n hn hA H c
  let e := level.trans bruhat.symm
  have he (z : τ.Extension) : (e z).right = z.right := by
    change (bruhat (bruhat.symm (level z))).right = z.right
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hskewInv (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    change (H a b)⁻¹ * (H b a)⁻¹ = 1
    rw [← hskew a b, mul_inv_cancel]
  have hdiag := steinbergKPCocycle_diagonal hc ρ n hn hA H c
    (fun k => hcoeff (TypeARoot.simple k)) hskewInv
  have hsymbol : H (determinant g) (determinant h) = 1 := by
    rw [hg, map_pow, MonoidHom.pow_apply, hA]
  apply Commute.of_map e.injective
  exact (ambientCrossBlockCommute_iff B _ H c hdiag hskew n hn hA hij g h (e x) (e y)
    ((he x).trans hx) ((he y).trans hy)).mpr (by rw [hsymbol, one_zpow])

private theorem map_blockShapeSingleEmbedding {R F : Type*} [CommRing R] [Field F] {r : ℕ}
    (f : R →+* F) (B : BlockShape r) (i : Fin B.length) (g : GeneralLinear (B.size i) R) :
    Matrix.GeneralLinearGroup.map f (blockShapeSingleEmbedding B R i g) =
      ambientBlock B i (Matrix.GeneralLinearGroup.map f g) := by
  let m : B.Levi R := Pi.mulSingle i g
  let m' : B.Levi F := Pi.mulSingle i (Matrix.GeneralLinearGroup.map f g)
  have hm (j : Fin B.length) : Matrix.GeneralLinearGroup.map f (m j) = m' j := by
    by_cases hj : j = i
    · subst j
      simp only [m, m', Pi.mulSingle_eq_same]
    · simp only [m, m', Pi.mulSingle_eq_of_ne hj, map_one]
  change Matrix.GeneralLinearGroup.map f (B.leviEmbedding R m) = B.leviEmbedding F m'
  apply Units.ext
  change ((Matrix.blockDiagonal' (fun j => (m j).val)).map f).submatrix
    B.indexEquiv.symm B.indexEquiv.symm =
    (Matrix.blockDiagonal' (fun j => (m' j).val)).submatrix B.indexEquiv.symm B.indexEquiv.symm
  have hmat : (fun j => (m j).val.map f) = fun j => (m' j).val :=
    funext fun j => congrArg Units.val (hm j)
  rw [Matrix.blockDiagonal'_map _ _ (map_zero f), hmat]

section NumberField

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => (NumberFieldPlace K)
local notation "F" => (KTheory.placeCompletion K)
local notation "A" => (rootsOfUnity n K)
local notation "L" =>
  (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r)

/-- Evaluation of an adele using the completions in the local cocycle data. -/
private def placeEval (v : V) : Adeles K →+* F v :=
  (RestrictedProduct.evalRingHom F v).comp (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom

private theorem map_kpNumberFieldAdelicProjection (D : RestrictedProductCocycleData L A)
    (x : D.cocycle.Extension) (v : V) :
    Matrix.GeneralLinearGroup.map (placeEval v) (kpNumberFieldAdelicProjection D x) = x.right v := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [Matrix.GeneralLinearGroup.map_apply, kpNumberFieldAdelicProjection_apply,
    kpNumberFieldAdelicLinearHomeomorph_apply]
  change (kpNumberFieldAdeleEquiv.symm (kpNumberFieldAdeleEquiv
    (adelicLinearOfRestricted _ _ (eventually_adelicTameLinearLevel_eq n r) x.right a b))) v = _
  rw [RingEquiv.symm_apply_apply, adelicLinearOfRestricted_apply]

set_option maxHeartbeats 800000 in
private theorem numberFieldBlockCommutation (c : ℤ)
    (hc : ∀ v : V, (typeASteinbergProjection r (F v)).ker ≤ Subgroup.center (TypeASteinbergGroup r (F v)))
    (ρ : ∀ v : V, (typeASteinbergProjection r (F v)).ker →* A)
    {J : ∀ v : V, Subgroup (SpecialLinearGroup (Fin (r + 1)) (F v))}
    (s : ∀ v : V, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (H : ∀ v : V, (F v)ˣ →* (F v)ˣ →* A)
    (hskew : ∀ v a b, H v b a = (H v a b)⁻¹)
    (hcoeff : ∀ v (α : TypeARoot (r + 1)) (a b : (F v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (H v a b)⁻¹)
    (D : RestrictedProductCocycleData L A)
    (hD : ∀ v, D.localCocycle v =
      kpPullbackCocycle ((steinbergPushoutCocycle (hc v) (ρ v)).levelNormalizedCocycle (s v)) (H v) c)
    [TopologicalSpace D.cocycle.Extension] (B : BlockShape r) :
    HasPowerBlockCommutation (kpNumberFieldAdelicProjection D) B n := by
  let p := kpNumberFieldAdelicProjection D
  intro i j hij x hx y
  let g := coveredBlockProjection p B i x
  let h := coveredBlockProjection p B j y
  obtain ⟨a, ha⟩ : ∃ a : Ideles K, a ^ n = determinant g := hx
  let X : D.cocycle.Extension := ((x : coveredLevi p B) : D.cocycle.Extension)
  let Y : D.cocycle.Extension := ((y : coveredLevi p B) : D.cocycle.Extension)
  have hX : blockShapeSingleEmbedding B (Adeles K) i g = p X :=
    blockShapeSingleEmbedding_coveredBlockProjection x
  have hY : blockShapeSingleEmbedding B (Adeles K) j h = p Y :=
    blockShapeSingleEmbedding_coveredBlockProjection y
  apply Commute.of_map (f := (coveredLevi p B).subtype) Subtype.val_injective
  change Commute X Y
  obtain ⟨xl, hxl⟩ := D.coverMap_surjective X
  obtain ⟨yl, hyl⟩ := D.coverMap_surjective Y
  have hlocal : Commute xl yl := by
    change xl * yl = yl * xl
    apply RestrictedProduct.ext
    intro v
    change Commute (xl v) (yl v)
    let f := placeEval v
    have hxv : (xl v).right = ambientBlock B i (Matrix.GeneralLinearGroup.map f g) := by
      rw [← D.coverMap_right_apply, hxl, ← map_kpNumberFieldAdelicProjection D X v,
        ← hX, map_blockShapeSingleEmbedding]
    have hyv : (yl v).right = ambientBlock B j (Matrix.GeneralLinearGroup.map f h) := by
      rw [← D.coverMap_right_apply, hyl, ← map_kpNumberFieldAdelicProjection D Y v,
        ← hY, map_blockShapeSingleEmbedding]
    have hdet : determinant (Matrix.GeneralLinearGroup.map f g) = Units.map f a ^ n := by
      rw [Matrix.GeneralLinearGroup.map_det, ← ha, map_pow]
    have hn : (n : F v) ≠ 0 := by
      simpa only [map_natCast] using
        (map_ne_zero (algebraMap K (F v))).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have hA (z : A) : z ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
    have hv := localBlockCommute (hc v) (ρ v) (s v) n hn hA (H v) c (hskew v) (hcoeff v)
      B hij _ (Matrix.GeneralLinearGroup.map f h) _ hdet
    rw [← hD v] at hv
    exact hv (xl v) (yl v) hxv hyv
  simpa only [hxl, hyl] using hlocal.map D.coverMap

end NumberField

/-- Distinct adelic blocks commute when the determinant in one block is an `n`-th power,
for both Hilbert-symbol conventions of the number field Kazhdan–Patterson cover. -/
theorem kpAdelicBlockCommutation : KPAdelicBlockCommutationStatement.{u} := by
  constructor
  · intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff _ B
    refine numberFieldBlockCommutation c hc ρ s (kpNumberFieldPlacePairing hζ) ?_ hcoeff
      (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (fun _ => rfl) B
    intro v a b
    exact (placeSteinbergSymbol hζ v).swap a b
  · intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff _ B
    refine numberFieldBlockCommutation c hc ρ s (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ)
      ?_ hcoeff (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (fun _ => rfl) B
    intro v a b
    simp only [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
    exact (placeSteinbergSymbol hζ v).swap b a

end Langlands.KazhdanPatterson
