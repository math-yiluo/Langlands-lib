import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalCenter
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacterWeylTwist
import Langlands.Covering.KazhdanPatterson.KPSimpleCompositeBruhat
import Langlands.Covering.KazhdanPatterson.TorusRadical

/-!
# Local components of exceptional quasicharacters are exceptional: proof

This module proves `KPExceptionalLocalComponentStatement` (`kpExceptionalLocalComponent`). In the
local cover at a finite place `v`, the section `g` over the coroot `α^∨(a)` of a simple root and
the section `b` over the sign matrix satisfy `g^n [g, b]^(n(n-1)/2) = s(α^∨(a)^n)`, because the
Hilbert pairing is skew-symmetric with `H(a, -a) = 1`. The inclusion into the adelic cover sends
this element to `kpRootPowerLift` of the idele supported at `v` with component `a`, on which an
exceptional adelic character takes the idele norm, that is `|a|_v`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open private kpNumberFieldAdelicProjection_localEmbedding_diagonal from Langlands.Covering.KazhdanPatterson.KPAdelicLocalCenter

open Langlands.Global NumberField IsDedekindDomain KTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open NormalizedTwoCocycle.Extension (inl sectionMap)
open GlobalClassFieldTheory.Reciprocity
open scoped NNReal commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

section LocalCorrectedPower

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hσ in
/-- The powers of the section over a diagonal matrix, for a cocycle given on the diagonal torus by
the torus pairing. -/
theorem sectionMap_diagonalUnits_pow (t : Fin r → Fˣ) (k : ℕ) :
    sectionMap σ (diagonalUnits t) ^ k =
      inl σ (torusPairing H c t t ^ k.choose 2) * sectionMap σ (diagonalUnits (t ^ k)) := by
  induction k with
  | zero =>
    apply NormalizedTwoCocycle.Extension.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc, NormalizedTwoCocycle.Extension.sectionMap_mul, ← mul_assoc,
      ← map_mul, ← map_mul, hσ, pow_succ t, map_pow, MonoidHom.pow_apply, ← pow_add,
      Nat.choose_succ_succ', Nat.choose_one_right, add_comm k]

include hσ in
/-- The commutator of the sections over two diagonal matrices is the commutator pairing of the
torus pairing. -/
theorem commutatorElement_sectionMap_diagonalUnits (t u : Fin r → Fˣ) :
    ⁅sectionMap σ (diagonalUnits t), sectionMap σ (diagonalUnits u)⁆ =
      inl σ (torusCommutatorPairing H c t u) := by
  have hcomm : (diagonalUnits u * diagonalUnits t : GeneralLinear r F) =
      diagonalUnits t * diagonalUnits u := by
    rw [← map_mul, ← map_mul, mul_comm]
  calc ⁅sectionMap σ (diagonalUnits t), sectionMap σ (diagonalUnits u)⁆
      = (sectionMap σ (diagonalUnits t) * sectionMap σ (diagonalUnits u)) *
          (sectionMap σ (diagonalUnits u) * sectionMap σ (diagonalUnits t))⁻¹ := by
        rw [commutatorElement_def, mul_inv_rev]
        simp only [mul_assoc]
    _ = inl σ (torusCommutatorPairing H c t u) := by
        rw [NormalizedTwoCocycle.Extension.sectionMap_mul,
          NormalizedTwoCocycle.Extension.sectionMap_mul, hcomm, mul_inv_rev, mul_assoc,
          mul_inv_cancel_left, ← map_inv, ← map_mul, hσ, hσ, torusCommutatorPairing_apply,
          div_eq_mul_inv]

include hσ in
/-- **The local corrected power.** For a pairing `H` that is skew-symmetric and satisfies
`H(a, -a) = 1`, the element `g^k [g, b]^(k choose 2)`, for the sections `g` over the coroot
`α^∨(a)` of the root `(i, j)` and `b` over the diagonal matrix with `-1` at position `i`, is the
section over `α^∨(a)^k`. -/
theorem sectionMap_kpRootDiagonal_pow_mul_commutator (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hst : ∀ a : Fˣ, H a (-a) = 1) {i j : Fin r} (hij : i ≠ j) (a : Fˣ) (k : ℕ) :
    sectionMap σ (diagonalUnits (kpRootDiagonal i j a)) ^ k *
        ⁅sectionMap σ (diagonalUnits (kpRootDiagonal i j a)),
          sectionMap σ (diagonalUnits (Pi.mulSingle i (-1)))⁆ ^ k.choose 2 =
      sectionMap σ (diagonalUnits (kpRootDiagonal i j a ^ k)) := by
  have hP : torusCommutatorPairing H c (kpRootDiagonal i j a) (Pi.mulSingle i (-1)) =
      (H a (-1))⁻¹ := by
    rw [torusCommutatorPairing_mulSingle H hskew, diagonalDeterminant_apply,
      kpRootDiagonal_prod_eq_one, one_zpow, kpRootDiagonal_apply hij, ite_eq_left rfl, one_div,
      map_inv, MonoidHom.inv_apply]
  have hT : torusPairing H c (kpRootDiagonal i j a) (kpRootDiagonal i j a) *
      torusCommutatorPairing H c (kpRootDiagonal i j a) (Pi.mulSingle i (-1)) = 1 := by
    rw [torusPairing_kpRootDiagonal_self H c hij, hP, ← mul_inv, ← map_mul, mul_neg_one, hst,
      inv_one]
  set t := kpRootDiagonal i j a
  set P := torusCommutatorPairing H c t (Pi.mulSingle i (-1))
  rw [sectionMap_diagonalUnits_pow σ H c hσ, commutatorElement_sectionMap_diagonalUnits σ H c hσ,
    ← map_pow (inl σ) P (k.choose 2), mul_assoc,
    Subgroup.mem_center_iff.mp (σ.inl_mem_center (P ^ k.choose 2)), ← mul_assoc, ← map_mul,
    ← mul_pow, hT, one_pow, map_one, one_mul]

end LocalCorrectedPower

section GroupFacts

/-- The commutator `⁅x, y z⁆` equals `⁅x, y⁆` when `x` and `z` commute. -/
private theorem commutatorElement_mul_right_eq_of_commute {G : Type*} [Group G] {x y z : G}
    (h : Commute x z) : ⁅x, y * z⁆ = ⁅x, y⁆ := by
  have hz : z * x⁻¹ = x⁻¹ * z := h.inv_left.eq.symm
  calc ⁅x, y * z⁆ = x * y * (z * x⁻¹) * z⁻¹ * y⁻¹ := by
        rw [commutatorElement_def, mul_inv_rev]
        simp only [mul_assoc]
    _ = ⁅x, y⁆ := by
        rw [hz, commutatorElement_def]
        simp only [mul_assoc, mul_inv_cancel_left]

/-- In the extension of a restricted product by the product of local cocycles, two elements
commute when at every place one of their two components is trivial. -/
theorem RestrictedProductCocycleData.commute_of_disjoint_support {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] {L : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
    (D : RestrictedProductCocycleData L A) {x y : D.cocycle.Extension}
    (h : ∀ w, x.right w = 1 ∨ y.right w = 1) : Commute x y := by
  have hxy : ∀ w, D.localCocycle w (x.right w, y.right w) = 1 := fun w => by
    rcases h w with h | h <;> rw [h] <;> simp
  have hyx : ∀ w, D.localCocycle w (y.right w, x.right w) = 1 := fun w => by
    rcases h w with h | h <;> rw [h] <;> simp
  show x * y = y * x
  apply NormalizedTwoCocycle.Extension.ext
  · rw [NormalizedTwoCocycle.Extension.mul_left, NormalizedTwoCocycle.Extension.mul_left,
      D.cocycle_apply, D.cocycle_apply, finprod_eq_one_of_forall_eq_one hxy,
      finprod_eq_one_of_forall_eq_one hyx]
    change x.left * y.left * 1 = y.left * x.left * 1
    rw [mul_comm x.left]
  · rw [NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.mul_right]
    ext w
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply]
    rcases h w with h | h <;> rw [h, one_mul, mul_one]

end GroupFacts

section Global

open scoped Classical RestrictedProduct

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The image in `GL_r(𝔸_K)` of the local embedding at a place of an element over a diagonal
matrix is the diagonal matrix of the corresponding ideles. -/
theorem kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits {A : Type u} [CommGroup A]
    (D : RestrictedProductCocycleData
      (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r) A)
    (v : V) (x : (D.localCocycle v).Extension) (t : Fin r → (F v)ˣ)
    (hx : x.right = diagonalUnits t) :
    kpNumberFieldAdelicProjection D (D.localEmbedding v x) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun i => kpPlaceIdeleInclusion v (t i)) :=
  kpNumberFieldAdelicProjection_localEmbedding_diagonal D v x t hx

/-- Evaluation of an adele at a place, in the coordinates of the adelic cocycle data. -/
private def placeEvaluation (v : V) : Adeles K →+* F v :=
  (RestrictedProduct.evalRingHom F v).comp (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom

/-- The component at `v` of an element of the adelic extension is the evaluation at `v` of its
image in `GL_r(𝔸_K)`. -/
private theorem map_kpNumberFieldAdelicProjection_placeEvaluation {A : Type u} [CommGroup A]
    (D : RestrictedProductCocycleData
      (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r) A)
    (x : D.cocycle.Extension) (v : V) :
    Matrix.GeneralLinearGroup.map (placeEvaluation v) (kpNumberFieldAdelicProjection D x) =
      x.right v := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [Matrix.GeneralLinearGroup.map_apply, kpNumberFieldAdelicProjection_apply,
    kpNumberFieldAdelicLinearHomeomorph_apply]
  change (kpNumberFieldAdeleEquiv.symm (kpNumberFieldAdeleEquiv
    (adelicLinearOfRestricted _ _ (eventually_adelicTameLinearLevel_eq n r) x.right a b))) v = _
  rw [RingEquiv.symm_apply_apply, adelicLinearOfRestricted_apply]

/-- Any element of the adelic extension over the sign matrix `kpSignMatrix K i` has the diagonal
matrix with `-1` at position `i` as its component at every place. -/
theorem right_apply_of_kpNumberFieldAdelicProjection_eq_kpSignMatrix {A : Type u} [CommGroup A]
    (D : RestrictedProductCocycleData
      (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r) A)
    {m : D.cocycle.Extension} {i : Fin r} (hm : kpNumberFieldAdelicProjection D m = kpSignMatrix K i)
    (w : V) : m.right w = diagonalUnits (Pi.mulSingle i (-1)) := by
  rw [← map_kpNumberFieldAdelicProjection_placeEvaluation D m w, hm]
  apply Matrix.GeneralLinearGroup.ext
  intro p q
  rw [Matrix.GeneralLinearGroup.map_apply, kpSignMatrix,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val, diagonalUnits_val]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hp : p = i
    · subst hp
      simp
    · simp [Pi.mulSingle_eq_of_ne hp]
  · rw [Matrix.diagonal_apply_ne _ hpq, Matrix.diagonal_apply_ne _ hpq, map_zero]

variable (hζ : (primitiveRoots n K).Nonempty)

/-- The Hilbert pairing of the Kazhdan–Patterson references at a finite place is
skew-symmetric. -/
theorem kpFinitePlaceHilbertPairing_swap (v : HeightOneSpectrum (𝓞 K))
    (x y : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v y x =
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v x y)⁻¹ := by
  have hP : ∀ a b : (F (.inl v))ˣ, WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) b a =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) a b)⁻¹ := fun a b => by
    rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply,
      WeilHilbertSymbol.kpNumberFieldPlacePairing_apply,
      SteinbergSymbol.swap (placeSteinbergSymbol hζ (.inl v)) b a]
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_finite,
    WeilHilbertSymbol.kpNumberFieldPlacePairing_finite, ← map_inv]
  exact congrArg (kpFinitePlaceCoefficientEquiv hζ v) (hP x y)

/-- The Hilbert pairing of the Kazhdan–Patterson references at a finite place satisfies
`H(x, -x) = 1`. -/
theorem kpFinitePlaceHilbertPairing_neg_self (v : HeightOneSpectrum (𝓞 K))
    (x : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v x (-x) = 1 := by
  have hP : ∀ a : (F (.inl v))ˣ,
      WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) a (-a) = 1 := fun a => by
    rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply,
      SteinbergSymbol.swap (placeSteinbergSymbol hζ (.inl v)) a (-a),
      SteinbergSymbol.neg_self, inv_one]
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_finite]
  exact (congrArg (kpFinitePlaceCoefficientEquiv hζ v) (hP x)).trans (map_one _)

variable (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val) (v : HeightOneSpectrum (𝓞 K))

/-- The inclusion of the local cover at a finite place `v` into the adelic cover places the
component of an element at `v`. -/
theorem kpFinitePlaceAdelicEmbedding_right
    (x : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) :
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x).right =
      RestrictedProduct.mulSingle (adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r)
        (.inl v) x.right := by
  have h := WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm x)
  rw [MulEquiv.apply_symm_apply] at h
  change ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localEmbedding
    (.inl v) ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm x)).right = _
  rw [RestrictedProductCocycleData.localEmbedding_right, ← h]

/-- The component at `v` of the inclusion of an element of the local cover at `v`. -/
theorem kpFinitePlaceAdelicEmbedding_right_self
    (x : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) :
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x).right (.inl v) =
      x.right := by
  rw [kpFinitePlaceAdelicEmbedding_right]
  erw [RestrictedProduct.mulSingle_eq_same]

/-- The components away from `v` of the inclusion of an element of the local cover at `v` are
trivial. -/
theorem kpFinitePlaceAdelicEmbedding_right_of_ne
    (x : (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ).Extension) {w : V}
    (hw : w ≠ .inl v) :
    (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs x).right w = 1 := by
  rw [kpFinitePlaceAdelicEmbedding_right]
  erw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]

/-- The image in `GL_r(𝔸_K)` of the section over a diagonal matrix of the local cover at `v` is
the diagonal matrix of the corresponding ideles. -/
theorem kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding_diagonalUnits
    (t : Fin r → (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    kpNumberFieldAdelicProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
          (sectionMap (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
            (diagonalUnits t))) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun i => kpPlaceIdeleInclusion (K := K) (.inl v) (t i)) := by
  have h := WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs
    ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).symm
      (sectionMap (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ) (diagonalUnits t)))
  rw [MulEquiv.apply_symm_apply] at h
  exact kpNumberFieldAdelicProjection_localEmbedding_diagonalUnits _ (.inl v) _ t h.symm

/-- **The adelic image of the local root power.** For the simple coroot `α^∨` of `(i, j)`, the
inclusion of the local cover at `v` sends the section over `α^∨(a)^n` to the element
`kpRootPowerLift` of `α^∨(x)`, for the idele `x` supported at `v` with component `a`. -/
theorem kpFinitePlaceAdelicEmbedding_kpRootDiagonal_pow
    (hσ : ∀ t u : Fin r → (HeightOneSpectrum.adicAbv K v).Completionˣ,
      WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ (diagonalUnits t, diagonalUnits u) =
        torusPairing (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c t u)
    (hA : ∀ b : rootsOfUnity n K, b ^ n = 1) {i j : Fin r} (hij : i ≠ j)
    (a : (HeightOneSpectrum.adicAbv K v).Completionˣ) :
    WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
        (sectionMap (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
          (diagonalUnits (kpRootDiagonal i j a ^ n))) =
      kpRootPowerLift (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        (kpSignMatrix K i) (kpCorootMatrix i j (kpPlaceIdeleInclusion (K := K) (.inl v) a)) := by
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ
  let jv := WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
  let g := sectionMap σ (diagonalUnits (kpRootDiagonal i j a))
  let b := sectionMap σ (diagonalUnits (Pi.mulSingle i (-1)))
  have ht : kpRootDiagonal i j a = kpCorootTuple i j a := by
    rw [kpCorootTuple_apply, kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_inv]
  have hg : kpNumberFieldAdelicProjection D (jv g) =
      kpCorootMatrix i j (kpPlaceIdeleInclusion (K := K) (.inl v) a) := by
    rw [kpNumberFieldAdelicProjection_kpFinitePlaceAdelicEmbedding_diagonalUnits, ht]
    exact congrArg (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K))
      (kpCorootTuple_map (kpPlaceIdeleInclusion (K := K) (.inl v)) i j a)
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hcomm : Commute (jv g) ((jv b)⁻¹ * m') := by
    apply D.commute_of_disjoint_support
    intro w
    by_cases hw : w = .inl v
    · right
      subst hw
      rw [NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.Extension.inv_right,
        RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
        right_apply_of_kpNumberFieldAdelicProjection_eq_kpSignMatrix D hm',
        kpFinitePlaceAdelicEmbedding_right_self]
      exact inv_mul_cancel _
    · left
      exact kpFinitePlaceAdelicEmbedding_right_of_ne hζ c hc ρ hJ s hs v g hw
  have hcomm' : ⁅jv g, m'⁆ = ⁅jv g, jv b⁆ := by
    rw [← mul_inv_cancel_left (jv b) m']
    exact commutatorElement_mul_right_eq_of_commute hcomm
  rw [← hm', ← hg, kpRootPowerLift_eq D hA, hcomm',
    ← sectionMap_kpRootDiagonal_pow_mul_commutator σ _ c hσ
      (kpFinitePlaceHilbertPairing_swap hζ v) (kpFinitePlaceHilbertPairing_neg_self hζ v) hij a n,
    map_mul, map_pow, map_pow, map_commutatorElement, Nat.choose_two_right]

end Global

section Main

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- **Local components of exceptional quasicharacters are exceptional.** -/
theorem kpExceptionalLocalComponent : KPExceptionalLocalComponentStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff ω hω v χ hχ hσv i j hij
  have hA : ∀ b : rootsOfUnity n K, b ^ n = 1 := fun b =>
    Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property)
  refine MonoidHom.ext fun a => Units.ext ?_
  have key := kpFinitePlaceAdelicEmbedding_kpRootDiagonal_pow hζ c hc ρ hJ s hs v hσv hA
    (i := i) (j := j) (by rintro rfl; omega) a
  have hz : WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs
      (kpTorusPowerSection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c n (kpFinitePlace_rootsOfUnity_pow v)
        hσv (kpRootDiagonal i j a)).1.1 ∈
      kpPowerCenterPreimage (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        c := by
    rw [kpTorusPowerSection_apply_coe, key]
    exact kpRootPowerLift_mem _ c hA i j _
  have hel : (⟨_, hz⟩ : kpPowerCenterPreimage
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c) =
      kpRootPowerElement _ c hA i j (kpPlaceIdeleInclusion (K := K) (.inl v) a) :=
    Subtype.ext key
  rw [kpRootPowerCharacter, MonoidHom.comp_apply, MonoidHom.comp_apply, hχ _ hz, hel,
    IsKPAdelicExceptionalCharacter.rootPowerElement_simple _ c hω hA hij.symm,
    kpPlaceIdeleInclusion_inl v a, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion,
    kpAbsoluteValueCharacter_finiteCompletion v]
  change _ = ((HeckeCharacter.normPower K 1).finiteComponent v
    (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) : ℂ)
  rw [HeckeCharacter.normPower_finiteComponent, one_mul, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr (Units.ne_zero _))]

end Main

end Langlands.KazhdanPatterson
