import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusInduction
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Representation.Whittaker.Iwasawa

/-!
# Local spherical vectors in the Kazhdan–Patterson cover

At a tame place, every element of the local cover has a decomposition into
a torus element, a lifted unipotent, and a lifted integral level element.
A character of a lifted torus subgroup that is trivial on its intersection with
the level defines a normalized spherical vector by extension by zero.
The Borel half modulus is one on integral torus lifts supported at a tame place.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open scoped NNReal RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "U" => kpLocalLiftedUnipotent D hA
local notation "Q" => kpLocalTorusPreimage D
local notation "L" => D.liftedLevel
local notation:max "q" v:max => projection (D.localCocycle v)

omit [NeZero n] in
private theorem exists_upperTriangular_mul_tameLevel (v : V)
    (hv : v ∈ kpNumberFieldTamePlaces n) (g : GeneralLinear r (F v)) :
    ∃ b : GeneralLinear r (F v), b.val.IsUpperTriangular ∧
      ∃ k ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v, g = b * k := by
  rcases v with v | v
  · let R := (HeightOneSpectrum.adicAbv K v).Completion
    change GeneralLinear r R at g
    let level : Subgroup (GeneralLinear r R) :=
      adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r (.inl v)
    change ∃ b : GeneralLinear r R, b.val.IsUpperTriangular ∧ ∃ k ∈ level, g = b * k
    let valuation := discreteLocalValuation R
    obtain ⟨k, hk, hb⟩ := Iwasawa.exists_mul_upperTriangular valuation r g
    refine ⟨g * k, hb, k⁻¹, inv_mem ?_, (mul_inv_cancel_right _ _).symm⟩
    have hlevel : level = GeneralLinearGroup.integralSubgroup (Fin r) valuation.integer :=
      ite_eq_left hv
    rw [hlevel, GeneralLinearGroup.mem_integralSubgroup]
    obtain ⟨a, rfl⟩ := hk
    exact ⟨fun i j => (a.val i j).property, fun i j => by
      rw [← map_inv]
      exact (a⁻¹.val i j).property⟩
  · exact False.elim hv

/-- Local Iwasawa decomposition in the cocycle coordinates at a tame place. -/
theorem exists_kpLocalTorus_mul_unipotent_mul_liftedLevel (v : V)
    (hv : v ∈ kpNumberFieldTamePlaces n) (g : E v) :
    ∃ m ∈ Q v, ∃ u ∈ U v, ∃ k ∈ L v, g = m * u * k := by
  obtain ⟨b, hb, k, hk, hg⟩ := exists_upperTriangular_mul_tameLevel v hv (q v g)
  have hdiag (i : Fin r) : b.val i i ≠ 0 := by
    intro hi
    apply Matrix.GeneralLinearGroup.det_ne_zero b
    rw [Matrix.det_of_isUpperTriangular hb]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  let a : Fin r → (F v)ˣ := fun i => Units.mk0 (b.val i i) (hdiag i)
  let d := GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) a
  have hu : d⁻¹ * b ∈ upperUnipotent r (F v) := by
    have hmat : (d⁻¹ * b).val =
        Matrix.diagonal (fun i => (↑((a i)⁻¹) : F v)) * b.val := by
      rw [Units.val_mul, show d⁻¹ = GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) a⁻¹
        from (map_inv _ _).symm, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
      rfl
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [hmat, Matrix.diagonal_mul, hb hij, mul_zero]
    · intro i
      change (d⁻¹ * b).val i i = 1
      rw [hmat, Matrix.diagonal_mul]
      exact congrArg Units.val (inv_mul_cancel (a i))
  let u := kpLocalUpperUnipotentLift D hA v ⟨d⁻¹ * b, hu⟩
  let k₀ := D.levelLift v ⟨k, hk⟩
  let m := g * k₀⁻¹ * u⁻¹
  have hm : q v m = d := by
    change q v (g * k₀⁻¹ * u⁻¹) = d
    rw [map_mul, map_mul, map_inv, map_inv, projection_kpLocalUpperUnipotentLift,
      show q v k₀ = k from rfl, hg]
    change b * k * k⁻¹ * (d⁻¹ * b)⁻¹ = d
    group
  exact ⟨m, ⟨a, hm.symm⟩, u, ⟨_, rfl⟩, k₀, ⟨⟨k, hk⟩, rfl⟩, by
    change g = g * k₀⁻¹ * u⁻¹ * u * k₀
    group⟩

/-- At a tame place, if the product of a torus lift and a canonically lifted upper
unipotent lies in the lifted level, the torus lift lies in the lifted level. -/
theorem kpLocalTorus_mem_liftedLevel_of_mul (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    {m u : E v} (hm : m ∈ Q v) (hu : u ∈ U v) (hmu : m * u ∈ L v) : m ∈ L v := by
  obtain ⟨a, ha⟩ := hm
  have hm' : q v m = GroupScheme.GeneralLinear.diagonalMatrixUnits (F v) a := ha.symm
  obtain ⟨x, rfl⟩ := hu
  let u := kpLocalUpperUnipotentLift D hA v x
  have hL : q v (m * u) ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v :=
    ((D.mem_liftedLevel_iff _ _).mp hmu).2
  have hI := hL
  rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup] at hI
  have hval (i : Fin r) : (q v (m * u)).val i i = (a i : F v) := by
    rw [map_mul, hm', projection_kpLocalUpperUnipotentLift,
      Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_mul,
      show x.val.val i i = 1 from x.2.2 i, mul_one]
  have hinv (i : Fin r) : ((q v (m * u))⁻¹).val i i = (↑((a i)⁻¹) : F v) := by
    rw [map_mul, mul_inv_rev, hm', projection_kpLocalUpperUnipotentLift, ← map_inv,
      Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.mul_diagonal,
      show (x.val⁻¹).val i i = 1 from (inv_mem x.2 : x.val⁻¹ ∈ upperUnipotent r (F v)).2 i,
      one_mul]
    rfl
  have hmL : q v m ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v := by
    rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup, hm']
    constructor
    · intro i j
      rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply]
      split_ifs with h
      · rw [← hval]
        exact hI.1 i i
      · exact zero_mem _
    · intro i j
      rw [← map_inv, GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply]
      split_ifs with h
      · change (↑((a i)⁻¹) : F v) ∈ O v
        rw [← hinv]
        exact hI.2 i i
      · exact zero_mem _
  have hxL : x.val ∈ adelicTameLinearLevel O (kpNumberFieldTamePlaces n) r v := by
    rw [← projection_kpLocalUpperUnipotentLift D hA v x]
    have h := mul_mem (inv_mem hmL) hL
    rwa [map_mul, inv_mul_cancel_left] at h
  have huL := kpLocalUpperUnipotentLift_mem_liftedLevel D hA v hv x hxL
  have h := mul_mem hmu (inv_mem huL)
  rwa [mul_inv_cancel_right] at h

section Spherical

variable (v : NumberFieldPlace K) (H : Subgroup (NormalizedTwoCocycle.Extension (D.localCocycle v)))

private def kpLocalSphericalSupport (g : E v) : Prop :=
  ∃ (m : H) (u : U v) (k : L v), g = (m : E v) * u * k

/-- The function with value `χ m` on `m * u * k` for `m ∈ H`, `u` in the canonical
unipotent lift, and `k` in the lifted level, extended by zero off this set. The value
is independent of the decomposition under the hypotheses of `kpLocalSphericalVector_apply`. -/
def kpLocalSphericalVector (χ : H →* ℂˣ) (g : E v) : ℂ := by
  classical
  exact if h : kpLocalSphericalSupport D hA v H g then (χ h.choose : ℂ) else 0

variable {H} (χ : H →* ℂˣ)

/-- Evaluation on the support of the local spherical vector at a tame place. -/
theorem kpLocalSphericalVector_apply (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q v)
    (hχ : ∀ m : H, (m : E v) ∈ L v → χ m = 1) (m : H) (u : U v) (k : L v) :
    kpLocalSphericalVector D hA v H χ ((m : E v) * u * k) = (χ m : ℂ) := by
  have hs : kpLocalSphericalSupport D hA v H ((m : E v) * u * k) := ⟨m, u, k, rfl⟩
  rw [kpLocalSphericalVector, dite_eq_left hs]
  obtain ⟨u', k', he⟩ := hs.choose_spec
  let m' := hs.choose
  let t := m'⁻¹ * m
  let y := (t : E v)⁻¹ * (u' : E v)⁻¹ * (t : E v) * (u : E v)
  have hy : y ∈ U v := by
    apply mul_mem _ u.property
    simpa only [inv_inv] using
      conj_mem_kpLocalLiftedUnipotent D hA v (inv_mem (hH t.property)) (inv_mem u'.property)
  have ht : (t : E v) * y ∈ L v := by
    have h : (t : E v) * y = (k' : E v) * (k : E v)⁻¹ := calc
      _ = (u' : E v)⁻¹ * (m' : E v)⁻¹ * ((m : E v) * u * k) * (k : E v)⁻¹ := by
        simp only [y, t, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      _ = _ := by
        rw [he]
        change (u' : E v)⁻¹ * (m' : E v)⁻¹ * ((m' : E v) * u' * k') * (k : E v)⁻¹ = _
        group
    rw [h]
    exact mul_mem k'.property (inv_mem k.property)
  have hχt := hχ t (kpLocalTorus_mem_liftedLevel_of_mul D hA v hv (hH t.property) hy ht)
  rw [show t = m'⁻¹ * m from rfl, map_mul, map_inv] at hχt
  exact congrArg Units.val (inv_mul_eq_one.mp hχt)

/-- The local spherical vector vanishes outside its torus, unipotent, and level support. -/
theorem kpLocalSphericalVector_eq_zero (g : E v)
    (hg : ¬ ∃ (m : H) (u : U v) (k : L v), g = (m : E v) * u * k) :
    kpLocalSphericalVector D hA v H χ g = 0 :=
  dite_eq_right hg

private def kpLocalSphericalConj (hH : H ≤ Q v) (m : H) (u : U v) : U v :=
  ⟨(m : E v) * u * (m : E v)⁻¹,
    conj_mem_kpLocalLiftedUnipotent D hA v (hH m.property) u.property⟩

private theorem kpLocalSpherical_mul_factorization (hH : H ≤ Q v)
    (m m₀ : H) (u u₀ : U v) (k k₀ : L v) :
    (m : E v) * u * ((m₀ : E v) * u₀ * k₀) * k =
      (↑(m * m₀) : E v) * (kpLocalSphericalConj D hA v hH m₀⁻¹ u * u₀ : U v) *
        (k₀ * k : L v) := by
  simp only [kpLocalSphericalConj, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- At a tame place the spherical vector transforms by the character on the left torus
factor and is invariant under left unipotents and right integral level elements. -/
theorem kpLocalSphericalVector_mul (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q v)
    (hχ : ∀ m : H, (m : E v) ∈ L v → χ m = 1) (m : H) (u : U v) (k : L v) (g : E v) :
    kpLocalSphericalVector D hA v H χ ((m : E v) * u * g * k) =
      (χ m : ℂ) * kpLocalSphericalVector D hA v H χ g := by
  by_cases hg : kpLocalSphericalSupport D hA v H g
  · obtain ⟨m₀, u₀, k₀, rfl⟩ := hg
    rw [kpLocalSpherical_mul_factorization D hA v hH,
      kpLocalSphericalVector_apply D hA v χ hv hH hχ,
      kpLocalSphericalVector_apply D hA v χ hv hH hχ, map_mul, Units.val_mul]
  · have hg' : ¬ kpLocalSphericalSupport D hA v H ((m : E v) * u * g * k) := by
      rintro ⟨m₀, u₀, k₀, he⟩
      let u' := kpLocalSphericalConj D hA v hH m u⁻¹
      have h : g = (↑m⁻¹ : E v) * u' * ((m : E v) * u * g * k) * (↑k⁻¹ : E v) := by
        simp only [u', kpLocalSphericalConj, Subgroup.coe_inv, Subgroup.coe_mk]
        group
      rw [he, kpLocalSpherical_mul_factorization D hA v hH] at h
      exact hg ⟨_, _, _, h⟩
    rw [kpLocalSphericalVector_eq_zero D hA v χ _ hg',
      kpLocalSphericalVector_eq_zero D hA v χ _ hg, mul_zero]

/-- The local spherical vector takes value one at the identity. -/
theorem kpLocalSphericalVector_one (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q v)
    (hχ : ∀ m : H, (m : E v) ∈ L v → χ m = 1) :
    kpLocalSphericalVector D hA v H χ 1 = 1 := by
  simpa only [Subgroup.coe_one, mul_one, map_one, Units.val_one] using
    kpLocalSphericalVector_apply D hA v χ hv hH hχ 1 1 1

end Spherical

section AdelicCharacter

local notation "p" => kpNumberFieldAdelicProjection D

variable (H : ∀ v, Subgroup (NormalizedTwoCocycle.Extension (D.localCocycle v)))
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

/-- Inclusion of a local subgroup in the image of the restricted product of the subgroups. -/
def kpLocalSubgroupEmbedding (v : V) : H v →* kpAdelicLocalProduct D H :=
  ((D.localEmbedding v).comp (H v).subtype).codRestrict _ fun m => by
    refine ⟨RestrictedProduct.mulSingle D.liftedLevel v (m : E v), ?_, rfl⟩
    change ∀ w, RestrictedProduct.mulSingle D.liftedLevel v (m : E v) w ∈ H w
    intro w
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same]
      exact m.property
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
      exact (H w).one_mem

/-- The local restriction of the adelic inducing character including the Borel half modulus. -/
def kpLocalSphericalCharacter (v : V) : H v →* ℂˣ :=
  (ω' * (borelHalfModulus p).comp (Subgroup.inclusion hB)).comp (kpLocalSubgroupEmbedding D H v)

/-- The two factors of the normalized local inducing character. -/
theorem coe_kpLocalSphericalCharacter (v : V) (m : H v) :
    (kpLocalSphericalCharacter D H hB ω' v m : ℂ) =
      (ω' (kpLocalSubgroupEmbedding D H v m) : ℂ) *
        (borelHalfModulus p ⟨kpLocalSubgroupEmbedding D H v m,
          hB (kpLocalSubgroupEmbedding D H v m).property⟩ : ℂ) :=
  rfl

private theorem kpAdeleEval_diag_localEmbedding (v w : V) (x : E v)
    {t : Fin r → Ideles K}
    (ht : p (D.localEmbedding v x) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)
    (i : Fin r) :
    kpAdeleEval w (t i : Adeles K) =
      (kpAdelicGLEval r w (p (D.localEmbedding v x))).val i i := by
  rw [kpAdelicGLEval_apply_val, ht, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
    Matrix.diagonal_apply_eq]

private theorem kpLocalEmbedding_diag_finite_integral (v : V)
    (hv : v ∈ kpNumberFieldTamePlaces n) (x : E v) (hx : x ∈ L v)
    {t : Fin r → Ideles K}
    (ht : p (D.localEmbedding v x) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t)
    (i : Fin r) (w : Langlands.Global.FinitePlace K) :
    (t i).val.2 w ∈ w.adicCompletionIntegers K := by
  have he := kpAdeleEval_diag_localEmbedding D v (.inl w) x ht i
  change (finitePlaceCompletionRingEquiv w).symm ((t i).val.2 w) = _ at he
  have hi : (finitePlaceCompletionRingEquiv w).symm ((t i).val.2 w) ∈ O (.inl w) := by
    rw [he]
    by_cases hw : (Sum.inl w : V) = v
    · subst v
      rw [kpAdelicGLEval_projection_localEmbedding_self]
      have h := ((D.mem_liftedLevel_iff _ _).mp hx).2
      rw [adelicTameLinearLevel, ite_eq_left hv, GeneralLinearGroup.mem_integralSubgroup] at h
      exact h.1 i i
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D hw]
      rw [Units.val_one, Matrix.one_apply_eq]
      exact (O (.inl w)).one_mem
  have h := ((finitePlaceCompletionRingEquiv_mem_integers_iff w _).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K w)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K w) _).trans
      (mem_kpNumberFieldIntegralRings_iff_norm w _).symm)).mpr hi
  rwa [RingEquiv.apply_symm_apply] at h

/-- The Borel half modulus is one on a lifted integral element supported at a tame
place, provided its adelic projection lies in the diagonal torus. -/
theorem borelHalfModulus_localEmbedding_eq_one (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    (x : E v) (hx : x ∈ L v) (ht : D.localEmbedding v x ∈ kpAdelicTorusPreimage D) :
    (borelHalfModulus p ⟨D.localEmbedding v x, kpAdelicTorusPreimage_le_borelPreimage D ht⟩ : ℂ)
      = 1 := by
  obtain ⟨t, hpt⟩ := mem_borelTorusPreimage_iff.mp ht
  have hptInv : p (D.localEmbedding v x⁻¹) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t⁻¹ := by
    rw [map_inv, map_inv, hpt, map_inv]
  have hfin (i : Fin r) : (ideleProductEquiv K (t i)).2 ∈ IdeleAbsoluteValue.allIntegral K :=
    ⟨fun w => kpLocalEmbedding_diag_finite_integral D v hv x hx hpt i w,
      fun w => kpLocalEmbedding_diag_finite_integral D v hv x⁻¹ (inv_mem hx) hptInv i w⟩
  have hinf (i : Fin r) (w : Langlands.Global.InfinitePlace K) : (t i).val.1 w = 1 := by
    have hw : (Sum.inr w : V) ≠ v := by
      rintro rfl
      exact hv
    have he := kpAdeleEval_diag_localEmbedding D v (.inr w) x hpt i
    change (t i).val.1 w = _ at he
    rw [kpAdelicGLEval_projection_localEmbedding_of_ne D hw, Units.val_one, Matrix.one_apply_eq]
      at he
    exact he
  have habs (i : Fin r) : ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) = 1 := by
    rw [IdeleAbsoluteValue.coe_full]
    have hnorm (w : Langlands.Global.FinitePlace K) : ‖(t i).val.2 w‖ = 1 :=
      IdeleAbsoluteValue.norm_eq_one_of_mem_allIntegral K _ (hfin i) w
    simp only [hinf, norm_one, one_pow, Finset.prod_const_one, hnorm, finprod_one, one_mul]
  rw [borelHalfModulus_of_map_eq_diagonal _ hpt]
  simp [habs]

/-- Triviality of the adelic character on the local integral torus also gives triviality
of its local restriction with the Borel half modulus. -/
theorem kpLocalSphericalCharacter_eq_one (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (v : V) (hv : v ∈ kpNumberFieldTamePlaces n)
    (hω : ∀ m ∈ L v ⊓ H v, ∀ h : kpAdelicLocalProduct D H,
      (h : D.cocycle.Extension) = D.localEmbedding v m → ω' h = 1)
    (m : H v) (hm : (m : E v) ∈ L v) : kpLocalSphericalCharacter D H hB ω' v m = 1 := by
  let e := kpLocalSubgroupEmbedding D H v m
  apply Units.ext
  change (ω' e : ℂ) * (borelHalfModulus p ⟨e, hB e.property⟩ : ℂ) = 1
  rw [hω m ⟨hm, m.property⟩ e rfl]
  have ht := hT e.property
  exact one_mul _ |>.trans (borelHalfModulus_localEmbedding_eq_one D v hv m hm ht)

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in Filter.cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

set_option maxHeartbeats 600000 in
/-- At a tame place the spherical vector for the local restriction of the inducing
character satisfies the normalized spherical vector laws. -/
theorem isKPNormalizedSphericalVector_kpLocalSphericalVector
    (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
    (v : V) (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H v ≤ Q v)
    (hω : ∀ m ∈ L v ⊓ H v, ∀ h : kpAdelicLocalProduct D H,
      (h : D.cocycle.Extension) = D.localEmbedding v m → ω' h = 1) :
    IsKPNormalizedSphericalVector D hOpen hπ hA σ hσ H hB ω' v
      (kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)) := by
  let := D.adelicTopology
  let χ := kpLocalSphericalCharacter D H hB ω' v
  have hχ := kpLocalSphericalCharacter_eq_one D H hB ω' hT v hv hω
  have hmul := kpLocalSphericalVector_mul D hA v χ hv hH hχ
  refine ⟨?_, kpLocalSphericalVector_one D hA v χ hv hH hχ, ?_, ?_⟩
  · intro g k hk
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using hmul 1 1 ⟨k, hk⟩ g
  · intro m hm h he g
    have he' : h = kpLocalSubgroupEmbedding D H v ⟨m, hm⟩ := Subtype.ext he
    subst h
    simpa only [χ, coe_kpLocalSphericalCharacter, Subgroup.coe_one, mul_one] using
      hmul ⟨m, hm⟩ 1 1 g
  · intro u a b hab X he g
    have hu := mem_kpLocalLiftedUnipotent_of_localEmbedding_eq D hA v hab
      ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).isUnipotentLift hab) he
    simpa only [Subgroup.coe_one, one_mul, mul_one, map_one, Units.val_one] using
      hmul 1 ⟨u, hu⟩ 1 g

end AdelicCharacter

end Langlands.KazhdanPatterson
