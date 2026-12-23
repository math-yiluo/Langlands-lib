import Langlands.Endoscopy.Rigid.Global.PlaceRatios
import Langlands.Endoscopy.Rigid.Global.LocalPairing

/-! # The degree minus one cycle for the identity of the finite band

Kaletha, *Global rigid inner forms*, §§3.2–3.3. We pair the translates of
`Ψ(id)` with the power kernel on the functions modulo constants.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Numerator

private theorem prod_num_eq_one {A : Type*} [CommGroup A] {T : Type*} [Fintype T]
    {n : ℕ+} {a : A} (ha : a ^ (n : ℕ) = 1) (f : T → AddCircle (1 : ℚ))
    (hf : ∀ t, (n : ℕ) • f t = 0) (hs : ∑ t, f t = 0) :
    ∏ t, a ^ num n (f t) = 1 := by
  rw [Finset.prod_pow_eq_pow_sum]
  refine (Numerator.pow_eq ha (n := n) (b := 0) ?_).trans (pow_zero _)
  rw [map_sum, map_zero]
  exact (Finset.sum_congr rfl fun t _ => fraction_num (hf t)).trans hs

private theorem prod_eq_one_of_cosets {Q D A : Type*} [Group Q] [Group D]
    [Fintype Q] [Fintype D] [CommGroup A] (j : D →* Q) (hj : Function.Injective j)
    (f : Q → A) (h : ∀ q, ∏ d, f (q * j d) = 1) : ∏ q, f q = 1 := by
  classical
  let _ : Fintype (Q ⧸ j.range) := Fintype.ofFinite _
  rw [← Finset.prod_fiberwise Finset.univ (QuotientGroup.mk (s := j.range)) f]
  apply Finset.prod_eq_one
  intro w _
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
  refine Eq.trans ?_ (h q)
  symm
  refine Finset.prod_bij (fun d _ => q * j d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Eq.symm (QuotientGroup.eq.mpr ?_)⟩
    rw [inv_mul_cancel_left]
    exact ⟨d, rfl⟩
  · exact fun _ _ _ _ h' => hj (mul_left_cancel h')
  · intro r hr
    obtain ⟨d, hd⟩ := QuotientGroup.eq.mp (Finset.mem_filter.mp hr).2.symm
    exact ⟨d, Finset.mem_univ _, by rw [hd, mul_inv_cancel_left]⟩

universe u

namespace Index

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F

/-- Root-of-unity ratios on the places over `S`. -/
abbrev RootRatios := ↥(powerKernel (i.PlaceRatios ι) i.level.order.val)

instance (priority := high) : SMul Γ (i.RootRatios ι) :=
  (inferInstance : MulDistribMulAction Γ (i.RootRatios ι)).toMulAction.toSMul

variable {ι i}

theorem RootRatios.pow (x : i.RootRatios ι) (a b : i.PlacesAbove ι) :
    x.val.val a b ^ i.level.order.val = 1 := by
  have h : x.val ^ i.level.order.val = 1 := x.property
  exact congrArg (fun y : i.PlaceRatios ι => y.val a b) h

theorem placeAt_mul_incl (q : i.level.Quot) (v : ↥i.places) (d : (i.atPlace ι v.val).Quot) :
    i.placeAt ι (q * i.incl ι v.val d) v = i.placeAt ι q v := by
  have hd : i.incl ι v.val d ∈ MulAction.stabilizer i.level.Quot (i.liftPlace ι v.val) := by
    rw [stabilizer_liftPlace]
    exact ⟨d, rfl⟩
  simp only [placeAt, mul_smul, MulAction.mem_stabilizer_iff.mp hd]

/-- Evaluate the translate by `q` of the identity cycle on the ratios `x`,
using `b` as reference place. -/
def identityValue (b : i.PlacesAbove ι) (q : i.level.Quot) (x : i.RootRatios ι) (φ : M ι i) : Kˣ :=
  ∏ v : ↥i.places, x.val.val (i.placeAt ι q v) b ^ num i.level.order (φ.val v.val q)

theorem identityValue_add (b : i.PlacesAbove ι) (q : i.level.Quot) (x : i.RootRatios ι)
    (φ ψ : M ι i) : identityValue b q x (φ + ψ) = identityValue b q x φ * identityValue b q x ψ := by
  unfold identityValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [← pow_add]
  apply Numerator.pow_eq (x.pow _ _)
  rw [map_add, fraction_num ((φ + ψ).property.2.1 _ _), fraction_num (φ.property.2.1 _ _),
    fraction_num (ψ.property.2.1 _ _)]
  rfl

theorem identityValue_change (b c : i.PlacesAbove ι) (q : i.level.Quot) (x : i.RootRatios ι)
    (φ : M ι i) : identityValue b q x φ = identityValue c q x φ := by
  have h := prod_num_eq_one (n := i.level.order) (x.pow b c)
    (fun v : ↥i.places => φ.val v.val q) (fun v => φ.property.2.1 v.val q)
    ((Finset.sum_coe_sort i.places fun v => φ.val v q).trans (φ.property.2.2.2 q))
  unfold identityValue
  refine Eq.trans (mul_one _).symm ?_
  rw [← h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [← mul_pow, PlaceRatios.ratio]

/-- The homomorphism given by one translate of the identity cycle. -/
def identityMap (b : i.PlacesAbove ι) (q : i.level.Quot) : i.RootRatios ι →* LevelPoints ι i K where
  toFun x := LevelPoints.ofEval (identityValue b q x) (by
    have h := identityValue_add b q x 0 0
    rw [add_zero] at h
    exact mul_left_cancel ((mul_one _).trans h).symm) (identityValue_add b q x)
  map_one' := by
    apply LevelPoints.ext
    intro φ
    change identityValue b q 1 φ = 1
    exact Finset.prod_eq_one fun _ _ => one_pow _
  map_mul' x y := by
    apply LevelPoints.ext
    intro φ
    change identityValue b q (x * y) φ = identityValue b q x φ * identityValue b q y φ
    unfold identityValue
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => mul_pow _ _ _

theorem identityMap_eval (b : i.PlacesAbove ι) (q : i.level.Quot) (x : i.RootRatios ι)
    (φ : M ι i) : (identityMap b q x).eval φ = identityValue b q x φ := rfl

theorem identityMap_smul (b : i.PlacesAbove ι) (σ : Γ) (q : i.level.Quot) (x : i.RootRatios ι) :
    identityMap b (i.quotient σ * q) (σ • x) = σ • identityMap b q x := by
  apply LevelPoints.ext
  intro φ
  rw [LevelPoints.smul_eval, identityMap_eval, identityMap_eval,
    identityValue_change b (i.shift ι (i.quotient σ)⁻¹ b) q x]
  unfold identityValue
  rw [Finset.smul_prod']
  apply Finset.prod_congr rfl
  intro v _
  have hv : (σ • x).val = σ • x.val := rfl
  rw [hv, PlaceRatios.smul_val, shift_placeAt, inv_mul_cancel_left,
    M.smul_val, inv_inv, smul_pow']
  rfl

theorem identityMap_norm (b : i.PlacesAbove ι) (x : i.RootRatios ι) :
    ∏ q, identityMap b q x = 1 := by
  apply LevelPoints.ext
  intro φ
  let e : LevelPoints ι i K →* Kˣ := ⟨⟨fun z => z.eval φ, rfl⟩, fun _ _ => rfl⟩
  change e (∏ q, identityMap b q x) = 1
  rw [map_prod]
  change ∏ q, identityValue b q x φ = 1
  unfold identityValue
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro v _
  apply prod_eq_one_of_cosets (i.incl ι v.val) (i.incl_injective ι v.val)
  intro q
  simp only [placeAt_mul_incl]
  exact prod_num_eq_one (n := i.level.order) (x.pow _ _)
    (fun d => φ.val v.val (q * i.incl ι v.val d)) (fun _ => φ.property.2.1 _ _)
    (φ.property.2.2.1 v.val q)

/-- The translated cycle `Ψ(id)` as a pairing for the unbalanced product. -/
def identityPairing (b : i.PlacesAbove ι) :
    CupPairing i.quotient (i.RootRatios ι) (LevelPoints ι i K) where
  pair := identityMap b
  equivariant := identityMap_smul b
  norm := identityMap_norm b

theorem identityPairing_change (b c : i.PlacesAbove ι) :
    identityPairing b = identityPairing c := by
  have h : identityMap b = identityMap c := funext fun q =>
    MonoidHom.ext fun x => LevelPoints.ext fun φ => identityValue_change b c q x φ
  simp only [identityPairing, h]

end Index
end Langlands.Endoscopy.Rigid.Global
