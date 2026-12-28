import Langlands.Endoscopy.Rigid.Global.FiniteCup
import Langlands.Endoscopy.Rigid.Global.TateRatios

/-! # Coordinates for the comparison of finite cups -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.CupTransition

open Galois Numerator

universe u

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i j : Index F}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F

/-- The split torus with one coordinate for each quotient element and base place. -/
abbrev Grid (i : Index F) := i.level.Quot → ↥i.places → Kˣ

/-- Semilinear translation in these coordinates. -/
def act (σ : Γ) : Grid i →* Grid i where
  toFun y q v := σ • y ((i.quotient σ)⁻¹ * q) v
  map_one' := funext fun _ => funext fun _ => smul_one σ
  map_mul' _ _ := funext fun _ => funext fun _ => smul_mul' σ _ _

omit [NumberField F] in
theorem act_apply (σ : Γ) (y : Grid i) (q : i.level.Quot) (v : ↥i.places) :
    act σ y q v = σ • y ((i.quotient σ)⁻¹ * q) v := rfl

omit [NumberField F] in
theorem act_mul (σ τ : Γ) (y : Grid i) : act (σ * τ) y = act σ (act τ y) := by
  funext q v
  simp only [act_apply, map_mul, mul_inv_rev, mul_assoc, mul_smul]

/-- Pull back a place ratio, using the same translate of the base point in each row. -/
def row (v₀ : ↥i.places) : i.PlaceRatios ι →* Grid i where
  toFun y q v := y.val (i.placeAt ι q v) (i.placeAt ι q v₀)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem row_smul (v₀ : ↥i.places) (σ : Γ) (y : i.PlaceRatios ι) :
    row v₀ (σ • y) = act σ (row v₀ y) := by
  funext q v
  simp only [row, MonoidHom.coe_mk, OneHom.coe_mk, PlaceRatios.smul_val,
    shift_placeAt, act_apply]

/-- Evaluate using chosen numerators. This is multiplicative in `y`, and additive in
`φ` when the coordinates are killed by the exponent. -/
def pairing (φ : M ι i) : Grid i →* Kˣ where
  toFun y := ∏ q, ∏ v : ↥i.places, y q v ^ num i.level.order (φ.val v.val q)
  map_one' := by simp
  map_mul' _ _ := by simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

theorem pairing_act (φ : M ι i) (σ : Γ) (y : Grid i) :
    pairing φ (act σ y) = σ • pairing (σ⁻¹ • φ) y := by
  simp only [pairing, MonoidHom.coe_mk, OneHom.coe_mk, Finset.smul_prod', M.smul_val, inv_inv]
  symm
  apply Fintype.prod_equiv (Equiv.mulLeft (i.quotient σ))
  intro q
  apply Finset.prod_congr rfl
  intro v _
  rw [show Equiv.mulLeft (i.quotient σ) q = i.quotient σ * q from rfl, act_apply, inv_mul_cancel_left, smul_pow']
  rfl

omit [NumberField F] in
theorem coord_pow {y : Grid i} (hy : y ^ i.level.order.val = 1)
    (q : i.level.Quot) (v : ↥i.places) : y q v ^ i.level.order.val = 1 :=
  congrArg (fun z : Grid i => z q v) hy

theorem pairing_add {y : Grid i} (hy : y ^ i.level.order.val = 1) (φ ψ : M ι i) :
    pairing (φ + ψ) y = pairing φ y * pairing ψ y := by
  simp only [pairing, MonoidHom.coe_mk, OneHom.coe_mk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_add]
  apply Numerator.pow_eq (coord_pow hy q v)
  rw [map_add, fraction_num ((φ + ψ).property.2.1 _ _), fraction_num (φ.property.2.1 _ _),
    fraction_num (ψ.property.2.1 _ _)]
  rfl

/-- Descent of torsion coordinates to a geometric band point. -/
def point (ι : PlaceEmbeddings F K) (y : Grid i) (hy : y ^ i.level.order.val = 1) :
    LevelPoints ι i K :=
  LevelPoints.ofEval (fun φ => pairing φ y) (by
    have h := pairing_add hy (0 : M ι i) 0
    rw [add_zero] at h
    exact mul_left_cancel ((mul_one _).trans h).symm) (pairing_add hy)

theorem point_eval {y : Grid i} {hy : y ^ i.level.order.val = 1} (φ : M ι i) :
    (point ι y hy).eval φ = pairing φ y := rfl

theorem pairing_row (v₀ : ↥i.places) (x : i.RootRatios ι) (φ : M ι i) :
    pairing φ (row v₀ x.val) = 1 := by
  let b := i.placeAt ι 1 v₀
  let e : LevelPoints ι i K →* Kˣ := ⟨⟨fun z => z.eval φ, rfl⟩, fun _ _ => rfl⟩
  rw [← map_one e, ← identityMap_norm b x, map_prod]
  exact Finset.prod_congr rfl fun q _ => identityValue_change (i.placeAt ι q v₀) b q x φ

/-- The argument in the last slot of the cup, reindexed by the output row. -/
def column (v₀ : ↥i.places) (q : i.level.Quot) (f : i.level.Quot → i.PlaceRatios ι) :
    Grid i := fun r => row v₀ (f (q⁻¹ * r)) r

theorem pairing_column (v₀ : ↥i.places) (b : i.PlacesAbove ι) (q : i.level.Quot)
    (f : i.level.Quot → i.RootRatios ι) (φ : M ι i) :
    pairing φ (column v₀ q (fun r => (f r).val)) =
      ((identityPairing b).contract q f).eval φ := by
  let e : LevelPoints ι i K →* Kˣ := ⟨⟨fun z => z.eval φ, rfl⟩, fun _ _ => rfl⟩
  symm
  change e (∏ r, identityMap b (q * r) (f r)) = _
  rw [map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft q)
  intro r
  simp only [column, show Equiv.mulLeft q r = q * r from rfl, inv_mul_cancel_left]
  exact identityValue_change b (i.placeAt ι (q * r) v₀) (q * r) (f r) φ

/-- Contract a two-cochain along its last variable. -/
def beta (v₀ : ↥i.places) (d : i.RatioLift ι) (q : i.level.Quot) : Grid i :=
  column v₀ q (d.root q)

/-- The coordinates of the finite cup before passing to band points. -/
def raw (v₀ : ↥i.places) (d : i.RatioLift ι) (σ τ : Γ) : Grid i :=
  column v₀ (i.quotient σ * i.quotient τ) (fun r => (d.delta σ (i.quotient τ) r).val)

theorem raw_pow (v₀ : ↥i.places) (d : i.RatioLift ι) (σ τ : Γ) :
    raw v₀ d σ τ ^ i.level.order.val = 1 := by
  funext q v
  exact RootRatios.pow (d.delta σ (i.quotient τ) ((i.quotient σ * i.quotient τ)⁻¹ * q))
    (i.placeAt ι q v) (i.placeAt ι q v₀)

theorem pairing_raw (v₀ : ↥i.places) (d : i.RatioLift ι) (b : i.PlacesAbove ι)
    (σ τ : Γ) (φ : M ι i) :
    pairing φ (raw v₀ d σ τ) = ((d.finiteCup b).val (σ, τ)).eval φ :=
  pairing_column v₀ b _ (d.delta σ (i.quotient τ)) φ

/-- The differential of `beta` has one extra factor, the row of the roots. -/
theorem raw_eq (v₀ : ↥i.places) (d : i.RatioLift ι) (σ τ : Γ) :
    raw v₀ d σ τ = (act σ (beta v₀ d (i.quotient τ)) * beta v₀ d (i.quotient σ)) /
      (beta v₀ d (i.quotient (σ * τ)) * row v₀ (d.root (i.quotient σ) (i.quotient τ))) := by
  funext q v
  simp only [raw, column, KummerLift.delta, map_div, map_mul, row_smul, Pi.div_apply,
    Pi.mul_apply, beta, act_apply, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Include a place in the larger set. -/
def upPlace (h : i ≤ j) (v : ↥i.places) : ↥j.places := ⟨v.val, h.2 v.property⟩

/-- Take the product over each fibre with the change of exponent. -/
def push (h : i ≤ j) : Grid j →* Grid i where
  toFun y q v := transitionMaps h.1 (fun r => y r (upPlace h v)) q
  map_one' := by
    funext q v
    exact congrFun (show (transitionMaps h.1 1 : i.level.Quot → Kˣ) = 1 from map_one _) q
  map_mul' y z := by
    funext q v
    exact congrFun (map_mul (transitionMaps h.1) (fun r => y r (upPlace h v))
      (fun r => z r (upPlace h v))) q

theorem push_apply (h : i ≤ j) (y : Grid j) (q : i.level.Quot) (v : ↥i.places) :
    push h y q v = ∏ r ∈ fibre h.1 q, y r (upPlace h v) ^
      (j.level.order.val / i.level.order.val) := rfl

theorem push_act (h : i ≤ j) (σ : Γ) (y : Grid j) :
    push h (act σ y) = act σ (push h y) := by
  funext q v
  exact congrFun (transitionMaps_smul h.1 σ (fun r => y r (upPlace h v))) q

/-- The product on coordinates is adjoint to inflation of characters on torsion. -/
theorem pairing_push (h : i ≤ j) {y : Grid j} (hy : y ^ j.level.order.val = 1)
    (φ : M ι i) : pairing φ (push h y) = pairing (inflate ι h φ) y := by
  classical
  simp only [pairing, MonoidHom.coe_mk, OneHom.coe_mk, push_apply, ← Finset.prod_pow]
  conv_rhs => rw [← Finset.prod_fiberwise Finset.univ (quotMap h.1)]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [← (mem_fibre h.1 q r).mp hr]
  refine Finset.prod_of_injOn (upPlace h) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro v _ w _ he
    exact Subtype.ext (congrArg (fun u : ↥j.places => u.val) he)
  · intro w _ hw
    have ho : w.val ∉ i.places := fun hv => hw ⟨⟨_, hv⟩, Finset.mem_univ _, rfl⟩
    refine (Numerator.pow_eq (coord_pow hy r w) (b := 0) ?_).trans (pow_zero _)
    rw [fraction_num ((inflate ι h φ).property.2.1 _ _), map_zero, inflate_apply,
      φ.property.1 _ ho]
  · intro v _
    rw [← pow_mul]
    apply Numerator.pow_eq (coord_pow hy r (upPlace h v))
    rw [fraction_scale h.1.2, fraction_num (φ.property.2.1 _ _),
      fraction_num ((inflate ι h φ).property.2.1 _ _), inflate_apply]
    rfl

section Descent

open GaloisCohomology Filter _root_.Topology

/-- A linear combination of the distinct embeddings of the larger field. -/
private def average (f : j.level.Quot → Grid i) (v : ↥i.places) (x : j.field)
    (q : i.level.Quot) : K := ∑ r, (f r q v : K) * (j.galEquiv r x : K)

private theorem exists_average (f : j.level.Quot → Grid i) (v : ↥i.places) :
    ∃ x : j.field, average f v x 1 ≠ 0 := by
  let e : j.level.Quot → j.field →ₐ[F] K := fun r =>
    j.field.val.comp (j.galEquiv r).toAlgHom
  have he : Function.Injective e := by
    intro r s h
    apply j.galEquiv.injective
    ext x
    exact DFunLike.congr_fun h x
  have hl := (linearIndependent_toLinearMap F j.field K).comp _ he
  rw [Fintype.linearIndependent_iff] at hl
  by_contra! hz
  apply (f 1 1 v).ne_zero
  apply hl (fun r => (f r 1 v : K)) _ 1
  apply LinearMap.ext
  intro x
  simp only [Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.zero_apply]
  exact hz x

private theorem average_act (f : j.level.Quot → Grid i)
    (hf : ∀ (σ : Γ) r, f (j.quotient σ * r) = f (j.quotient σ) * act σ (f r))
    (v : ↥i.places) (x : j.field) (σ : Γ) (q : i.level.Quot) :
    (f (j.quotient σ) q v : K) * σ (average f v x ((i.quotient σ)⁻¹ * q)) =
      average f v x q := by
  unfold average
  rw [map_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (j.quotient σ))
  intro r
  change _ = (f (j.quotient σ * r) q v : K) * (j.galEquiv (j.quotient σ * r) x : K)
  rw [hf, Pi.mul_apply, Pi.mul_apply, Units.val_mul, act_apply, map_mul, map_mul,
    AlgEquiv.mul_apply, mul_assoc]
  congr 2
  exact (quotientEquivGal_mk_apply j.level.subgroup σ _).symm

/-- Hilbert 90 with translated indices. The cocycle is given on a finite quotient
but the scalar action is that of the absolute group. -/
theorem grid_hilbert90 (f : j.level.Quot → Grid i)
    (hf : ∀ (σ : Γ) r, f (j.quotient σ * r) = f (j.quotient σ) * act σ (f r)) :
    ∃ g : Grid i, ∀ σ : Γ, f (j.quotient σ) * act σ g = g := by
  choose x hx using exists_average f
  have hn (q : i.level.Quot) (v : ↥i.places) : average f v (x v) q ≠ 0 := by
    obtain ⟨σ, hσ⟩ : ∃ σ : Γ, i.quotient σ = q := QuotientGroup.mk_surjective q
    rw [← average_act f hf v (x v) σ q, hσ, inv_mul_cancel]
    exact mul_ne_zero (Units.ne_zero _) ((map_ne_zero σ).mpr (hx v))
  refine ⟨fun q v => Units.mk0 _ (hn q v), fun σ => ?_⟩
  funext q v
  exact Units.ext (average_act f hf v (x v) σ q)

omit [NumberField F] in
private theorem grid_root (g : Grid i) : ∃ z : Grid i, z ^ i.level.order.val = g := by
  have root (a : Kˣ) : ∃ b : Kˣ, b ^ i.level.order.val = a := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) i.level.order.pos
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by rw [← hb, zero_pow i.level.order.pos.ne'])
    exact ⟨Units.mk0 b hb0, Units.ext (by simpa using hb)⟩
  choose z hz using fun q v => root (g q v)
  exact ⟨z, funext fun q => funext (hz q)⟩

private theorem locallyConstant_act (y : Grid i) : IsLocallyConstant fun σ : Γ => act σ y := by
  have hu (z : Kˣ) : IsLocallyConstant fun σ : Γ => σ • z :=
    (isLocallyConstant_apply (unitsModule F K) (Additive.ofMul z)).comp Additive.toMul
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hh : ∀ᶠ τ in 𝓝 σ, ∀ q v, τ • y q v = σ • y q v :=
    eventually_all.mpr fun q => eventually_all.mpr fun v => (hu _).eventually_eq σ
  filter_upwards [i.locallyConstant_quotient.eventually_eq σ, hh] with τ h₁ h₂
  funext q v
  rw [act_apply, act_apply, h₁, h₂]

/-- The differential of a grid cochain. -/
def diff (e : Γ → Grid i) (σ τ : Γ) : Grid i := e σ * act σ (e τ) / e (σ * τ)

/-- If the differential is torsion then the cochain can be made torsion, without
altering its differential, by multiplying it by a coboundary. -/
theorem correct (e : j.level.Quot → Grid i)
    (he : ∀ σ τ, diff (e ∘ j.quotient) σ τ ^ i.level.order.val = 1) :
    ∃ b : Γ → Grid i, IsLocallyConstant b ∧ (∀ σ, b σ ^ i.level.order.val = 1) ∧
      ∀ σ τ, diff b σ τ = diff (e ∘ j.quotient) σ τ := by
  let f := fun r => e r ^ i.level.order.val
  have hf (σ : Γ) (r : j.level.Quot) : f (j.quotient σ * r) = f (j.quotient σ) * act σ (f r) := by
    obtain ⟨τ, rfl⟩ : ∃ τ : Γ, j.quotient τ = r := QuotientGroup.mk_surjective r
    have h := he σ τ
    rw [diff, Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul,
      div_pow, mul_pow, ← map_pow, div_eq_one] at h
    exact h.symm
  obtain ⟨g, hg⟩ := grid_hilbert90 f hf
  obtain ⟨z, hz⟩ := grid_root g
  refine ⟨fun σ => e (j.quotient σ) * act σ z / z, ?_, fun σ => ?_, fun σ τ => ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [j.locallyConstant_quotient.eventually_eq σ,
      (locallyConstant_act z).eventually_eq σ] with τ h₁ h₂
    rw [h₁, h₂]
  · rw [div_pow, mul_pow, ← map_pow, hz, div_eq_one]
    exact hg σ
  · simp only [diff, Function.comp_apply, map_div, map_mul, act_mul]
    rw [div_mul_div_comm, div_div_div_comm, mul_mul_mul_comm, mul_div_mul_comm,
      mul_div_cancel_right, mul_div_cancel_left, mul_div_cancel_right]

end Descent

end Langlands.Endoscopy.Rigid.Global.Index.CupTransition
