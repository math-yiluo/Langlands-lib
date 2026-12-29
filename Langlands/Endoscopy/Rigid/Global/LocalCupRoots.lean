import Langlands.Endoscopy.Rigid.Global.TateLocalCoordinate
import Langlands.Endoscopy.Rigid.Global.LocalCupWeights
import Langlands.Endoscopy.Rigid.TorusLevelSplitting

/-! # The finite cup product in local units -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.LocalCup

open Galois GaloisCohomology Numerator LevelPoints Filter

universe u

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F} {v : Place F}

local notation "K" => AlgebraicClosure (Completion v)
local notation "Q" => i.level.Quot
local notation "S" => {u // u ∈ i.places}
local notation "Γ" => Gal(K/Completion v)
local notation "n" => i.level.order.val
local notation "p" => res ι i v
local notation "V" => i.PlacesAbove ι
local notation "I" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (embedding ι v)))
local notation "π" => i.readIdele ι v

attribute [local instance] quotientIdeleAction
set_option maxHeartbeats 800000

variable (ι i v) in
/-- The inhomogeneous differential in translated table coordinates. -/
def cob (h : Γ → Table i v) (σ τ : Γ) : Table i v :=
  translate ι i v σ (h τ) * h σ / h (σ * τ)

theorem cob_apply (h : Γ → Table i v) (σ τ : Γ) (q : Q) (u : S) :
    cob ι i v h σ τ q u = (σ • h τ ((p σ)⁻¹ * q) u) * h σ q u / h (σ * τ) q u := rfl

theorem cob_mul (h k : Γ → Table i v) (σ τ : Γ) :
    cob ι i v (h * k) σ τ = cob ι i v h σ τ * cob ι i v k σ τ := by
  funext q u
  simp only [cob_apply, Pi.mul_apply, smul_mul', div_mul_div_comm]
  ac_rfl

theorem cob_div (h k : Γ → Table i v) (σ τ : Γ) :
    cob ι i v (h / k) σ τ = cob ι i v h σ τ / cob ι i v k σ τ := by
  funext q u
  simp only [cob_apply, Pi.div_apply, smul_div']
  rw [div_mul_div_comm, div_div_div_comm]

theorem cob_pow {h : Γ → Table i v} (hh : ∀ σ q u, h σ q u ^ n = 1)
    (σ τ : Γ) (q : Q) (u : S) : cob ι i v h σ τ q u ^ n = 1 := by
  rw [cob_apply, div_pow, mul_pow, ← smul_pow', hh, hh, hh, smul_one, one_mul, div_one]

variable (ι i v) in
theorem lc_translate (x : Table i v) : IsLocallyConstant (fun σ : Γ => translate ι i v σ x) := by
  have hu (z : Kˣ) : IsLocallyConstant fun σ : Γ => σ • z :=
    (isLocallyConstant_apply (unitsModule (Completion v) K) (Additive.ofMul z)).comp Additive.toMul
  have hp : IsLocallyConstant p := i.locallyConstant_quotient.comp_continuous (decomp ι v).continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hh : ∀ᶠ τ in nhds σ, ∀ q u, τ • x q u = σ • x q u :=
    eventually_all.mpr fun q => eventually_all.mpr fun u => (hu _).eventually_eq σ
  filter_upwards [hp.eventually_eq σ, hh] with τ ht he
  funext q u
  rw [translate, translate, ht, he]

variable (i v) in
/-- Choose roots in the local algebraic closure. -/
def root (a : Kˣ) : Kˣ := (exists_pow_eq_of_isSepClosed i.level.order a).choose

theorem root_pow (i : Index F) (a : Kˣ) : root i v a ^ i.level.order.val = a :=
  (exists_pow_eq_of_isSepClosed i.level.order a).choose_spec

variable (v) (c : i.TateCocycle ι) (b : i.PlacesAbove ι)

/-- Roots of the entries whose ratios are the images of the roots used for the global cup. -/
def entry (a r : Q) (x : V) : Kˣ :=
  I ((c.ratioComponent.lift.root a r).val x b) * root i v (π ((c (a,r)).val b))

theorem entry_pow (a r : Q) (x : V) : entry v c b a r x ^ n = π ((c (a,r)).val x) := by
  have h := congrArg (fun z : i.PlaceRatios ι => z.val x b) (c.ratioComponent.lift_pow a r)
  change (c.ratioComponent.lift.root a r).val x b ^ n =
    Units.map (algebraMap i.field (AlgebraicClosure F)).toMonoidHom ((c (a,r)).ratio x b) at h
  rw [entry, mul_pow, ← map_pow, root_pow, h, ← readIdele_principal, TateValue.ratio_spec,
    map_div, div_mul_cancel]

theorem entry_ratio (a r : Q) (x y : V) :
    I ((c.ratioComponent.lift.root a r).val x y) = entry v c b a r x / entry v c b a r y := by
  rw [entry, entry, mul_div_mul_right_eq_div, ← map_div]
  apply congrArg I
  rw [eq_div_iff_mul_eq', PlaceRatios.ratio]

/-- The mixed differential, before passing from functions to ratios. -/
def delta (σ : Γ) (a r : Q) (x : V) : Kˣ :=
  (σ • entry v c b a r (i.shift ι (p σ)⁻¹ x)) * entry v c b (p σ) (a*r) x /
    (entry v c b (p σ*a) r x * entry v c b (p σ) a x)

theorem delta_pow (σ : Γ) (a r : Q) (x : V) : delta v c b σ a r x ^ n = 1 := by
  rw [delta, div_pow, mul_pow, mul_pow, ← smul_pow', entry_pow, entry_pow, entry_pow, entry_pow,
    div_eq_one, ← readIdele_smul, ← map_mul, ← map_mul]
  exact congrArg (fun z : i.TateValue ι => π (z.val x)) (c.cocycle (p σ) a r).symm

theorem delta_ratio (σ : Γ) (a r : Q) (x y : V) :
    I ((c.ratioComponent.lift.delta (decomp ι v σ) a r).val.val x y) =
      delta v c b σ a r x / delta v c b σ a r y := by
  let d := c.ratioComponent.lift
  change I (((decomp ι v σ • d.root a r).val x y * (d.root (p σ) (a*r)).val x y) /
    ((d.root (p σ*a) r).val x y * (d.root (p σ) a).val x y)) = _
  have he (z : (AlgebraicClosure F)ˣ) : I (decomp ι v σ • z) = σ • I z :=
    Units.ext (decompositionHom_apply (embedding ι v) σ z)
  dsimp only [d]
  rw [PlaceRatios.smul_val, map_div, map_mul, map_mul, he,
    entry_ratio v c b, entry_ratio v c b, entry_ratio v c b, entry_ratio v c b,
    smul_div', div_mul_div_comm, div_mul_div_comm, div_div_div_comm]
  rfl

/-- Index the last variable of the differential by the output of the translation. -/
def raw (σ τ : Γ) : Table i v :=
  fun q u => delta v c b σ (p τ) ((p σ * p τ)⁻¹ * q) (i.placeAt ι q u)

theorem weight_raw (σ τ : Γ) (φ : M ι i) :
    (extendEquiv ι i v ((c.ratioComponent.lift.finiteCup b).val
      (decomp ι v σ, decomp ι v τ))).eval φ = weight ι i v φ (raw v c b σ τ) := by
  let a := p σ * p τ
  let d := c.ratioComponent.lift.delta (decomp ι v σ) (p τ)
  let z (q : Q) := delta v c b σ (p τ) (a⁻¹ * q) b
  let y : Table i v := fun q _ => z q
  have hy : weight ι i v φ y = 1 := weight_column φ z (fun _ => delta_pow _ _ _ _ _ _ _)
  let e : LevelPoints ι i (AlgebraicClosure F) →* (AlgebraicClosure F)ˣ :=
    ⟨⟨fun x => x.eval φ, rfl⟩, fun _ _ => rfl⟩
  change I (e (∏ r, identityMap b (a*r) (d r))) = _
  refine Eq.trans ?_ (show weight ι i v φ (raw v c b σ τ / y) = _ by rw [map_div, hy, div_one])
  rw [map_prod, map_prod, weight_apply]
  apply Fintype.prod_equiv (Equiv.mulLeft a)
  intro r
  change I (identityValue b (a*r) (d r) φ) = ∏ u : S,
    (delta v c b σ (p τ) (a⁻¹ * (a*r)) (i.placeAt ι (a*r) u) /
      delta v c b σ (p τ) (a⁻¹ * (a*r)) b) ^ num i.level.order (φ.val u.val (a*r))
  rw [identityValue, map_prod, inv_mul_cancel_left]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [map_pow]
  exact congrArg (· ^ num i.level.order (φ.val u.val (a*r)))
    (delta_ratio v c b σ (p τ) r _ b)

/-- The root cochain in table coordinates. -/
def contracted (σ : Γ) : Table i v :=
  fun q u => entry v c b (p σ) ((p σ)⁻¹ * q) (i.placeAt ι q u)

theorem lc_contracted : IsLocallyConstant (contracted v c b) := by
  have hp : IsLocallyConstant p := i.locallyConstant_quotient.comp_continuous (decomp ι v).continuous
  exact hp.comp (fun a q u => entry v c b a (a⁻¹ * q) (i.placeAt ι q u))

theorem cob_contracted (σ τ : Γ) (q : Q) (u : S) :
    cob ι i v (contracted v c b) σ τ q u = raw v c b σ τ q u *
      entry v c b (p σ) (p τ) (i.placeAt ι q u) := by
  rw [cob_apply, raw, delta, div_mul_eq_div_div, div_mul_cancel]
  simp only [contracted, map_mul, mul_inv_rev, shift_placeAt, mul_assoc, mul_inv_cancel_left]

end Langlands.Endoscopy.Rigid.Global.Index.LocalCup
