import Langlands.Endoscopy.Rigid.Global.LocalCupRoots

/-! # Shapiro comparison and the cochain in roots of unity -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.LocalCup

open Galois LevelPoints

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
local notation "π" => i.readIdele ι v
local notation "l" => i.atPlace ι v
local notation "j" => i.incl ι v
local notation "D" => Level.Quot (i.atPlace ι v)

attribute [local instance] quotientIdeleAction localIdeleAction
set_option maxHeartbeats 800000

private theorem in_range (q : Q) (u : Place F) (s : TateSection (i.incl ι u))
    (h : s.rep (q • i.liftPlace ι u) ∈ (i.incl ι u).range) : q ∈ (i.incl ι u).range := by
  have he := s.proj (q • i.liftPlace ι u)
  change QuotientGroup.mk (s.rep (q • i.liftPlace ι u)) =
    (QuotientGroup.mk (q * 1) : i.Above ι u) at he
  rw [mul_one] at he
  have hm := QuotientGroup.eq.mp he
  exact ((i.incl ι u).range.mul_mem_cancel_left ((i.incl ι u).range.inv_mem h)).mp hm

/-- On the diagonal used for the cup product, the sole surviving component of
the induced family is the local fundamental cochain in the identity coset. -/
theorem shapiro_entry (σ : Γ) (q : Q) (u : Place F) (hu : u ∈ i.places) :
    π ((i.tateSection ι u).two (i.tateLocal ι u) (p σ) ((p σ)⁻¹ * q) (q • i.liftPlace ι u)) =
      spread ι i v (fundamentalMaps l (i.localUnit ι v) σ) q ⟨u,hu⟩ := by
  by_cases h : u = v ∧ q ∈ (j).range
  · obtain ⟨huv, d, hd⟩ := h
    subst v
    subst q
    have hfix : i.incl ι u d • i.liftPlace ι u = i.liftPlace ι u := by
      apply MulAction.mem_stabilizer_iff.mp
      rw [stabilizer_liftPlace]
      exact ⟨_, rfl⟩
    rw [spread_at (ι := ι) (i := i) _ d ⟨u,hu⟩ rfl, hfix, fundamentalMaps_apply]
    let a := (QuotientGroup.mk σ : (i.atPlace ι u).Quot)
    change i.readIdele ι u ((i.tateSection ι u).two (i.tateLocal ι u) (i.incl ι u a)
      ((i.incl ι u a)⁻¹ * i.incl ι u d) (QuotientGroup.mk 1)) = _
    rw [← map_inv, ← map_mul, TateSection.two_restrict]
    rfl
  · rw [spread_off _ _ _ h]
    by_contra hn
    rw [TateSection.two] at hn
    obtain ⟨e, hm⟩ := i.readIdele_support ι v u _ _ _ hn
    exact h ⟨e, by rw [← e]; exact in_range q u (i.tateSection ι u) hm⟩

variable (ι i v) in
/-- The contribution of roots of the comparison cochain from the idèle diagram. -/
def adjustment (B : Q → V → Kˣ) (σ : Γ) : Table i v :=
  fun q u => B (p σ) (i.placeAt ι q u) *
    (σ • B ((p σ)⁻¹ * q) (i.placeAt ι ((p σ)⁻¹ * q) u)) / B q (i.placeAt ι q u)

theorem lc_adjustment (B : Q → V → Kˣ) : IsLocallyConstant (adjustment ι i v B) := by
  have hp : IsLocallyConstant p := i.locallyConstant_quotient.comp_continuous (decomp ι v).continuous
  let C : Table i v := fun q u => B q (i.placeAt ι q u)
  have hl : IsLocallyConstant fun σ : Γ => (fun q u => B (p σ) (i.placeAt ι q u)) :=
    hp.comp (fun a q u => B a (i.placeAt ι q u))
  exact (hl.mul (lc_translate ι i v C)).div (IsLocallyConstant.const C)

private theorem cancel_adjustment {A : Type*} [CommGroup A] (a b c d e f : A) :
    (a * b / c) * (d * c / e) / (f * b / e) = a * d / f := by
  rw [div_mul_div_comm, show a*b*(d*c) = a*d*b*c by ac_rfl, mul_comm c e,
    mul_div_mul_right_eq_div, div_div_div_cancel_right, mul_div_mul_right_eq_div]

/-- The differential of the adjustment depends on the place alone, since the
terms involving the last argument of the cochain form a coboundary. -/
theorem cob_adjustment (B : Q → V → Kˣ) (σ τ : Γ) (q : Q) (u : S) :
    cob ι i v (adjustment ι i v B) σ τ q u =
      (σ • B (p τ) (i.placeAt ι ((p σ)⁻¹ * q) u)) * B (p σ) (i.placeAt ι q u) /
        B (p (σ * τ)) (i.placeAt ι q u) := by
  simp only [cob_apply, adjustment, smul_div', smul_mul', ← mul_smul, map_mul, mul_inv_rev,
    mul_assoc]
  exact cancel_adjustment _ _ _ _ _ _

variable (v) in
theorem exists_adjustment (c : i.TateCocycle ι) (hc : c.IsFundamental) (b : V) :
    ∃ B : Q → V → Kˣ, ∀ (σ : Γ) (q : Q) (u : S),
      contracted v c b σ q u ^ n = adjustment ι i v B σ q u ^ n *
        spread ι i v (fundamentalMaps l (i.localUnit ι v) σ) q u := by
  choose t ht using fun u => TateTower.entries_shapiro c hc u (i.tateSection ι u.val)
  refine ⟨fun a x => root i v (π (t x.1 a x.2)), fun σ q u => ?_⟩
  let a := p σ
  let r := a⁻¹ * q
  let w := q • i.liftPlace ι u.val
  have he := congrArg π (ht u a r w)
  have hw : a⁻¹ • w = r • i.liftPlace ι u.val := (mul_smul _ _ _).symm
  rw [show a*r = q from mul_inv_cancel_left a q, hw, map_mul, map_mul, map_mul] at he
  change π ((c (a,r)).val (i.placeAt ι q u)) * π (t u q w) =
    π (t u a w) * π (i.quotient (decomp ι v σ) • t u r (r • i.liftPlace ι u.val)) *
    π ((i.tateSection ι u.val).two (i.tateLocal ι u.val) a r w) at he
  rw [readIdele_smul, shapiro_entry σ q u.val u.property] at he
  rw [contracted, entry_pow, adjustment, div_pow, mul_pow, ← smul_pow', root_pow, root_pow,
    root_pow, div_mul_eq_mul_div, eq_div_iff_mul_eq']
  exact he

variable (ι i v) in
/-- Put the splitting of the local cocycle on the fibre of the chosen place. -/
def onFibre (α : Γ → LevelMaps l) (σ : Γ) : Table i v := spread ι i v (α σ)

theorem spread_pow (f : LevelMaps l) (q : Q) (u : S) :
    spread ι i v f q u ^ n = spread ι i v (f ^ n) q u := by
  by_cases h : u.val = v ∧ q ∈ (j).range
  · obtain ⟨hu,d,rfl⟩ := h
    rw [spread_at _ _ _ hu, spread_at _ _ _ hu]
    rfl
  · rw [spread_off _ _ _ h, spread_off _ _ _ h, one_pow]

theorem spread_const_cosets (a : Kˣ) (q : Q) (u : S) (d : (i.atPlace ι u.val).Quot) :
    spread ι i v (levelConstMap l a) (q * i.incl ι u.val d) u =
      spread ι i v (levelConstMap l a) q u := by
  rcases u with ⟨u,hu⟩
  by_cases he : u = v
  · subst u
    have hm : q * j d ∈ (j).range ↔ q ∈ (j).range :=
      (j).range.mul_mem_cancel_right (show j d ∈ (j).range from ⟨_, rfl⟩)
    by_cases hq : q ∈ (j).range
    · obtain ⟨e,rfl⟩ := hq
      rw [← map_mul, spread_at _ (e*d) ⟨v,hu⟩ rfl, spread_at _ e ⟨v,hu⟩ rfl]
      rfl
    · rw [spread_off _ _ _ (fun h => hq (hm.mp h.2)), spread_off _ _ _ (fun h => hq h.2)]
  · rw [spread_off _ _ _ (fun h => he h.1), spread_off _ _ _ (fun h => he h.1)]

theorem cob_onFibre (α : Γ → LevelMaps l) (σ τ : Γ) (f : levelR l) (a : Kˣ)
    (he : σ • α τ * (α (σ * τ))⁻¹ * α σ = f.val * levelConstMap l a) (q : Q) (u : S) :
    cob ι i v (onFibre ι i v α) σ τ q u =
      spread ι i v f.val q u * spread ι i v (levelConstMap l a) q u := by
  rw [cob_apply, onFibre, onFibre, onFibre]
  by_cases h : u.val = v ∧ q ∈ (j).range
  · obtain ⟨hu,d,rfl⟩ := h
    have hm : (p σ)⁻¹ * j d = j ((QuotientGroup.mk σ : D)⁻¹ * d) := by
      rw [map_mul, map_inv]
      rfl
    rw [hm, spread_at _ _ _ hu, spread_at _ _ _ hu, spread_at _ _ _ hu,
      spread_at _ _ _ hu, spread_at _ _ _ hu, div_eq_mul_inv, mul_right_comm]
    exact congrFun he d
  · have hm : ¬(u.val = v ∧ (p σ)⁻¹ * q ∈ (j).range) := by
      have hp : p σ ∈ (j).range := ⟨QuotientGroup.mk σ, rfl⟩
      exact fun he => h ⟨he.1, ((j).range.mul_mem_cancel_left ((j).range.inv_mem hp)).mp he.2⟩
    rw [spread_off _ _ _ hm, spread_off _ _ _ h, spread_off _ _ _ h,
      spread_off _ _ _ h, spread_off _ _ _ h, smul_one, mul_one, div_one]

end Langlands.Endoscopy.Rigid.Global.Index.LocalCup
