import Langlands.Endoscopy.Rigid.Global.LocalCupShapiro

/-! # Finite localization of the distinguished rigid class

The finite comparison in Kaletha, *Global rigid inner forms*, Corollary 3.3.8.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois LevelPoints Transgression

universe u

variable {F : Type u} [Field F] [NumberField F]
    {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F} {v : Place F}

local notation "K" => AlgebraicClosure (Completion v)
local notation "Q" => i.level.Quot
local notation "S" => {u // u ∈ i.places}
local notation "Γ" => Gal(K/Completion v)
local notation "n" => i.level.order.val
local notation "l" => i.atPlace ι v
local notation "P₀" => LevelPoints ι i (AlgebraicClosure F)

namespace Index.LocalCup

local notation "p" => res ι i v

set_option maxHeartbeats 800000

private theorem cancel_extra {A : Type*} [CommGroup A] (r e t f a : A) :
    r / (r * e / (t * (f * a)) * f) = t * a / e := by
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, div_eq_div_iff_mul_eq_mul]
  ac_rfl

variable {W : UExtension (Completion v) (AlgebraicClosure (Completion v))} (s : W.SectionDatum)
    (c : i.TateCocycle ι) (b : i.PlacesAbove ι)
    (B : i.level.Quot → i.PlacesAbove ι → (AlgebraicClosure (Completion v))ˣ)
    (α : Gal(AlgebraicClosure (Completion v)/Completion v) → LevelMaps (i.atPlace ι v))

/-- The root cochain divided by the Shapiro adjustment and the local splitting. -/
def comparison : Γ → Table i v :=
  contracted v c b / (adjustment ι i v B * onFibre ι i v α)

theorem lc_comparison (hα : IsLocallyConstant α) : IsLocallyConstant (comparison c b B α) :=
  (lc_contracted v c b).div ((lc_adjustment B).mul (hα.comp (spread ι i v)))

theorem comparison_pow
    (hB : ∀ (σ : Γ) (q : Q) (u : S),
      contracted v c b σ q u ^ n = adjustment ι i v B σ q u ^ n *
        spread ι i v (fundamentalMaps l (i.localUnit ι v) σ) q u)
    (hα : ∀ σ, α σ ^ n = fundamentalMaps l (i.localUnit ι v) σ)
    (σ : Γ) (q : Q) (u : S) : comparison c b B α σ q u ^ n = 1 := by
  change (contracted v c b σ q u / (adjustment ι i v B σ q u * spread ι i v (α σ) q u)) ^ n = 1
  rw [div_pow, mul_pow, spread_pow, hα, hB, div_self']

private theorem residual (σ τ : Γ) (f : levelR l) (a : Kˣ)
    (he : σ • α τ * (α (σ * τ))⁻¹ * α σ = f.val * levelConstMap l a) (q : Q) (u : S) :
    raw v c b σ τ q u / (cob ι i v (comparison c b B α) σ τ q u * spread ι i v f.val q u) =
      cob ι i v (adjustment ι i v B) σ τ q u * spread ι i v (levelConstMap l a) q u /
        entry v c b (p σ) (p τ) (i.placeAt ι q u) := by
  rw [comparison, cob_div, cob_mul, Pi.div_apply, Pi.div_apply, Pi.mul_apply, Pi.mul_apply,
    cob_contracted, cob_onFibre α σ τ f a he]
  exact cancel_extra _ _ _ _ _

private theorem weight_comparison (hs : s.IsLevelSplitting l α)
    (ht : ∀ σ q u, comparison c b B α σ q u ^ n = 1) (σ τ : Γ) (φ : M ι i) :
    weight ι i v φ (raw v c b σ τ) = weight ι i v φ (cob ι i v (comparison c b B α) σ τ) *
      evalU (localize ι i v φ) (levelProj l (s.ξ σ τ)) := by
  obtain ⟨f,a,hf,he⟩ := hs σ τ
  rw [← hf, ← weight_spread, ← map_mul, ← div_eq_one, ← map_div]
  apply weight_cosets
  · intro q u
    change (raw v c b σ τ q u / (cob ι i v (comparison c b B α) σ τ q u * spread ι i v f.val q u)) ^ n = 1
    have hx : spread ι i v f.val q u ^ n = 1 := by
      by_cases h : u.val = v ∧ q ∈ (i.incl ι v).range
      · obtain ⟨hu,d,rfl⟩ := h
        rw [spread_at _ _ _ hu]
        exact f.property d
      · rw [spread_off _ _ _ h, one_pow]
    rw [div_pow, mul_pow, cob_pow ht, hx, raw, delta_pow, mul_one, div_one]
  · intro q u d
    simp only [Pi.div_apply, Pi.mul_apply, residual c b B α σ τ f a he, cob_adjustment,
      ← mul_assoc, placeAt_mul_incl, spread_const_cosets]

private theorem continuous_point {h : Γ → Table i v} (hl : IsLocallyConstant h)
    (ht : ∀ σ q u, h σ q u ^ n = 1) : Continuous fun σ => point ι (h σ) (ht σ) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [hl.eventually_eq σ] with τ hτ
  apply (extendEquiv ι i v).injective
  apply LevelPoints.ext
  intro φ
  rw [extend_point, extend_point, hτ]

/-- Restriction of the actual finite cup and localization of a canonical section datum. -/
theorem compare (hc : c.IsFundamental) (hs : s.HasCanonicalClass (placeInvariant v)) :
    ∃ h : Γ → P₀, Continuous h ∧ ∀ σ τ,
      (c.ratioComponent.lift.finiteCup b).val (decomp ι v σ, decomp ι v τ) * h (σ * τ) =
        h σ * (decomp ι v σ • h τ) * proj ι i _ (geometricLocalization ι v (s.ξ σ τ)) := by
  obtain ⟨α, hα, hsplit, hpow⟩ := exists_isLevelSplitting_pow_eq (isLocalInvariant_placeInvariant v)
    s hs l (c := i.localUnit ι v) (i.localUnit_cocycle ι v) (i.localUnit_inv ι v)
  obtain ⟨B,hB⟩ := exists_adjustment v c hc b
  have ht := comparison_pow c b B α hB hpow
  let h := comparison c b B α
  refine ⟨fun σ => point ι (h σ) (ht σ), continuous_point (lc_comparison c b B α hα) ht, ?_⟩
  intro σ τ
  apply (extendEquiv ι i v).injective
  apply LevelPoints.ext
  intro φ
  simp only [map_mul, mul_eval, extend_smul_point, extend_point, weight_raw,
    proj_geometricLocalization, MulEquiv.apply_symm_apply, levelLocalization_eval]
  have he := weight_comparison s c b B α hsplit ht σ τ φ
  rw [he, cob, map_div, map_mul, div_mul_eq_mul_div, div_mul_cancel]
  exact congrArg (· * _) (mul_comm _ _)

end Index.LocalCup

section Sections

variable {L A : Type u} [Field L] [Field A] [Algebra L A] [IsGalois L A] {W : UExtension L A}

/-- Compare the canonical section datum with the chosen normalized section. -/
private theorem changeSection (t : W.SectionDatum) (s : LocalSection W) :
    ∃ h : Gal(A/L) → U L A, Continuous h ∧ ∀ σ τ,
      t.ξ σ τ * h (σ * τ) = h σ * (σ • h τ) * s.factorSet (σ, τ) := by
  refine ⟨coord W s.proj ∘ t.s, (continuous_coord W s.continuous s.proj).comp t.continuous_s, ?_⟩
  intro σ τ
  have he := coord_mul W s.proj (ξ := fun x y => s.factorSet (x,y)) s.incl_factorSet (t.s σ) (t.s τ)
  rw [t.proj_s, t.proj_s] at he
  refine Eq.trans ?_ he
  apply W.injective_incl
  rw [map_mul, t.incl_ξ, Function.comp_apply, incl_coord, incl_coord, map_mul,
    t.proj_s, t.proj_s, t.proj_s]
  group

end Sections

private theorem combine {A : Type*} [CommGroup A] {a b c d e f g h k : A}
    (h₁ : a * b = c * d * e) (h₂ : e * f = g * h * k) :
    a * (b * f) = c * g * (d * h) * k := by
  rw [← mul_assoc, h₁, mul_assoc, h₂]
  ac_rfl

/-- The restriction of each distinguished class agrees with the projected canonical local class,
with the transport and all places of `FiniteLocalComparisonStatement`. -/
theorem finiteLocalComparison : FiniteLocalComparisonStatement.{u} := by
  intro F _ _ ι i hi c h v W hW s
  obtain ⟨T,hT,hc⟩ := h
  let b := Classical.choice hi.nonempty_places
  let d := T.ratioComponent.lift.finiteCup b
  obtain ⟨r,hr,er⟩ := Quotient.exact (show c.toClass = d.toClass from hc.symm)
  obtain ⟨t,ht⟩ := hW.exists_sectionDatum
  obtain ⟨a,ha,ea⟩ := Index.LocalCup.compare t T b hT ht
  obtain ⟨k,hk,ek⟩ := changeSection t s
  let m := (proj ι i (AlgebraicClosure F)).comp (geometricLocalization ι v)
  refine ⟨fun σ => (r (decomp ι v σ) * a σ) * m (k σ),
    ((hr.comp (decomp ι v).continuous).mul ha).mul (m.continuous.comp hk), ?_⟩
  intro σ τ
  have e := er (decomp ι v σ) (decomp ι v τ)
  rw [← map_mul] at e
  have e' := congrArg m (ek σ τ)
  have hm (x) : m (σ • x) = decomp ι v σ • m x := by
    change proj ι i _ (geometricLocalization ι v (σ • x)) = _
    rw [geometricLocalization_smul, proj_smul]
    rfl
  rw [map_mul, map_mul, map_mul, hm] at e'
  rw [smul_mul', smul_mul']
  exact combine (combine e (ea σ τ)) e'

end Langlands.Endoscopy.Rigid.Global
