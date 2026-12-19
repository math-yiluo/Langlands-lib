import Langlands.Endoscopy.Weighted.RegularLabelling
import Langlands.Endoscopy.Weighted.RootLeading

/-! # Restricting the ambient roots in a regular Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

variable {D H : BasedDatum} {Γ : Type*} [Group Γ]
  {ρ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut} {S : Set D.I} {T : Set H.I}

/-- An identification of the character lattices carrying the smaller root system
into the larger one. The two Levi Weyl groups agree, as do the actions modulo
that common group. -/
structure ParameterRestriction (ρ : Γ →* D.datum.Aut) (η : Γ →* H.datum.Aut)
    (S : Set D.I) (T : Set H.I) where
  e : H.X ≃ₗ[ℤ] D.X
  root : ∀ i, ∃ j, e (H.datum.root i) = D.datum.root j
  forward : ∀ w ∈ leviWeyl D S, ∃ v ∈ leviWeyl H T, ∀ χ, w.symm (e χ) = e (v.symm χ)
  backward : ∀ v ∈ leviWeyl H T, ∃ w ∈ leviWeyl D S, ∀ χ, w.symm (e χ) = e (v.symm χ)
  action : ∀ γ, ∃ v ∈ leviWeyl H T, ∀ χ,
    (ρ γ).weightEquiv.symm (e (v.symm χ)) = e ((η γ).weightEquiv.symm χ)

namespace ParameterRestriction

variable (R : ParameterRestriction ρ η S T) {K : Type*} [Field K]

theorem orbit_eq_iff {X Y : ToralPoint D K} :
    toralOrbit T (X.comp R.e.toLinearMap) = toralOrbit T (Y.comp R.e.toLinearMap) ↔
      toralOrbit S X = toralOrbit S Y := by
  rw [toralOrbit_eq_iff, toralOrbit_eq_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨w, hw, he⟩ := R.backward v hv
    refine ⟨w, hw, LinearMap.ext fun x => ?_⟩
    obtain ⟨χ, rfl⟩ := R.e.surjective x
    change X (w.symm (R.e χ)) = Y (R.e χ)
    rw [he]
    exact DFunLike.congr_fun h χ
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, he⟩ := R.forward w hw
    refine ⟨v, hv, LinearMap.ext fun χ => ?_⟩
    exact congrArg X (he χ).symm

theorem regular {X : ToralPoint D K} (h : ToralRegular X) :
    ToralRegular (X.comp R.e.toLinearMap) := by
  intro i
  obtain ⟨j, hj⟩ := R.root i
  change X (R.e (H.datum.root i)) ≠ 0
  rw [hj]
  exact h j

theorem fixed {X : ToralPoint D K} {γ : Γ} {s : K →ₗ[ℤ] K}
    (h : (toralOrbit S X).IsFixedBy (ρ γ).weightEquiv s) :
    (toralOrbit T (X.comp R.e.toLinearMap)).IsFixedBy (η γ).weightEquiv s := by
  intro Y hY
  let Z := Y.comp R.e.symm.toLinearMap
  have hZ : Z.comp R.e.toLinearMap = Y := by
    ext χ
    change Y (R.e.symm (R.e χ)) = Y χ
    rw [R.e.symm_apply_apply]
  have ho : toralOrbit S Z = toralOrbit S X :=
    R.orbit_eq_iff.mp (by rw [hZ, hY])
  obtain ⟨v, hv, he⟩ := R.action γ
  refine Eq.trans ?_ (R.orbit_eq_iff.mpr (h Z ho))
  symm
  refine toralOrbit_eq_iff.mpr ⟨v, hv, LinearMap.ext fun χ => ?_⟩
  change s (Z ((ρ γ).weightEquiv.symm (R.e (v.symm χ)))) =
    s (Y ((η γ).weightEquiv.symm χ))
  rw [he]
  exact congrArg s (DFunLike.congr_fun hZ _)

variable [Finite Γ] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}

/-- The upper horizontal arrow of the restriction diagram. -/
def map (b : RegularParameter π ρ S) : RegularParameter π η T :=
  let X := b.property.1.choose
  ⟨toralOrbit T (X.comp R.e.toLinearMap),
    ⟨_, rfl, R.regular b.property.1.choose_spec.2⟩, fun σ =>
      R.fixed (by rw [show toralOrbit S X = b.val from b.property.1.choose_spec.1]
                  exact b.property.2 σ)⟩

theorem map_rep {b : RegularParameter π ρ S} {X : ToralPoint D (SeparableClosure F)}
    (hx : toralOrbit S X = b.val) :
    toralOrbit T (X.comp R.e.toLinearMap) = (R.map b).val :=
  R.orbit_eq_iff.mpr (hx.trans b.property.1.choose_spec.1.symm)

theorem injective : Function.Injective (R.map (π := π)) := by
  intro a b h
  obtain ⟨X, hx, _⟩ := a.property.1
  obtain ⟨Y, hy, _⟩ := b.property.1
  apply Subtype.ext
  rw [← hx, ← hy, ← R.orbit_eq_iff, R.map_rep hx, R.map_rep hy, h]

theorem integral_iff (b : RegularParameter π ρ S) : (R.map b).Integral ↔ b.Integral := by
  obtain ⟨X, hx, _⟩ := b.property.1
  rw [(R.map b).integral_iff (R.map_rep hx), b.integral_iff hx]
  refine ⟨fun h x => ?_, fun h χ => h (R.e χ)⟩
  obtain ⟨χ, rfl⟩ := R.e.surjective x
  exact h χ

end ParameterRestriction

variable [Finite Γ] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
  {k : Type*} [Field k] [Finite k] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

namespace RegularParameter.HasLabel

variable {b : RegularParameter π ρ S} {z : StableLabelSpace π₀ ρ S}

/-- Any list in the label orbit can be realized by a tame representative. -/
theorem representative (h : b.HasLabel P z) {l} (hl : labelOrbit S l = z.val) :
    ∃ X : ToralPoint D B.tameField, toralOrbit S (B.geometricPoint X) = b.val ∧
      HasToralLabel P.graded X l := by
  obtain ⟨a, ha, X, m, hx, hm, hX⟩ := h
  obtain ⟨w, hw, rfl⟩ := labelOrbit_eq_iff.mp (hm.trans hl.symm)
  refine ⟨weylPoint w X, ?_, hX.weyl hw⟩
  have h' : toralOrbit S (weylPoint w X) = a.val :=
    (toralOrbit_eq_iff.mpr ⟨w, hw, rfl⟩).symm.trans hx
  exact (congrArg B.geometricOrbit h').trans ha

/-- Read off the label at a prescribed tame representative. -/
theorem at_point (h : b.HasLabel P z) {X : ToralPoint D B.tameField}
    (hx : toralOrbit S (B.geometricPoint X) = b.val) :
    ∃ l, HasToralLabel P.graded X l ∧ labelOrbit S l = z.val := by
  obtain ⟨a, ha, hlabel⟩ := h
  obtain ⟨Y, hy⟩ := toralOrbit_surjective S a.val
  have h' : toralOrbit S (B.geometricPoint Y) = b.val :=
    (congrArg B.geometricOrbit hy).trans ha
  obtain ⟨w, hw, he⟩ := toralOrbit_eq_iff.mp (hx.trans h'.symm)
  have he' : weylPoint w X = Y := by
    exact LinearMap.ext fun χ => Subtype.ext (DFunLike.congr_fun he χ)
  have ho : toralOrbit S X = a.val := (toralOrbit_eq_iff.mpr ⟨w, hw, he'⟩).trans hy
  apply hasOrbitLabel_iff.mp
  rw [ho]
  exact hlabel

end RegularParameter.HasLabel

namespace ParameterRestriction

variable (R : ParameterRestriction ρ η S T)
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π' : UnramifiedQuotient L Γ} {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

/-- The restricted label is determined by the source label even when the
two representatives are over different local fields. -/
theorem label_eq (hu : IsUnit (Nat.card H.datum.weylGroup : AlgebraicClosure k))
    {b : RegularParameter π ρ S} {c : RegularParameter π' ρ S}
    {z : StableLabelSpace π₀ ρ S} {u v : StableLabelSpace π₀ η T}
    (hb : b.HasLabel P z) (hc : c.HasLabel Q z)
    (hu' : (R.map b).HasLabel P u) (hv' : (R.map c).HasLabel Q v) :
    u = v := by
  obtain ⟨l, hl⟩ := labelOrbit_surjective S z.val
  obtain ⟨X, hx, hX⟩ := hb.representative hl
  obtain ⟨Y, hy, hY⟩ := hc.representative hl
  obtain ⟨m, hm, em⟩ := hu'.at_point (X := X.comp R.e.toLinearMap) (R.map_rep hx)
  obtain ⟨n, hn, en⟩ := hv'.at_point (X := Y.comp R.e.toLinearMap) (R.map_rep hy)
  apply Subtype.ext
  rw [← em, ← en, HasToralLabel.restrict_eq R.e R.root hu hX hY hm hn]

variable {f : RegularParameter π ρ S → StableLabelSpace π₀ ρ S}
  {g : RegularParameter π η T → StableLabelSpace π₀ η T}
  {f' : RegularParameter π' ρ S → StableLabelSpace π₀ ρ S}
  {g' : RegularParameter π' η T → StableLabelSpace π₀ η T}

/-- Construct the lower horizontal map from the labellings over one field. -/
def labelMap (hf : IsRegularLabelling P f) (g : RegularParameter π η T →
    StableLabelSpace π₀ η T) (z : StableLabelSpace π₀ ρ S) : StableLabelSpace π₀ η T :=
  g (R.map (hf.1 z).choose)

/-- Waldspurger's restriction square commutes over any field using the
same residue data. -/
theorem commutes (hu : IsUnit (Nat.card H.datum.weylGroup : AlgebraicClosure k))
    (hf : IsRegularLabelling P f) (hg : IsRegularLabelling P g)
    (hf' : IsRegularLabelling Q f') (hg' : IsRegularLabelling Q g')
    (c : RegularParameter π' ρ S) :
    R.labelMap hf g (f' c) = g' (R.map c) :=
  R.label_eq hu ((hf.2.1 _ _).mpr (hf.1 (f' c)).choose_spec) ((hf'.2.1 _ _).mpr rfl)
    ((hg.2.1 _ _).mpr rfl) ((hg'.2.1 _ _).mpr rfl)

theorem labelMap_eq (hu : IsUnit (Nat.card H.datum.weylGroup : AlgebraicClosure k))
    (hf : IsRegularLabelling P f) (hg : IsRegularLabelling P g)
    (hf' : IsRegularLabelling Q f') (hg' : IsRegularLabelling Q g') :
    R.labelMap hf g = R.labelMap hf' g' := by
  funext z
  obtain ⟨c, rfl⟩ := hf'.1 z
  rw [R.commutes hu hf hg hf' hg', R.commutes hu hf' hg' hf' hg']

theorem labelMap_inPiece_iff (hf : IsRegularLabelling P f) (hg : IsRegularLabelling P g)
    (z : StableLabelSpace π₀ ρ S) : (R.labelMap hf g z).val.InPiece 0 ↔ z.val.InPiece 0 := by
  unfold labelMap
  rw [← hg.2.2, R.integral_iff, hf.2.2, (hf.1 z).choose_spec]

end ParameterRestriction

end Langlands.Endoscopy.Weighted
