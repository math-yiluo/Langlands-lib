import Langlands.Shimura.Unitary.HarrisClozelRegularNormBaseChange
import Langlands.Shimura.Unitary.HarrisClozelAbstractStableMatching
import Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers

/-! # Finitely many classes on a regular twisted norm fibre

For a unit `δ` of the Harris division algebra `A` whose twisted norm `a` is regular, and a
commutative `E`-algebra `R`, the twisted classes of the fibre `{y | y σ(y)⁻¹ = 1 ⊗ a}` in
`(R ⊗_E A)ˣ`, and (for unitary `a`) the unitary conjugacy classes of the points of the unitary
group conjugate in `(R ⊗_E A)ˣ` to `1 ⊗ a`, both inject into the quotient of `(K ⊗_E R)ˣ` by the
norms from `L ⊗_E R`, where `L` is the centralizer field of `a` and `K` its fixed field. When the
squares have finite index in `(K ⊗_E R)ˣ`, both sets of classes are finite and representatives
exist. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.TraceFormula Langlands.Shimura.KottwitzLocal Langlands.Algebra
open Langlands.Shimura.AlgebraInvolution

section ClassMap

variable {G : Type*} [Group G] {θ : G →* G} {X : Set G}

/-- **Representatives from a class invariant.** If a map `Φ` from `X` to a finite type takes the
same value at two points exactly when they are `θ`-conjugate, then `X` has a finite set of
representatives of its `θ`-conjugacy classes. -/
theorem nonempty_conjugacyRepresentatives_of_classMap {Q : Type*} [Finite Q] (Φ : X → Q)
    (hΦ : ∀ x y : X, Φ x = Φ y ↔ IsTwistedConjugate ⊤ θ (x : G) (y : G)) :
    Nonempty (ConjugacyRepresentatives θ X) := by
  classical
  have : Finite (Set.range Φ) := Subtype.finite
  let e : Set.range Φ ≃ Fin (Nat.card (Set.range Φ)) := Finite.equivFin _
  refine ⟨⟨Nat.card (Set.range Φ), fun i => (e.symm i).2.choose,
    fun x => ⟨e ⟨Φ x, x, rfl⟩, ?_⟩, fun i k h => ?_⟩⟩
  · have hs : e.symm (e ⟨Φ x, x, rfl⟩) = ⟨Φ x, x, rfl⟩ := e.symm_apply_apply _
    have h := (e.symm (e ⟨Φ x, x, rfl⟩)).2.choose_spec
    exact (hΦ _ _).1 (h.trans (congrArg Subtype.val hs))
  · apply e.symm.injective
    apply Subtype.ext
    rw [← (e.symm i).2.choose_spec, ← (e.symm k).2.choose_spec]
    exact (hΦ _ _).2 h

/-- If a subgroup `S ≤ N` has finitely many cosets, so has `N`. -/
theorem finite_quotient_of_subgroup_le {M : Type*} [Group M] {S N : Subgroup M} (h : S ≤ N)
    [Finite (M ⧸ S)] : Finite (M ⧸ N) := by
  refine Finite.of_surjective (Subgroup.quotientMapOfLE h) fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨x, Subgroup.quotientMapOfLE_apply_mk h x⟩

end ClassMap

section StableClassMap

variable {G : Type*} [Group G] {θ : G →* G}

/-- Twisted conjugation by `c` changes the twisted norm `y θ(y)` by conjugation by `c`. -/
theorem twistConj_mul_twist (hθ : ∀ c, θ (θ c) = c) (c y : G) :
    c⁻¹ * y * θ c * θ (c⁻¹ * y * θ c) = c⁻¹ * (y * θ y) * c := by
  simp only [_root_.map_mul, _root_.map_inv, hθ]
  group

/-- **Stable representatives from twisted fibre classes.** Let `θ` be an involutive
endomorphism of `G`, `p` a `θ`-fixed point, `j : H →* G` injective with image the `θ`-fixed
points, and `e₀` a point with `e₀ θ(e₀) = p` which commutes with `θ(d)` for every `d`
commuting with `p`. If the `θ`-conjugacy classes of the fibre `{y | y θ(y) = p}` are
classified by a map to a finite type, then the points of `H` conjugate in `G` to `p` have
finitely many `H`-conjugacy classes, and representatives exist.

For `j u = g⁻¹ p g`, the class of `u` is sent to the twisted class of `g θ(g)⁻¹ e₀`. -/
theorem nonempty_stableRepresentatives_of_fibreClassMap {H : Type*} [Group H] {j : H →* G}
    (hj : Function.Injective j) (hrange : ∀ x : G, θ x = x ↔ ∃ u : H, j u = x)
    (hθ : ∀ c, θ (θ c) = c) {p : G} (hp : θ p = p) {e₀ : G} (he₀ : e₀ * θ e₀ = p)
    (hcomm : ∀ d : G, Commute d p → Commute e₀ (θ d))
    {Q : Type*} [Finite Q] (Ψ : twistedNormFibre θ p → Q)
    (hΨ : ∀ y y' : twistedNormFibre θ p,
      Ψ y = Ψ y' ↔ IsTwistedConjugate ⊤ θ (y : G) (y' : G)) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)) := by
  classical
  have hu : ∀ u : conjugateStableSet j p, ∃ g : G, j u = g⁻¹ * p * g := fun u => u.2
  choose g hg using hu
  have hfix : ∀ u : H, θ (j u) = j u := fun u => (hrange (j u)).2 ⟨u, rfl⟩
  have hC : ∀ u, Commute (g u * (θ (g u))⁻¹) p := fun u =>
    commute_mul_inv_twist_of_conj θ p hp (g u) (by rw [← hg u]; exact hfix u)
  have hθh : ∀ x : G, θ (x * (θ x)⁻¹) = (x * (θ x)⁻¹)⁻¹ := fun x => by
    rw [_root_.map_mul, _root_.map_inv, hθ, mul_inv_rev, inv_inv]
  have hmem : ∀ u, g u * (θ (g u))⁻¹ * e₀ * θ (g u * (θ (g u))⁻¹ * e₀) = p := fun u => by
    have hc := hcomm _ (hC u)
    rw [hθh] at hc
    rw [_root_.map_mul, hθh]
    calc g u * (θ (g u))⁻¹ * e₀ * ((g u * (θ (g u))⁻¹)⁻¹ * θ e₀)
        = g u * (θ (g u))⁻¹ * (e₀ * (g u * (θ (g u))⁻¹)⁻¹) * θ e₀ := by group
      _ = g u * (θ (g u))⁻¹ * ((g u * (θ (g u))⁻¹)⁻¹ * e₀) * θ e₀ := by rw [hc.eq]
      _ = e₀ * θ e₀ := by group
      _ = p := he₀
  refine nonempty_conjugacyRepresentatives_of_classMap
    (fun u => Ψ ⟨g u * (θ (g u))⁻¹ * e₀, hmem u⟩) fun u u' => (hΨ _ _).trans ?_
  show IsTwistedConjugate ⊤ θ (g u * (θ (g u))⁻¹ * e₀) (g u' * (θ (g u'))⁻¹ * e₀) ↔ _
  constructor
  · rintro ⟨c, -, hc⟩
    have hk : c⁻¹ * p * c = p := by
      have h1 := twistConj_mul_twist hθ c (g u * (θ (g u))⁻¹ * e₀)
      rw [hc, hmem u', hmem u] at h1
      exact h1.symm
    have hcp : Commute c p := by
      show c * p = p * c
      calc c * p = c * (c⁻¹ * p * c) := by rw [hk]
        _ = p * c := by group
    have hh : c⁻¹ * (g u * (θ (g u))⁻¹) * θ c = g u' * (θ (g u'))⁻¹ := by
      have h2 : c⁻¹ * (g u * (θ (g u))⁻¹ * e₀) * θ c =
          c⁻¹ * (g u * (θ (g u))⁻¹) * θ c * e₀ := by
        rw [show c⁻¹ * (g u * (θ (g u))⁻¹ * e₀) * θ c =
          c⁻¹ * (g u * (θ (g u))⁻¹) * (e₀ * θ c) by group, (hcomm c hcp).eq]
        group
      exact mul_right_cancel (h2.symm.trans hc)
    have h3 : θ c = (g u * (θ (g u))⁻¹)⁻¹ * c * (g u' * (θ (g u'))⁻¹) := by
      rw [← hh]
      group
    have hw : θ ((g u)⁻¹ * c * g u') = (g u)⁻¹ * c * g u' := by
      rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, h3]
      group
    obtain ⟨v, hv⟩ := (hrange _).1 hw
    refine ⟨v, Subgroup.mem_top v, hj ?_⟩
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, MonoidHom.id_apply, hv, hg u, hg u']
    calc ((g u)⁻¹ * c * g u')⁻¹ * ((g u)⁻¹ * p * g u) * ((g u)⁻¹ * c * g u')
        = (g u')⁻¹ * (c⁻¹ * p * c) * g u' := by group
      _ = (g u')⁻¹ * p * g u' := by rw [hk]
  · rintro ⟨v, -, hv⟩
    have h4 : (g u')⁻¹ * p * g u' = (j v)⁻¹ * ((g u)⁻¹ * p * g u) * j v := by
      rw [← hg u, ← hg u', ← hv, _root_.map_mul, _root_.map_mul, _root_.map_inv, MonoidHom.id_apply]
    have hcp : Commute (g u * j v * (g u')⁻¹) p := by
      show g u * j v * (g u')⁻¹ * p = p * (g u * j v * (g u')⁻¹)
      calc g u * j v * (g u')⁻¹ * p = g u * j v * ((g u')⁻¹ * p * g u') * (g u')⁻¹ := by group
        _ = g u * j v * ((j v)⁻¹ * ((g u)⁻¹ * p * g u) * j v) * (g u')⁻¹ := by rw [h4]
        _ = p * (g u * j v * (g u')⁻¹) := by group
    have hh : (g u * j v * (g u')⁻¹)⁻¹ * (g u * (θ (g u))⁻¹) * θ (g u * j v * (g u')⁻¹) =
        g u' * (θ (g u'))⁻¹ := by
      calc (g u * j v * (g u')⁻¹)⁻¹ * (g u * (θ (g u))⁻¹) * θ (g u * j v * (g u')⁻¹)
          = g u' * ((j v)⁻¹ * θ (j v)) * (θ (g u'))⁻¹ := by
            simp only [_root_.map_mul, _root_.map_inv]
            group
        _ = g u' * (θ (g u'))⁻¹ := by rw [hfix v]; group
    refine ⟨g u * j v * (g u')⁻¹, Subgroup.mem_top _, ?_⟩
    calc (g u * j v * (g u')⁻¹)⁻¹ * (g u * (θ (g u))⁻¹ * e₀) * θ (g u * j v * (g u')⁻¹)
        = (g u * j v * (g u')⁻¹)⁻¹ * (g u * (θ (g u))⁻¹) *
          (e₀ * θ (g u * j v * (g u')⁻¹)) := by group
      _ = (g u * j v * (g u')⁻¹)⁻¹ * (g u * (θ (g u))⁻¹) *
          (θ (g u * j v * (g u')⁻¹) * e₀) := by rw [(hcomm _ hcp).eq]
      _ = g u' * (θ (g u'))⁻¹ * e₀ := by rw [← hh]; group

end StableClassMap

section Fibre

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E] [Field F]
  [NumberField F] [NumberField.IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)
  [hreg : Fact (JacquetLanglands.IsRegular F A (σ.involution.twistedNorm δ))]
  (R : Type) [CommRing R] [Algebra E R]

local instance : Field (σ.involution.normCentralizer δ) :=
  regularNormCentralizerField σ δ hreg.out
local instance : Algebra.IsQuadraticExtension (regularNormFixedField σ δ)
    (σ.involution.normCentralizer δ) :=
  regularNorm_isQuadraticExtension σ δ
local instance : Module.Free (regularNormFixedField σ δ) (σ.involution.normCentralizer δ) :=
  Module.Free.of_divisionRing _ _

/-- The norms from `L ⊗_E R` to `K ⊗_E R`, for the centralizer field `L` of the twisted norm of
`δ` and its fixed field `K`. -/
abbrev regularNormTensorNormRange : Subgroup (regularNormFixedField σ δ ⊗[E] R)ˣ :=
  (tensorNormUnits (regularNormFixedField σ δ) (σ.involution.normCentralizer δ)
    (regularNormFixedField σ δ ⊗[E] R)).range

/-- The squares of `(K ⊗_E R)ˣ` are norms from `L ⊗_E R`. -/
theorem sq_range_le_regularNormTensorNormRange :
    (powMonoidHom (α := (regularNormFixedField σ δ ⊗[E] R)ˣ) 2).range ≤
      regularNormTensorNormRange σ δ R := by
  rintro _ ⟨s, rfl⟩
  refine ⟨Units.map (Algebra.TensorProduct.includeRight :
    (regularNormFixedField σ δ ⊗[E] R) →ₐ[regularNormFixedField σ δ]
      σ.involution.normCentralizer δ ⊗[regularNormFixedField σ δ]
        (regularNormFixedField σ δ ⊗[E] R)).toMonoidHom s, ?_⟩
  rw [tensorNormUnits_scalar, Algebra.IsQuadraticExtension.finrank_eq_two]
  rfl

/-- If the squares have finite index in `(K ⊗_E R)ˣ`, so do the norms from `L ⊗_E R`. -/
theorem finite_quotient_regularNormTensorNormRange
    [Finite ((regularNormFixedField σ δ ⊗[E] R)ˣ ⧸
      (powMonoidHom (α := (regularNormFixedField σ δ ⊗[E] R)ˣ) 2).range)] :
    Finite ((regularNormFixedField σ δ ⊗[E] R)ˣ ⧸ regularNormTensorNormRange σ δ R) :=
  finite_quotient_of_subgroup_le (sq_range_le_regularNormTensorNormRange σ δ R)

/-- The class of a point of the regular twisted norm fibre in `(R ⊗_E A)ˣ`: the coset modulo
norms of the unit `k` of `K ⊗_E R` with `y = k · (1 ⊗ δ)`. -/
def regularFibreClass
    (y : twistedNormFibre (σ.involution.baseChange R).inverseUnits.toMonoidHom
      ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ))) :
    (regularNormFixedField σ δ ⊗[E] R)ˣ ⧸ regularNormTensorNormRange σ δ R :=
  QuotientGroup.mk ((regularNormBaseChangeFibreEquiv σ δ R).symm ⟨y.1, y.2⟩)

theorem regularFibreClass_eq_iff
    (y y' : twistedNormFibre (σ.involution.baseChange R).inverseUnits.toMonoidHom
      ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ))) :
    regularFibreClass σ δ R y = regularFibreClass σ δ R y' ↔
      IsTwistedConjugate ⊤ (σ.involution.baseChange R).inverseUnits.toMonoidHom
        (y : (R ⊗[E] A)ˣ) (y' : (R ⊗[E] A)ˣ) := by
  set k := (regularNormBaseChangeFibreEquiv σ δ R).symm ⟨y.1, y.2⟩
  set l := (regularNormBaseChangeFibreEquiv σ δ R).symm ⟨y'.1, y'.2⟩
  have hk : (y : (R ⊗[E] A)ˣ) =
      regularNormBaseChangeFixedUnitsVal σ δ R k * baseChangeUnit R δ := by
    have h := congrArg Subtype.val ((regularNormBaseChangeFibreEquiv σ δ R).apply_symm_apply
      ⟨y.1, y.2⟩)
    exact h.symm
  have hl : (y' : (R ⊗[E] A)ˣ) =
      regularNormBaseChangeFixedUnitsVal σ δ R l * baseChangeUnit R δ := by
    have h := congrArg Subtype.val ((regularNormBaseChangeFibreEquiv σ δ R).apply_symm_apply
      ⟨y'.1, y'.2⟩)
    exact h.symm
  rw [hk, hl]
  change QuotientGroup.mk k = QuotientGroup.mk l ↔ _
  rw [QuotientGroup.eq]
  refine Iff.trans ?_ (isTwistedConjugate_regularNormBaseChangeFibre_iff σ δ R k l).symm
  constructor
  · intro h
    have he : k / l = (k⁻¹ * l)⁻¹ := by
      rw [mul_inv_rev, inv_inv, div_eq_mul_inv]
      ext
      rw [Units.val_mul, Units.val_mul]
      exact mul_comm _ _
    rw [he]
    exact Subgroup.inv_mem _ h
  · intro h
    have he : k⁻¹ * l = (k / l)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ext
      rw [Units.val_mul, Units.val_mul]
      exact mul_comm _ _
    rw [he]
    exact Subgroup.inv_mem _ h

/-- **Representatives of the twisted classes of a regular fibre.** If the squares have finite
index in `(K ⊗_E R)ˣ`, the fibre `{y | y σ(y)⁻¹ = 1 ⊗ a}` in `(R ⊗_E A)ˣ` has finitely many
twisted classes, and representatives exist. -/
theorem nonempty_fibreRepresentatives_baseChange
    [Finite ((regularNormFixedField σ δ ⊗[E] R)ˣ ⧸
      (powMonoidHom (α := (regularNormFixedField σ δ ⊗[E] R)ˣ) 2).range)] :
    Nonempty (ConjugacyRepresentatives (σ.involution.baseChange R).inverseUnits.toMonoidHom
      (twistedNormFibre (σ.involution.baseChange R).inverseUnits.toMonoidHom
        ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ)))) := by
  have := finite_quotient_regularNormTensorNormRange σ δ R
  exact nonempty_conjugacyRepresentatives_of_classMap (regularFibreClass σ δ R)
    (regularFibreClass_eq_iff σ δ R)

/-- Points of `R ⊗_E A` commuting with the regular point `1 ⊗ a` commute with each other. -/
theorem commute_of_commute_regularNorm_baseChange (x y : (R ⊗[E] A)ˣ)
    (hx : Commute x ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ)))
    (hy : Commute y ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ))) :
    Commute x y := by
  rw [twistedNorm_baseChange] at hx hy
  exact commute_of_commute_extendUnit (k := E) (σ.involution.twistedNorm δ)
    (commute_of_commute_regular hreg.out) R x y hx hy

/-- For unitary `a`, the point `1 ⊗ δ` commutes with `σ(d)⁻¹` for every `d` commuting with
`1 ⊗ a`. -/
theorem commute_baseChangeUnit_inverseUnits
    (ha : σ.involution.twistedNorm δ ∈ σ.involution.unitary) (d : (R ⊗[E] A)ˣ)
    (hd : Commute d ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ))) :
    Commute (baseChangeUnit R δ) ((σ.involution.baseChange R).inverseUnits d) := by
  have ht := (σ.involution.baseChange R).twistLinear_eq_apply_of_norm_mem_unitary
    (baseChangeUnit R δ) (commute_of_commute_regularNorm_baseChange σ δ R)
    (regularNormBaseChange_mem_unitary σ δ R ha) d hd
  rw [AlgebraInvolution.twistLinear_apply] at ht
  have hc : Commute (baseChangeUnit R δ) ((σ.involution.baseChange R).units d) := by
    show baseChangeUnit R δ * (σ.involution.baseChange R).units d =
      (σ.involution.baseChange R).units d * baseChangeUnit R δ
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, AlgebraInvolution.units_val]
    calc (baseChangeUnit R δ).val * (σ.involution.baseChange R) d.val
        = (baseChangeUnit R δ).val * (σ.involution.baseChange R) d.val *
          ((baseChangeUnit R δ)⁻¹ : (R ⊗[E] A)ˣ).val * (baseChangeUnit R δ).val := by
          rw [mul_assoc _ _ (baseChangeUnit R δ).val, Units.inv_mul, mul_one]
      _ = (σ.involution.baseChange R) d.val * (baseChangeUnit R δ).val := by rw [ht]
  change Commute _ ((σ.involution.baseChange R).units d⁻¹)
  rw [AlgebraInvolution.units_inv]
  exact hc.inv_right

/-- **Representatives of the stable unitary classes at a regular unitary point.** If the
twisted norm `a` of `δ` is unitary and the squares have finite index in `(K ⊗_E R)ˣ`, the
points of the unitary group of `R ⊗_E A` conjugate in `(R ⊗_E A)ˣ` to `1 ⊗ a` have finitely
many conjugacy classes under the unitary group, and representatives exist. -/
theorem nonempty_stableRepresentatives_baseChange
    (ha : σ.involution.twistedNorm δ ∈ σ.involution.unitary)
    [Finite ((regularNormFixedField σ δ ⊗[E] R)ˣ ⧸
      (powMonoidHom (α := (regularNormFixedField σ δ ⊗[E] R)ˣ) 2).range)] :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id (σ.involution.baseChange R).unitary)
      (conjugateStableSet (σ.involution.baseChange R).unitary.subtype
        ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ)))) := by
  have := finite_quotient_regularNormTensorNormRange σ δ R
  have hp : (σ.involution.baseChange R).inverseUnits.toMonoidHom
      ((σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ)) =
      (σ.involution.baseChange R).twistedNorm (baseChangeUnit R δ) :=
    Eq.symm (regularNormBaseChange_mem_unitary σ δ R ha)
  refine nonempty_stableRepresentatives_of_fibreClassMap
    (θ := (σ.involution.baseChange R).inverseUnits.toMonoidHom) Subtype.val_injective
    (fun x => ⟨fun h => ⟨⟨x, h.symm⟩, rfl⟩, fun h => ?_⟩) (fun c => ?_) hp
    (e₀ := baseChangeUnit R δ) rfl (fun d hd => commute_baseChangeUnit_inverseUnits σ δ R ha d hd)
    (regularFibreClass σ δ R) (regularFibreClass_eq_iff σ δ R)
  · obtain ⟨u, rfl⟩ := h
    exact Eq.symm u.2
  · change (σ.involution.baseChange R).units
      (((σ.involution.baseChange R).units c⁻¹)⁻¹) = c
    rw [← AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]

end Fibre

end Langlands.Shimura.HarrisClozel
