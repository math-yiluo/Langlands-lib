import Langlands.Ngo.Hitchin.RotatingBranchEmbeddings
import Langlands.AlgebraicGeometry.AffineStalkModelNeighbourhood
import Mathlib.FieldTheory.PrimitiveElement

/-! # Counting the embeddings and transporting a rotation -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.AlgebraFunctorOpenCharts

namespace Langlands.Ngo.Hitchin.Branch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

theorem count {E : Type u} {G : Type v} [Group G] (I : Subgroup G)
    (P : E → G → Prop) (h : ∀ e, ∃! g, P e g)
    (hinj : ∀ e f g, P e g → P f g → e = f)
    (hI : ∀ g, g ∈ I ↔ ∃ e, P e g) : Nat.card I = Nat.card E := by
  choose f hf using fun e => (h e).exists
  let t : E → I := fun e => ⟨f e, (hI _).mpr ⟨e, hf e⟩⟩
  have ht : Function.Bijective t := by
    constructor
    · intro e e' he
      have hfe : f e = f e' := congrArg Subtype.val he
      exact hinj e e' _ (hf e) (hfe.symm ▸ hf e')
    · rintro ⟨g, hg⟩
      obtain ⟨e, he⟩ := (hI g).mp hg
      exact ⟨e, Subtype.ext ((h e).unique (hf e) he)⟩
  exact (Nat.card_congr (Equiv.ofBijective t ht)).symm

variable {k F Ω : Type u} [Field k] [Field F] [Field Ω]
  [Algebra (LaurentSeries k) F] [Algebra (LaurentSeries k) Ω]
  [Algebra (PowerSeries k) F] [IsScalarTower (PowerSeries k) (LaurentSeries k) F]
local notation "R" => PowerSeries k
local notation "K" => LaurentSeries k
local notation "A" => integralClosure (PowerSeries k) F

def integers (σ : F ≃ₐ[K] F) : A →ₐ[R] A :=
  ((σ.restrictScalars R).toAlgHom.comp (integralClosure R F).val).codRestrict
    (integralClosure R F) fun a => a.property.map (σ.restrictScalars R).toAlgHom

theorem compose (σ : F ≃ₐ[K] F) (α : F →ₐ[K] Ω) :
    toBranch α ≫ Spec.map (CommRingCat.ofHom (integers σ).toRingHom) =
      toBranch (α.comp σ.toAlgHom) := by
  unfold toBranch geom Spec.algebraMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  rfl

variable {X Z : Scheme.{u}} {p : Z ⟶ X} {d : Spec (.of (PowerSeries k)) ⟶ X}
  (i : Spec (.of (integralClosure (PowerSeries k) F)) ⟶ pullback d p)
  (hi : i ≫ pullback.fst d p = Spec.algebraMap (PowerSeries k) (integralClosure (PowerSeries k) F))

include hi in
theorem extend [IsSeparated p] (g : Z ⟶ Z) (hg : g ≫ p = p)
    (α : F →ₐ[K] Ω) (σ : F ≃ₐ[K] F) (h : point i (α.comp σ.toAlgHom) = point i α ≫ g) :
    Spec.map (CommRingCat.ofHom (integers σ).toRingHom) ≫ (i ≫ pullback.snd d p) =
      (i ≫ pullback.snd d p) ≫ g := by
  have : IsDominant (geom α) :=
    Langlands.AlgebraicGeometry.isDominant_specMap_of_injective _ α.injective
  have : IsDominant (Spec.algebraMap A F) :=
    Langlands.AlgebraicGeometry.isDominant_specMap_of_injective _ Subtype.val_injective
  have : IsDominant (toBranch α) := by unfold toBranch; infer_instance
  have hbase : (i ≫ pullback.snd d p) ≫ p = Spec.algebraMap R A ≫ d := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hi]
  apply ext_of_isDominant_of_isSeparated p _ (toBranch α)
  · rw [← Category.assoc, compose, ← Category.assoc]
    exact h
  · rw [Category.assoc _ (i ≫ pullback.snd d p), Category.assoc (i ≫ pullback.snd d p),
      hg, hbase, ← Category.assoc]
    rw [show Spec.map _ ≫ Spec.algebraMap R A = Spec.algebraMap R A from
      spec_comp_strMap (integers σ)]

variable [FiniteDimensional (LaurentSeries k) F]

include hi in
theorem period [Mono i] {G : Type v} [Group G] (τ : G →* Aut Z)
    (g : G) (α : F →ₐ[K] Ω) (σ : F ≃ₐ[K] F)
    (h : Spec.map (CommRingCat.ofHom (integers σ).toRingHom) ≫ (i ≫ pullback.snd d p) =
      (i ≫ pullback.snd d p) ≫ (τ g).asIso.hom) :
    orderOf σ ∣ orderOf g := by
  have hpow (n : ℕ) : point i (α.comp (σ ^ n).toAlgHom) = point i α ≫ (τ (g ^ n)).asIso.hom := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, map_one]
      exact (Category.comp_id (point i α)).symm
    | succ n ih =>
      rw [pow_succ σ, pow_succ' g, map_mul]
      change point i ((α.comp (σ ^ n).toAlgHom).comp σ.toAlgHom) =
        point i α ≫ (τ (g ^ n)).asIso.hom ≫ (τ g).asIso.hom
      rw [← Category.assoc, ← ih]
      unfold point
      rw [← compose, Category.assoc, h, Category.assoc (toBranch _)]
  have ht := hpow (orderOf g)
  rw [pow_orderOf_eq_one, map_one] at ht
  have he := point_injective i hi (ht.trans (Category.comp_id (point i α)))
  apply orderOf_dvd_iff_pow_eq_one.mpr
  ext x
  exact α.injective (DFunLike.congr_fun he x)

include hi in
theorem degree [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsSeparable (LaurentSeries k) F]
    [IsLocalRing (integralClosure (PowerSeries k) F)] [IsOpenImmersion i] [IsClosedImmersion i]
    (b : Z ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    {G : Type v} [Group G] (τ : G →* Aut Z)
    (hp : ∀ g, (τ g).asIso.hom ≫ p = p) (hb : ∀ g, (τ g).asIso.hom ≫ b = b)
    (y : Z) (hy : IsClosed {y}) (hc : (i ≫ pullback.snd d p) (IsLocalRing.closedPoint A) = y)
    (I : Subgroup G) (hI : ∀ g, g ∈ I ↔ (τ g).asIso.hom y = y)
    (α : F →ₐ[K] Ω) (ht : ∀ β : F →ₐ[K] Ω, ∃! g : G, point i β = point i α ≫ (τ g).asIso.hom) :
    Nat.card I = Module.finrank K F := by
  rw [← AlgHom.card K F Ω, ← Nat.card_eq_fintype_card]
  refine count I (fun β g => point i β = point i α ≫ (τ g).asIso.hom) ht
    (fun _ _ _ h₁ h₂ => point_injective i hi (h₁.trans h₂.symm)) ?_
  intro g
  exact (hI g).trans (fixed_iff i hi b _ (hp g) (hb g) α y hy hc)

theorem generates {G : Type v} [Group G] [Finite G] (I : Subgroup G) (g : G) (hg : g ∈ I)
    (hp : Nat.card I ∣ orderOf g) :
    orderOf g⁻¹ = Nat.card I ∧ I = Subgroup.zpowers g⁻¹ := by
  have h : orderOf g⁻¹ = Nat.card I := by
    rw [orderOf_inv]
    exact Nat.dvd_antisymm (I.orderOf_dvd_natCard hg) hp
  refine ⟨h, Eq.symm (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (I.inv_mem hg)) ?_)⟩
  rw [Nat.card_zpowers, h]

end Langlands.Ngo.Hitchin.Branch
