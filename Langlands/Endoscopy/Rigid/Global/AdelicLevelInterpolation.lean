import Langlands.Endoscopy.Rigid.Global.FiniteDecomposition
import Langlands.Endoscopy.Rigid.Global.GeometricIdeleHilbert90
import Langlands.Endoscopy.Rigid.Global.GeometricInterpolation
import Langlands.Endoscopy.Rigid.Global.ResolutionLift
import Langlands.ClassFieldTheory.Global.IdeleLocalInjectivity
import Langlands.ClassFieldTheory.Global.LocalUnitVanishing
import Langlands.Global.AdelicFunctoriality.CompletedRamification

/-! # Simultaneous interpolation with prescribed units

Finite-quotient coordinates at arbitrary chosen embeddings. The trace calculation
uses the method of `AdelicTorusScalars`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.AdelicLevel.Interpolation

open NumberField IsDedekindDomain Filter Galois GaloisCohomology GeometricAdeles
open Langlands.Global Langlands.Global.AdelicFunctoriality ClassFieldTheory.Global
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (j : Index F)

local notation "E" => j.field
local notation "Q" => j.level.Quot
local notation "Γ" => Gal(AlgebraicClosure F/F)
abbrev Ω (v : Place F) := AlgebraicClosure (Completion v)
abbrev D (v : Place F) := Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "FinPl" => HeightOneSpectrum (𝓞 F)
local notation "Ā" => GeometricAdeles F

abbrev emb (v : Place F) := (embedding ι v).comp j.field.val

abbrev δ (v : Place F) := j.quotient.comp (decomp ι v).toMonoidHom

theorem emb_apply (v : Place F) (g : Γ) (x : E) :
    emb ι j v (j.galEquiv (j.quotient g) x) = embedding ι v (g x) :=
  congrArg (embedding ι v) (quotientEquivGal_mk_apply j.level.subgroup g x)

theorem emb_delta (v : Place F) (σ : D v) (x : E) :
    emb ι j v (j.galEquiv (δ ι j v σ) x) = σ (emb ι j v x) :=
  (emb_apply ι j v _ x).trans (decompositionHom_apply (embedding ι v) σ _)

section Finite

variable (v : HeightOneSpectrum (𝓞 F))
local notation "w" => Subtype.val (j.finiteAbove ι v)
local notation "Ew" => HeightOneSpectrum.adicCompletion E w

/-- Integral elements of the selected completion in the local algebraic closure. -/
def integers : Subring (Ω (F := F) (.inr v)) :=
  (HeightOneSpectrum.adicCompletionIntegers E w).toSubring.map (j.finiteEmbedding ι v).toRingHom

theorem above_cofinite {P : HeightOneSpectrum (𝓞 E) → Prop} (h : ∀ᶠ u in cofinite, P u) :
    ∀ᶠ v : FinPl in cofinite, P (j.finiteAbove ι v).val := by
  refine eventually_cofinite.mpr (((eventually_cofinite.mp h).image (placeBelow F)).subset ?_)
  exact fun v hv => ⟨_, hv, placeBelow_eq v (j.finiteAbove ι v).val⟩

theorem eventually_emb (a : E) :
    ∀ᶠ v : FinPl in cofinite, emb ι j (.inr v) a ∈ integers ι j v := by
  have h : ∀ᶠ u : HeightOneSpectrum (𝓞 E) in cofinite,
      algebraMap E (u.adicCompletion E) a ∈ u.adicCompletionIntegers E :=
    (algebraMap E (Adeles E) a).2.2
  filter_upwards [above_cofinite ι j h] with v hv
  exact ⟨_, hv, j.finiteEmbedding_apply ι v a⟩

theorem mem_integers_iff (x : v.adicCompletion F) :
    algebraMap (Completion (F := F) (.inr v)) (Ω (F := F) (.inr v)) x ∈ integers ι j v ↔
      x ∈ v.adicCompletionIntegers F := by
  rw [← FiniteExtension.completionMap_mem_integers_iff v w]
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = FiniteExtension.completionMap v w x :=
      (j.finiteEmbedding ι v).injective (he.trans ((j.finiteEmbedding ι v).commutes x).symm)
    exact h ▸ hy
  · intro hx
    exact ⟨_, hx, (j.finiteEmbedding ι v).commutes x⟩

theorem eventually_tensor (x : E ⊗[F] Adeles F) :
    ∀ᶠ v : FinPl in cofinite, evaluate ι (.inr v) 1 (upTensor E x) ∈ integers ι j v := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have hb : ∀ᶠ v : FinPl in cofinite, b.2 v ∈ v.adicCompletionIntegers F := b.2.2
    filter_upwards [eventually_emb ι j a, hb] with v ha hv
    exact (integers ι j v).mul_mem ha ((mem_integers_iff ι j v (b.2 v)).mpr hv)
  | add x y hx hy =>
    filter_upwards [hx, hy] with v h k
    rw [map_add, map_add]
    exact (integers ι j v).add_mem h k

end Finite

section Matrix

open Matrix

private theorem orthogonal [DecidableEq Q]
    (b : Module.Basis (Fin (Module.finrank F E)) F E) (g h : Q) :
    ∑ i, j.galEquiv g (b i) * j.galEquiv h (b.traceDual i) = if g = h then 1 else 0 := by
  let M : Matrix Q (Fin (Module.finrank F E)) E := Matrix.of fun s i => j.galEquiv s (b i)
  let N : Matrix (Fin (Module.finrank F E)) Q E := Matrix.of fun i s => j.galEquiv s (b.traceDual i)
  have hNM : N * M = 1 := by
    ext i k
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, Matrix.one_apply]
    simp_rw [← map_mul]
    have es := Equiv.sum_comp j.galEquiv.toEquiv (fun s => s (b.traceDual i * b k))
    change (∑ g : Q, j.galEquiv g (b.traceDual i * b k)) = _ at es
    rw [es,
      ← trace_eq_sum_automorphisms, Module.Basis.trace_traceDual_mul]
    simp [eq_comm]
  have hc : Fintype.card Q = Fintype.card (Fin (Module.finrank F E)) := by
    rw [Fintype.card_congr j.galEquiv.toEquiv, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have hMN : M * N = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ E hc).mpr hNM
  exact (congrArg (fun U => U g h) hMN).trans (Matrix.one_apply)

end Matrix

private theorem descend (f : ∀ v : Place F, Q → Ω v)
    (he : ∀ v (σ : D v) g, σ (f v g) = f v (δ ι j v σ * g))
    (hi : ∀ᶠ v : FinPl in cofinite, ∀ g, f (.inr v) g ∈ integers ι j v) (a : E) :
    ∃ y : Adeles F, ∀ v, algebraMap (Completion v) (Ω v) (atPlace v y) =
      ∑ g : Q, emb ι j v (j.galEquiv g a) * f v g := by
  classical
  let c (v : Place F) := ∑ g : Q, emb ι j v (j.galEquiv g a) * f v g
  have hc (v) : c v ∈ Set.range (algebraMap (Completion v) (Ω v)) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    dsimp only [c]
    rw [map_sum]
    simp_rw [map_mul, he, ← emb_delta, ← AlgEquiv.mul_apply, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft (δ ι j v σ)) (fun g => emb ι j v (j.galEquiv g a) * f v g)
  choose y hy using hc
  have hyi : ∀ᶠ v : FinPl in cofinite, y (.inr v) ∈ v.adicCompletionIntegers F := by
    have ha : ∀ᶠ v : FinPl in cofinite, ∀ g : Q, emb ι j (.inr v) (j.galEquiv g a) ∈ integers ι j v :=
      eventually_all.mpr fun g => eventually_emb ι j (j.galEquiv g a)
    filter_upwards [ha, hi] with v hv hw
    apply (mem_integers_iff ι j v _).mp
    rw [hy]
    exact (integers ι j v).sum_mem fun g _ => (integers ι j v).mul_mem (hv g) (hw g)
  refine ⟨⟨fun v => y (.inl v), ⟨fun v => y (.inr v), hyi⟩⟩, ?_⟩
  rintro (v | v)
  · exact hy (.inl v)
  · exact hy (.inr v)

theorem interpolate (f : ∀ v : Place F, Q → Ω v)
    (he : ∀ v (σ : D v) g, σ (f v g) = f v (δ ι j v σ * g))
    (hi : ∀ᶠ v : FinPl in cofinite, ∀ g, f (.inr v) g ∈ integers ι j v) :
    ∃ x : Ā, ∀ v t, evaluate ι v t x = f v (j.quotient t) := by
  classical
  let b := Module.finBasis F E
  choose y hy using fun i => descend ι j f he hi (b.traceDual i)
  refine ⟨∑ i, (b i : AlgebraicClosure F) ⊗ₜ[F] y i, fun v t => ?_⟩
  rw [map_sum]
  simp_rw [evaluate_tmul, ← emb_apply ι j, hy, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, orthogonal j b]
  simp

/-- An abstract extension used only on the original subgroup of units. -/
private theorem extend_units {K L : Type u} [Field K] [Field L] [IsAlgClosed L]
    (m : Kˣ →* Lˣ) (hm : Function.Injective m) (p : Kˣ →* Lˣ) :
    ∃ r : Lˣ →* Lˣ, ∀ a, r (m a) = p a := by
  let f := m.toAdditive.toIntLinearMap
  have hf : Function.Injective f := fun _ _ e => Additive.toMul.injective (hm (congrArg Additive.toMul e))
  obtain ⟨q, hq⟩ := Resolution.Points.pull_surjective_algClosed L f hf
    (AddMonoidHom.toMultiplicativeLeft p.toAdditive)
  let r : Lˣ →* Lˣ :=
    { toFun := fun a => q.eval (Additive.ofMul a)
      map_one' := q.eval_zero
      map_mul' := fun a b => q.eval_add (Additive.ofMul a) (Additive.ofMul b) }
  refine ⟨r, fun a => ?_⟩
  exact congrArg (fun t : Resolution.Points (Additive Kˣ) L => t.eval (Additive.ofMul a)) hq

section Finite

variable (v : HeightOneSpectrum (𝓞 F))
local notation "w" => Subtype.val (j.finiteAbove ι v)
local notation "Ew" => HeightOneSpectrum.adicCompletion E w
local notation "L" => AlgebraicClosure (v.adicCompletion F)
local notation "Δ" => Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)

abbrev inc : Ewˣ →* Lˣ := Units.map (j.finiteEmbedding ι v).toMonoidHom

theorem inc_smul (σ : Δ) (x : Ewˣ) :
    inc ι j v (j.finiteRestriction ι v σ • x) = σ • inc ι j v x :=
  Units.ext (j.finiteRestriction_apply ι v σ x.val)

private theorem in_completion (x : Lˣ) (hx : ∀ σ : Δ, δ ι j (.inr v) σ = 1 → σ • x = x) :
    ∃ a : Ewˣ, inc ι j v a = x := by
  have : CharZero (v.adicCompletion F) := inferInstanceAs (CharZero (Completion (.inr v : Place F)))
  let : Algebra Ew L := (j.finiteEmbedding ι v).toRingHom.toAlgebra
  let : IsScalarTower (v.adicCompletion F) Ew L := IsScalarTower.of_algHom (j.finiteEmbedding ι v)
  have : IsGalois Ew L := IsGalois.tower_top_of_isGalois (v.adicCompletion F) Ew _
  have h : x.val ∈ Set.range (algebraMap Ew L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    let σ := τ.restrictScalars (v.adicCompletion F)
    have hr : j.finiteRestriction ι v σ = 1 := by
      apply AlgEquiv.ext
      intro y
      apply (j.finiteEmbedding ι v).injective
      exact (j.finiteRestriction_apply ι v σ y).trans (τ.commutes y)
    have hd : δ ι j (.inr v) σ = 1 := by
      apply j.galEquiv.injective
      change j.toGal ι (.inr v) (QuotientGroup.mk σ) = _
      rw [j.toGal_finite, hr, map_one, map_one]
    exact congrArg Units.val (hx σ hd)
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, map_zero] at ha
    exact x.ne_zero ha.symm
  exact ⟨Units.mk0 a ha0, Units.ext ha⟩

/-- The unramified projection on local units. The extension off the completed
field is used only to write the same monoid homomorphism on all characters. -/
private theorem retract (he : (j.finiteAbove ι v).val.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∃ r : Lˣ →* Lˣ,
      (∀ x : Lˣ, x.val ∈ integers ι j v → (x⁻¹).val ∈ integers ι j v → r x = x) ∧
      ∀ x : Lˣ, (∀ σ : Δ, δ ι j (.inr v) σ = 1 → σ • x = x) →
        (∀ σ : Δ, σ • r x = r (σ • x)) ∧ (r x).val ∈ integers ι j v := by
  obtain ⟨π, hπ, hp⟩ := exists_fixed_uniformizer v w he
  let p : Ewˣ →* Ewˣ :=
    { toFun := fun a => a * π ^ (unitsExponent w a).toAdd
      map_one' := by rw [map_one, toAdd_one, zpow_zero, one_mul]
      map_mul' := fun a b => by rw [map_mul, toAdd_mul, zpow_add]; ac_rfl }
  have hinc : Function.Injective (inc ι j v) := Units.map_injective (j.finiteEmbedding ι v).injective
  obtain ⟨r, hr⟩ := extend_units _ hinc ((inc ι j v).comp p)
  refine ⟨r, ?_, ?_⟩
  · rintro x ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    have hab : a * b = 1 := by
      apply (j.finiteEmbedding ι v).injective
      rw [map_mul, map_one]
      exact (congrArg₂ (· * ·) ea eb).trans (Units.mul_inv x)
    have hu : Valued.v a = 1 := by
      apply le_antisymm ha
      by_contra! h
      have hlt : Valued.v a * Valued.v b < 1 := mul_lt_one_of_lt_of_le h hb
      rw [← map_mul, hab, map_one] at hlt
      exact lt_irrefl _ hlt
    let y : Ewˣ := ⟨a, b, hab, (mul_comm _ _).trans hab⟩
    have ey : inc ι j v y = x := Units.ext ea
    have hy : unitsExponent w y = 1 := (unitsExponent_eq_one_iff w y).mpr hu
    rw [← ey, hr, MonoidHom.comp_apply]
    change inc ι j v (y * π ^ (unitsExponent w y).toAdd) = _
    rw [hy, toAdd_one, zpow_zero, mul_one]
  · intro x hx
    obtain ⟨a, rfl⟩ := in_completion ι j v x hx
    rw [hr, MonoidHom.comp_apply]
    constructor
    · intro σ
      rw [← inc_smul, ← inc_smul, hr, MonoidHom.comp_apply]
      apply congrArg (inc ι j v)
      have hu : unitsExponent w (j.finiteRestriction ι v σ • a) = unitsExponent w a :=
        unitsExponent_localAut v w _ a
      dsimp only [p, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [smul_mul', smul_zpow', hp, hu]
    · have hz : unitsExponent w (p a) = 1 := by
        apply Multiplicative.toAdd.injective
        change (unitsExponent w (a * π ^ (unitsExponent w a).toAdd)).toAdd = _
        rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hπ, toAdd_one, smul_eq_mul]
        ring
      exact ⟨_, ((unitsExponent_eq_one_iff w (p a)).mp hz).le, rfl⟩

end Finite

/-- The interpolation property for a family of local endomorphisms. -/
def Glues (R : ∀ v : Place F, (Ω v)ˣ →* (Ω v)ˣ) : Prop :=
  ∀ f : ∀ v : Place F, Γ → (Ω v)ˣ,
    (∀ v (σ : D v) g, σ • f v g = f v (decomp ι v σ * g)) →
    (∀ v g h, j.quotient g = j.quotient h → f v g = f v h) →
    ∃ x : Āˣ, ∀ v g, evaluateUnit ι v g x = R v (f v g)

private theorem glue_of_integral (R : ∀ v : Place F, (Ω v)ˣ →* (Ω v)ˣ)
    (he : ∀ v (x : (Ω v)ˣ), (∀ σ : D v, δ ι j v σ = 1 → σ • x = x) →
      ∀ σ : D v, σ • R v x = R v (σ • x))
    (hi : ∀ᶠ v : FinPl in cofinite, ∀ x : (Ω (F := F) (.inr v))ˣ,
      (∀ σ : D (F := F) (.inr v), δ ι j (.inr v) σ = 1 → σ • x = x) →
        (R (.inr v) x).val ∈ integers ι j v) : Glues ι j R := by
  have aux (f : ∀ v : Place F, Γ → (Ω v)ˣ)
      (hf : ∀ v (σ : D v) g, σ • f v g = f v (decomp ι v σ * g))
      (h : ∀ v g k, j.quotient g = j.quotient k → f v g = f v k) :
      ∃ x : Ā, ∀ v t, evaluate ι v t x = (R v (f v t)).val := by
    have hfix (v t) (σ : D v) (hs : δ ι j v σ = 1) : σ • f v t = f v t := by
      rw [hf]
      apply h
      rw [map_mul, show j.quotient (decomp ι v σ) = 1 from hs, one_mul]
    obtain ⟨s, hs⟩ := (show Function.Surjective j.quotient from QuotientGroup.mk_surjective).hasRightInverse
    let p (v : Place F) (g : Q) := (R v (f v (s g))).val
    have ep (v) (σ : D v) (g : Q) : σ (p v g) = p v (δ ι j v σ * g) := by
      refine congrArg Units.val (show σ • R v (f v (s g)) = R v (f v (s (δ ι j v σ * g))) from ?_)
      rw [he _ _ (hfix v _), hf]
      apply congrArg (R v)
      apply h
      rw [hs (δ ι j v σ * g), map_mul, hs g]
      rfl
    obtain ⟨x, hx⟩ := interpolate ι j p ep (hi.mono fun v hv g => hv _ (hfix _ _))
    refine ⟨x, fun v t => ?_⟩
    rw [hx]
    unfold p
    rw [h v _ t (hs _)]
  intro f hf h
  obtain ⟨x, hx⟩ := aux f hf h
  obtain ⟨y, hy⟩ := aux (fun v g => (f v g)⁻¹)
    (fun v σ g => by rw [smul_inv', hf]) (fun v g k he => congrArg Inv.inv (h v g k he))
  have hxy : x * y = 1 := by
    apply GeometricAdeles.ext ι
    intro v t
    rw [map_mul, hx, hy, map_inv, Units.mul_inv, map_one]
  exact ⟨⟨x, y, hxy, (mul_comm _ _).trans hxy⟩, fun v t => Units.ext (hx v t)⟩

/-- A common choice of local homomorphisms allows interpolation of every
finite-level equivariant family while preserving prescribed adelic coordinates. -/
theorem exists_glue {I : Type*} [Finite I] (z : I → Āˣ)
    (hz : ∀ a, ∀ g ∈ j.level.subgroup, actUnits g (z a) = z a) :
    ∃ R : ∀ v : Place F, (Ω v)ˣ →* (Ω v)ˣ, Glues ι j R ∧
      ∀ v a, R v (evaluateUnit ι v 1 (z a)) = evaluateUnit ι v 1 (z a) := by
  classical
  let good (v : FinPl) := (j.finiteAbove ι v).val.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
    ∀ a, (evaluateUnit ι (.inr v) 1 (z a)).val ∈ integers ι j v ∧
         ((evaluateUnit ι (.inr v) 1 (z a))⁻¹).val ∈ integers ι j v
  have hg : ∀ᶠ v : FinPl in cofinite, good v := by
    apply Filter.Eventually.and
    · exact above_cofinite ι j (P := fun w => w.asIdeal.ramificationIdx (𝓞 F) = 1)
        (eventually_cofinite.mpr (AdelicFunctoriality.finite_setOf_ramificationIdx_ne_one F E))
    · apply eventually_all.mpr
      intro a
      have ha (g : Γ) (h : g ∈ j.field.fixingSubgroup) : actUnits g (z a) = z a :=
        hz a g ((fixingSubgroup_fixedField_openNormalSubgroup j.level.subgroup).le h)
      obtain ⟨x, hx⟩ := exists_upTensor E (z a).val (fun g h => congrArg Units.val (ha g h))
      obtain ⟨y, hy⟩ := exists_upTensor E ((z a)⁻¹).val (fun g h => by
        change (actUnits g (z a)⁻¹).val = _
        rw [map_inv, ha g h])
      filter_upwards [eventually_tensor ι j x, eventually_tensor ι j y] with v h k
      rw [hx] at h
      rw [hy] at k
      rw [← map_inv]
      exact ⟨h, k⟩
  have aux (v : FinPl) : ∃ r : (Ω (F := F) (.inr v))ˣ →* (Ω (F := F) (.inr v))ˣ,
      (∀ a, r (evaluateUnit ι (.inr v) 1 (z a)) = evaluateUnit ι (.inr v) 1 (z a)) ∧
      ∀ x : (Ω (F := F) (.inr v))ˣ, (∀ σ : D (F := F) (.inr v), δ ι j (.inr v) σ = 1 → σ • x = x) →
        (∀ σ : D (F := F) (.inr v), σ • r x = r (σ • x)) ∧ (good v → (r x).val ∈ integers ι j v) := by
    by_cases hv : good v
    · obtain ⟨r, hr, hr'⟩ := retract ι j v hv.1
      exact ⟨r, fun a => hr _ (hv.2 a).1 (hv.2 a).2, fun x hx =>
        ⟨(hr' x hx).1, fun _ => (hr' x hx).2⟩⟩
    · exact ⟨MonoidHom.id _, fun _ => rfl, fun _ _ => ⟨fun _ => rfl, fun h => (hv h).elim⟩⟩
  choose r hr hr' using aux
  let R : ∀ v : Place F, (Ω v)ˣ →* (Ω v)ˣ
    | .inl _ => MonoidHom.id _
    | .inr v => r v
  refine ⟨R, glue_of_integral ι j R ?_ (hg.mono fun v hv x hx => (hr' v x hx).2 hv), ?_⟩
  · rintro (v|v) x hx
    · exact fun _ => rfl
    · exact (hr' v x hx).1
  · rintro (v|v) a
    · rfl
    · exact hr v a

end Langlands.Endoscopy.Rigid.Global.AdelicLevel.Interpolation
