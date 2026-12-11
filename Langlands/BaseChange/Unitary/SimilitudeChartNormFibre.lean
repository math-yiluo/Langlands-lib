import Langlands.BaseChange.Unitary.SimilitudeChartMultiplierNorms
import Langlands.BaseChange.Unitary.ChartTwistedClasses
import Langlands.BaseChange.CyclicAlgebraHilbert90
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # Norm fibres in the multiplier charts of unitary similitude groups -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula Langlands.Shimura.KottwitzLocal

namespace Langlands.BaseChange.Unitary

section Quotients

variable {A₀ A : Type*} [CommGroup A₀] [CommGroup A]

/-- Let `B'` lie in `R` and in `f(A₀) · S`. If a finite-index subgroup `Y₀` of `A₀` maps into
`R`, any subgroup containing `f(Y₀) · (R ∩ S)` has finite index in `B'`. -/
theorem finite_quotient_of_le_sup_inf (f : A₀ →* A) (Y₀ : Subgroup A₀) [Y₀.FiniteIndex]
    (S R den B' : Subgroup A) (hYR : Y₀.map f ≤ R) (hB' : B' ≤ (f.range ⊔ S) ⊓ R)
    (hden : Y₀.map f ⊔ (R ⊓ S) ≤ den) :
    Finite (B' ⧸ den.subgroupOf B') := by
  have hYX : (Y₀.map f).relIndex f.range ≠ 0 := by
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Subgroup.finiteIndex_of_le (le_sup_left : Y₀ ≤ Y₀ ⊔ f.ker)).index_ne_zero
  have hYS : (Y₀.map f ⊔ S).relIndex (f.range ⊔ S) ≠ 0 := by
    have hsup : f.range ⊔ S = f.range ⊔ (Y₀.map f ⊔ S) := by
      rw [← sup_assoc, sup_eq_left.mpr (Subgroup.map_le_range f Y₀)]
    rw [hsup, Subgroup.relIndex_sup_right]
    exact fun h => hYX (Subgroup.relIndex_eq_zero_of_le_left le_sup_left h)
  have hB : (Y₀.map f ⊔ S).relIndex B' ≠ 0 := fun h =>
    hYS (Subgroup.relIndex_eq_zero_of_le_right (hB'.trans inf_le_left) h)
  have hle : (Y₀.map f ⊔ S).subgroupOf B' ≤ den.subgroupOf B' := by
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    obtain ⟨y, hy, s, hs, hys⟩ := Subgroup.mem_sup.mp hx
    have hxR : (x : A) ∈ R := (hB' x.property).2
    have hsR : s ∈ R := by
      have hs' : s = y⁻¹ * x := by rw [← hys, inv_mul_cancel_left]
      rw [hs']
      exact R.mul_mem (R.inv_mem (hYR hy)) hxR
    rw [← hys]
    exact hden (Subgroup.mul_mem_sup hy (show s ∈ R ⊓ S from ⟨hsR, hs⟩))
  have : (den.subgroupOf B').FiniteIndex := ⟨fun h =>
    hB (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le hle))⟩
  exact Subgroup.finite_quotient_of_finiteIndex

/-- In a finite product of nonarchimedean local fields of characteristic zero, the squares have
finite index in the units. -/
theorem finiteIndex_range_sq_pi {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Field (K i)]
    [∀ i, CharZero (K i)] [∀ i, TopologicalSpace (K i)] [∀ i, ValuativeRel (K i)]
    [∀ i, IsNonarchimedeanLocalField (K i)] :
    ((powMonoidHom 2 : (∀ i, (K i)ˣ) →* ∀ i, (K i)ˣ).range).FiniteIndex := by
  classical
  have hle : (⨅ i, ((powMonoidHom 2 : (K i)ˣ →* (K i)ˣ).range).comap
      (Pi.evalMonoidHom (fun i => (K i)ˣ) i)) ≤
      (powMonoidHom 2 : (∀ i, (K i)ˣ) →* ∀ i, (K i)ˣ).range := by
    intro a ha
    have h : ∀ i, a i ∈ (powMonoidHom 2 : (K i)ˣ →* (K i)ˣ).range := fun i =>
      Subgroup.mem_iInf.mp ha i
    choose b hb using h
    exact ⟨b, funext hb⟩
  have hsurj : ∀ i, Function.Surjective (Pi.evalMonoidHom (fun i => (K i)ˣ) i) := fun i x =>
    ⟨Pi.mulSingle i x, Pi.mulSingle_eq_same (M := fun i => (K i)ˣ) i x⟩
  have hfin : (⨅ i, ((powMonoidHom 2 : (K i)ˣ →* (K i)ˣ).range).comap
      (Pi.evalMonoidHom (fun i => (K i)ˣ) i)).FiniteIndex :=
    Subgroup.finiteIndex_iInf fun i => ⟨by
      rw [Subgroup.index_comap_of_surjective _ (hsurj i)]
      exact (GaloisCohomology.Local.finiteIndex_range_powMonoidHom (by norm_num)).index_ne_zero⟩
  exact Subgroup.finiteIndex_of_le hle

end Quotients

section Scalars

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (σ : AlgebraInvolution R A)

/-- An invertible scalar `s` is a similitude with multiplier `s²`. -/
def scalarSimilitude (s : Rˣ) : σ.similitudes :=
  ⟨(AlgebraInvolution.scalarUnits s, s * s), by
    rw [σ.mem_similitudes_iff]
    change algebraMap R A s * σ (algebraMap R A s) = algebraMap R A ((s * s : Rˣ) : R)
    rw [σ.apply_algebraMap, Units.val_mul, map_mul]⟩

@[simp] theorem multiplier_scalarSimilitude (s : Rˣ) :
    σ.multiplier (scalarSimilitude σ s) = s * s := rfl

@[simp] theorem underlyingUnit_scalarSimilitude (s : Rˣ) :
    σ.underlyingUnit (scalarSimilitude σ s) = AlgebraInvolution.scalarUnits s := rfl

/-- Scalar similitudes are central. -/
theorem commute_scalarSimilitude (s : Rˣ) (g : σ.similitudes) :
    Commute (scalarSimilitude σ s) g :=
  Subtype.ext (Prod.ext (AlgebraInvolution.scalarUnits_commute s g.val.1).eq (mul_comm _ _))

end Scalars

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Stable conjugacy is preserved by conjugation in the similitude group. -/
theorem isStablyConjugate_conj {γ x : C.G} (h : C.IsStablyConjugate γ x) (g : C.G) :
    C.IsStablyConjugate γ (g⁻¹ * x * g) := by
  obtain ⟨hν, k, hk⟩ := h
  refine ⟨?_, (C.matrixUnit g)⁻¹ * k, ?_⟩
  · rw [hν, map_mul, map_mul, map_inv, mul_comm _ (C.multiplier x), mul_assoc,
      inv_mul_cancel, mul_one]
  · rw [map_mul, MulAut.mul_apply, hk, MulAut.conj_apply, map_mul, map_mul, map_inv, inv_inv]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The scalar norm is invariant under the cyclic generator. -/
theorem scalarNorm_generator (a : D.extension.Lˣ) :
    D.scalarNorm (Units.map D.generator.toRingHom.toMonoidHom a) = D.scalarNorm a :=
  Units.ext (Algebra.norm_eq_of_algEquiv D.generator (a : D.extension.L))

/-- A unit of the cyclic algebra fixed by the generator comes from the base field. -/
theorem exists_unitsMap_eq_of_fixed (a : D.extension.Lˣ)
    (ha : Units.map D.generator.toRingHom.toMonoidHom a = a) :
    ∃ t : Fˣ, Units.map (algebraMap F D.extension.L).toMonoidHom t = a := by
  have : Nontrivial D.extension.L := by
    obtain ⟨j⟩ := D.extension.nonempty
    exact Pi.nontrivial_at j
  have hinv : Units.map D.generator.toRingHom.toMonoidHom a⁻¹ = a⁻¹ := by
    rw [map_inv, ha]
  obtain ⟨u, hu⟩ := D.cyclic.2.2.2.2 _ (congrArg Units.val ha)
  obtain ⟨v, hv⟩ := D.cyclic.2.2.2.2 _ (congrArg Units.val hinv)
  have huv : u * v = 1 := (algebraMap F D.extension.L).injective (by
    rw [map_mul, hu, hv, map_one, Units.mul_inv])
  refine ⟨⟨u, v, huv, by rw [mul_comm, huv]⟩, Units.ext ?_⟩
  exact hu

variable [NeZero n]

/-- The upper scalar similitudes of base scalars are fixed by the cyclic action. -/
theorem action_scalarSimilitude (t : Fˣ) :
    D.action (scalarSimilitude D.upper.adjoint
      (Units.map (algebraMap F D.extension.L).toMonoidHom t)) =
      scalarSimilitude D.upper.adjoint (Units.map (algebraMap F D.extension.L).toMonoidHom t) := by
  set s := Units.map (algebraMap F D.extension.L).toMonoidHom t with hs_def
  have hs : D.generator (s : D.extension.L) = s := D.generator.commutes (t : F)
  apply Subtype.ext
  apply Prod.ext
  · change D.upper.matrixUnit (D.action _) = AlgebraInvolution.scalarUnits s
    rw [D.action_matrixUnit]
    apply Units.ext
    funext k i j
    have h1 := D.ambientAction_pow_apply 1 (AlgebraInvolution.scalarUnits s) k i j
    rw [pow_one, pow_one] at h1
    change (D.ambientAction (AlgebraInvolution.scalarUnits s)).val k i j = _
    rw [h1]
    change D.coefficientAction (fun w => D.upper.scalarMatrix s w i j) k =
      D.upper.scalarMatrix s k i j
    simp only [SimilitudeModel.scalarMatrix_apply]
    by_cases h : i = j
    · simp only [h, ite_true]
      change D.coefficientAction (D.upper.scalar s) k = _
      rw [D.coefficientAction_scalar, hs]
    · simp only [h, ite_false]
      exact congrFun (map_zero D.coefficientAction) k
  · change D.upper.multiplier (D.action _) = s * s
    rw [D.action_multiplier]
    apply Units.ext
    change D.generator ((s * s : D.extension.Lˣ) : D.extension.L) = _
    rw [Units.val_mul, map_mul, hs]

/-- Twisted conjugation preserves the norm relation. -/
theorem isNormOf_twistedConj {γ : D.base.G} {δ : D.upper.G} (h : D.IsNormOf γ δ)
    (g : D.upper.G) : D.IsNormOf γ (twistedConj D.action g δ) := by
  obtain ⟨hν, k, hk⟩ := h
  refine ⟨?_, (D.upper.matrixUnit g)⁻¹ * k, ?_⟩
  · rw [hν, twistedConj_apply]
    simp only [map_mul, map_inv, D.action_multiplier, D.scalarNorm_generator]
    rw [mul_right_comm, inv_mul_cancel, one_mul]
  · rw [map_mul, MulAut.mul_apply, hk, twistedConj_apply]
    unfold norm
    rw [orderedNorm_twistedConj, D.action_period, MulAut.one_apply, MulAut.conj_apply, map_mul,
      map_mul, map_inv, inv_inv]

end UnramifiedSimilitudeDatum

namespace SimilitudeChartDatum

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- The squares of the ordinary multiplier coordinates. -/
abbrev squares₀ : Subgroup D.A₀ := (powMonoidHom 2 : D.A₀ →* D.A₀).range

/-- Componentwise scalar similitudes of the ordinary groups. -/
def scalar₀ (t : D.A₀) : D.P₀ := fun i => scalarSimilitude (D.relative i).base.adjoint (t i)

theorem ν₀_scalar₀ (t : D.A₀) : D.ν₀ (D.scalar₀ t) = t ^ 2 :=
  funext fun i => (sq (t i)).symm

theorem scalar₀_mem_twistedCentralizer (t : D.A₀) (x : D.P₀) :
    D.scalar₀ t ∈ twistedCentralizer (MonoidHom.id D.P₀) x := by
  have hc : x * D.scalar₀ t = D.scalar₀ t * x :=
    funext fun i => (commute_scalarSimilitude _ (t i) (x i)).symm.eq
  rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, hc, inv_mul_cancel_left]

/-- Componentwise scalar similitudes of the extension groups at base scalars. -/
def scalarₑ (t : D.A₀) : D.Pₑ := fun i =>
  scalarSimilitude (D.relative i).upper.adjoint
    (Units.map (algebraMap (F i) (D.relative i).extension.L).toMonoidHom (t i))

theorem νₑ_scalarₑ (t : D.A₀) : D.νₑ (D.scalarₑ t) = D.extendScalars (t ^ 2) := by
  funext i
  change _ * _ = Units.map _ ((t ^ 2) i)
  rw [Pi.pow_apply, sq, map_mul]

theorem squares₀_le_map_twistedCentralizer (x : D.P₀) :
    D.squares₀.map (MonoidHom.id D.A₀) ≤ (twistedCentralizer (MonoidHom.id D.P₀) x).map D.ν₀ := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact ⟨D.scalar₀ t, D.scalar₀_mem_twistedCentralizer t x, D.ν₀_scalar₀ t⟩

/-- The cyclic action on the common scalars. -/
theorem scalarAction_scalarsₑ_eq (s : D.extension.Lˣ) :
    D.scalarAction (D.scalarsₑ s) =
      D.scalarsₑ (Units.map D.generator.toRingHom.toMonoidHom s) := by
  funext i
  apply Units.ext
  exact D.tensor_generator i 1 s.val

theorem coboundary_apply (b : D.Aₑ) : D.coboundary b = D.scalarAction b / b := rfl

/-- The multipliers fixed by the cyclic action are the base-changed multipliers. -/
theorem mem_range_extendScalars_of_fixed (b : D.Aₑ) (hb : D.scalarAction b = b) :
    b ∈ D.extendScalars.range := by
  have h : ∀ i, ∃ t : (F i)ˣ,
      Units.map (algebraMap (F i) (D.relative i).extension.L).toMonoidHom t = b i :=
    fun i => (D.relative i).exists_unitsMap_eq_of_fixed (b i) (congrFun hb i)
  choose t ht using h
  exact ⟨t, funext ht⟩

/-- A multiplier whose coboundary is a chart multiplier is, up to a chart multiplier, a
base-changed multiplier. -/
theorem Bₑσ_le [Nonempty I] (c : ChartMultiplierConstraint) :
    D.Bₑσ c ≤ (D.extendScalars.range ⊔ D.Cₑ c) ⊓ D.Bₑ := by
  rintro b ⟨hbB, hbQ⟩
  refine ⟨?_, hbB⟩
  have hQ : D.coboundary b ∈ D.Qₑ c := hbQ
  cases c with
  | one =>
    have h1 : D.coboundary b = 1 := Subgroup.mem_bot.1 hQ.2
    exact Subgroup.mem_sup_left (D.mem_range_extendScalars_of_fixed b (div_eq_one.mp h1))
  | common =>
    obtain ⟨s, hs⟩ := hQ.2
    have hN : D.scalars₀ (D.commonNorm s) = 1 := by
      rw [← D.scalarNorm_scalarsₑ, hs]
      exact D.scalarNorm_coboundary b
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hN0 : Algebra.norm F₀ (s : D.extension.L) = 1 := by
      have h := congrArg Units.val (congrFun hN i₀)
      apply (algebraMap F₀ (F i₀)).injective
      rw [map_one]
      exact h
    obtain ⟨y, hy⟩ := D.cyclic.exists_unit_div_sigma_eq_of_algebraNorm_eq_one s hN0
    have hy' : y / Units.map D.generator.toRingHom.toMonoidHom y = s := hy
    have hfix : D.scalarAction (b * D.scalarsₑ y) = b * D.scalarsₑ y := by
      have hb1 : D.scalarAction b = b * D.scalarsₑ s := by
        rw [hs, coboundary_apply, mul_div_cancel]
      rw [map_mul, hb1, D.scalarAction_scalarsₑ_eq, ← hy', mul_assoc, ← map_mul,
        div_mul_cancel]
    have hmem := Subgroup.mul_mem_sup (D.mem_range_extendScalars_of_fixed _ hfix)
      (show D.scalarsₑ y⁻¹ ∈ D.Cₑ .common from ⟨y⁻¹, rfl⟩)
    rwa [map_inv, mul_inv_cancel_right] at hmem

variable [NeZero n]

theorem action_scalarₑ (t : D.A₀) : D.action (D.scalarₑ t) = D.scalarₑ t :=
  funext fun i => (D.relative i).action_scalarSimilitude (t i)

theorem scalarₑ_mem_twistedCentralizer (t : D.A₀) (δ : D.Pₑ) :
    D.scalarₑ t ∈ twistedCentralizer D.action.toMonoidHom δ := by
  have hc : δ * D.scalarₑ t = D.scalarₑ t * δ :=
    funext fun i => (commute_scalarSimilitude _ _ (δ i)).symm.eq
  rw [mem_twistedCentralizer]
  change (D.scalarₑ t)⁻¹ * δ * D.action (D.scalarₑ t) = δ
  rw [D.action_scalarₑ, mul_assoc, hc, inv_mul_cancel_left]

theorem squares₀_le_map_twistedCentralizerₑ (δ : D.Pₑ) :
    D.squares₀.map D.extendScalars ≤ (twistedCentralizer D.action.toMonoidHom δ).map D.νₑ := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact ⟨D.scalarₑ t, D.scalarₑ_mem_twistedCentralizer t δ, D.νₑ_scalarₑ t⟩

/-- The cyclic action preserves the chart multipliers of the extension groups. -/
theorem scalarAction_mem_Qₑ (c : ChartMultiplierConstraint) {b : D.Aₑ} (hb : b ∈ D.Qₑ c) :
    D.scalarAction b ∈ D.Qₑ c := by
  obtain ⟨⟨x, rfl⟩, hC⟩ := hb
  refine ⟨⟨D.action x, D.νₑ_action x⟩, ?_⟩
  cases c with
  | one =>
    change D.νₑ x ∈ (⊥ : Subgroup D.Aₑ) at hC
    change D.scalarAction (D.νₑ x) ∈ (⊥ : Subgroup D.Aₑ)
    rw [Subgroup.mem_bot.1 hC, map_one]
    exact Subgroup.one_mem _
  | common =>
    obtain ⟨s, hs⟩ := hC
    rw [← hs, D.scalarAction_scalarsₑ_eq]
    exact ⟨_, rfl⟩

theorem Qₑ_le_Bₑσ (c : ChartMultiplierConstraint) : D.Qₑ c ≤ D.Bₑσ c := fun _ hb =>
  ⟨hb.1, (D.Qₑ c).div_mem (D.scalarAction_mem_Qₑ c hb) hb⟩

/-- Multipliers of the twisted centralizer have trivial coboundary. -/
theorem map_twistedCentralizer_le_Bₑσ (c : ChartMultiplierConstraint) (δ : D.Pₑ) :
    (twistedCentralizer D.action.toMonoidHom δ).map D.νₑ ≤ D.Bₑσ c := by
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨⟨t, rfl⟩, ?_⟩
  have h : D.νₑ (t⁻¹ * δ * D.action t) = D.νₑ δ := congrArg D.νₑ ht
  rw [map_mul, map_mul, map_inv, mul_right_comm] at h
  have h2 : (D.νₑ t)⁻¹ * D.νₑ (D.action t) = 1 :=
    mul_right_cancel (b := D.νₑ δ) (by rw [h, one_mul])
  have h1 : D.coboundary (D.νₑ t) = 1 := by
    rw [coboundary_apply, ← D.νₑ_action, div_eq_one]
    exact (inv_mul_eq_one.mp h2).symm
  change D.coboundary (D.νₑ t) ∈ D.Qₑ c
  rw [h1]
  exact Subgroup.one_mem _

omit [NeZero n] in
/-- The ordinary chart classes in an ambient class are indexed by the multiplier quotient. -/
theorem chartClassIndexing₀ [Finite I] (c : ChartMultiplierConstraint) (x : D.J₀ c) :
    ChartClassIndexing D.ν₀ (D.C₀ c) D.B₀ (MonoidHom.id D.P₀) x := by
  have : D.squares₀.FiniteIndex := finiteIndex_range_sq_pi (K := F)
  refine chartClassIndexing_of_finite _ _ _ _ x le_rfl
    (sup_le (Subgroup.map_le_range _ _) inf_le_left) ?_ ?_
  · exact finite_quotient_of_le_sup_inf (MonoidHom.id D.A₀) D.squares₀ (D.C₀ c) D.ν₀.range _
      D.B₀ ((D.squares₀_le_map_twistedCentralizer x.val).trans (Subgroup.map_le_range _ _))
      (fun b hb => ⟨Subgroup.mem_sup_left ⟨b, rfl⟩, hb⟩)
      (sup_le_sup_right (D.squares₀_le_map_twistedCentralizer x.val) _)
  · intro g
    exact ⟨fun _ => ⟨g, rfl⟩, fun _ => twistedConj_id_mem_comap D.ν₀ (D.C₀ c) x g⟩

/-- The twisted chart classes in an ambient twisted class are indexed by the multiplier
quotient. -/
theorem chartClassIndexingₑ [Finite I] [Nonempty I] (c : ChartMultiplierConstraint)
    (δ : D.Jₑ c) :
    ChartClassIndexing D.νₑ (D.Cₑ c) (D.Bₑσ c) D.action.toMonoidHom δ := by
  have : D.squares₀.FiniteIndex := finiteIndex_range_sq_pi (K := F)
  refine chartClassIndexing_of_finite _ _ _ _ δ inf_le_left
    (sup_le (D.map_twistedCentralizer_le_Bₑσ c δ.val) (D.Qₑ_le_Bₑσ c)) ?_ ?_
  · exact finite_quotient_of_le_sup_inf D.extendScalars D.squares₀ (D.Cₑ c) D.Bₑ _ (D.Bₑσ c)
      ((D.squares₀_le_map_twistedCentralizerₑ δ.val).trans (Subgroup.map_le_range _ _))
      (D.Bₑσ_le c) (sup_le_sup_right (D.squares₀_le_map_twistedCentralizerₑ δ.val) _)
  · intro g
    exact twistedConj_mem_comap_iff D.νₑ (D.Cₑ c) D.action.toMonoidHom
      D.scalarAction.toMonoidHom (fun g => D.νₑ_action g) δ g

/-- The ordinary multiplier of a norm is the scalar norm of the extension multiplier. -/
theorem ν₀_eq_scalarNorm {γ : D.P₀} {δ : D.Pₑ} (hδ : δ ∈ D.ambientNormFibre γ) :
    D.ν₀ γ = D.scalarNorm (D.νₑ δ) :=
  funext fun i => (hδ i).1

theorem twistedConj_mem_ambientNormFibre {γ : D.P₀} {δ : D.Pₑ}
    (hδ : δ ∈ D.ambientNormFibre γ) (g : D.Pₑ) :
    twistedConj D.action g δ ∈ D.ambientNormFibre γ := fun i =>
  (D.relative i).isNormOf_twistedConj (hδ i) (g i)

/-- An ambient norm can be twisted to any multiplier of the right scalar norm. -/
theorem exists_twistedConj_multiplier_eq {γ : D.P₀} {δ : D.Pₑ}
    (hδ : δ ∈ D.ambientNormFibre γ) {b : D.Aₑ} (hb : b ∈ D.Bₑ)
    (hN : D.scalarNorm b = D.ν₀ γ) :
    ∃ g : D.Pₑ, D.νₑ (twistedConj D.action g δ) = b ∧
      twistedConj D.action g δ ∈ D.ambientNormFibre γ := by
  have hmem : b / D.νₑ δ ∈ D.Bₑ ⊓ D.scalarNorm.ker :=
    ⟨D.Bₑ.div_mem hb ⟨δ, rfl⟩, by
      change D.scalarNorm (b / D.νₑ δ) = 1
      rw [map_div, hN, D.ν₀_eq_scalarNorm hδ, div_self']⟩
  rw [D.Bₑ_inf_ker_scalarNorm] at hmem
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hmem
  refine ⟨g, ?_, D.twistedConj_mem_ambientNormFibre hδ g⟩
  change D.νₑ (twistedConj D.action.toMonoidHom g δ) = b
  rw [map_twistedConj]
  change D.νₑ δ * (D.νₑ (D.action g) / D.νₑ g) = b
  rw [D.νₑ_action, ← coboundary_apply, hg, mul_div_cancel]

/-- The chart norm fibre is nonempty exactly under the scalar norm condition, when the
ambient norm fibre is nonempty. -/
theorem normFibre_nonempty_iff (c : ChartMultiplierConstraint) (γ : D.J₀ c) :
    (D.normFibre c γ).Nonempty ↔
      D.ScalarNormCondition c γ ∧ (D.ambientNormFibre γ.val).Nonempty := by
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨⟨D.νₑ δ.val, ⟨⟨δ.val, rfl⟩, δ.property⟩, (D.ν₀_eq_scalarNorm hδ).symm⟩, δ.val, hδ⟩
  · rintro ⟨⟨b, hb, hN⟩, δ, hδ⟩
    obtain ⟨g, hg, hgδ⟩ := D.exists_twistedConj_multiplier_eq hδ hb.1 hN
    refine ⟨⟨twistedConj D.action g δ, ?_⟩, hgδ⟩
    change D.νₑ (twistedConj D.action g δ) ∈ D.Cₑ c
    rw [hg]
    exact hb.2

omit [NeZero n] in
theorem twistedCentralizer_J₀ (c : ChartMultiplierConstraint) (x : D.J₀ c) :
    twistedCentralizer (MonoidHom.id (D.J₀ c)) x =
      (twistedCentralizer (MonoidHom.id D.P₀) x.val).comap (D.J₀ c).subtype :=
  twistedCentralizer_subgroup (D.J₀ c) (MonoidHom.id D.P₀) (MonoidHom.id _) (fun _ => rfl) x

theorem twistedCentralizer_Jₑ (c : ChartMultiplierConstraint) (δ : D.Jₑ c) :
    twistedCentralizer (D.chartTwist c) δ =
      (twistedCentralizer D.action.toMonoidHom δ.val).comap (D.Jₑ c).subtype :=
  twistedCentralizer_subgroup (D.Jₑ c) D.action.toMonoidHom (D.chartTwist c) (fun _ => rfl) δ

omit [NeZero n] in
/-- Class representatives of the stable classes in each factor give class representatives of
the ordinary chart fibre. -/
theorem nonempty_conjugacyRepresentatives_ordinaryFibre [Finite I]
    (c : ChartMultiplierConstraint) (γ : D.J₀ c)
    (h : ∀ i, Nonempty (ConjugacyRepresentatives (MonoidHom.id (D.relative i).base.G)
      {x | (D.relative i).base.IsStablyConjugate (γ.val i) x})) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id (D.J₀ c)) (D.ordinaryFibre c γ)) := by
  have hY := nonempty_conjugacyRepresentatives_pi (fun i => MonoidHom.id (D.relative i).base.G)
    (MonoidHom.id D.P₀) (fun _ _ => rfl) _ h
  refine nonempty_conjugacyRepresentatives_comap D.ν₀ (D.C₀ c) (MonoidHom.id D.P₀)
    (MonoidHom.id (D.J₀ c)) (fun _ => rfl) (fun _ => D.B₀) (D.ordinaryFibre c γ) _ hY
    (fun x hx => hx) ?_ (fun x _ => D.chartClassIndexing₀ c x)
  intro x hx g _ i
  exact (D.relative i).base.isStablyConjugate_conj (hx i) (g i)

/-- Twisted class representatives of the norm fibres in each factor give twisted class
representatives of the chart norm fibre. -/
theorem nonempty_conjugacyRepresentatives_normFibre [Finite I] [Nonempty I]
    (c : ChartMultiplierConstraint) (γ : D.J₀ c)
    (h : ∀ i, Nonempty (ConjugacyRepresentatives (D.relative i).action.toMonoidHom
      {δ | (D.relative i).IsNormOf (γ.val i) δ})) :
    Nonempty (ConjugacyRepresentatives (D.chartTwist c) (D.normFibre c γ)) := by
  have hY := nonempty_conjugacyRepresentatives_pi (fun i => (D.relative i).action.toMonoidHom)
    D.action.toMonoidHom (fun _ _ => rfl) _ h
  exact nonempty_conjugacyRepresentatives_comap D.νₑ (D.Cₑ c) D.action.toMonoidHom
    (D.chartTwist c) (fun _ => rfl) (fun _ => D.Bₑσ c) (D.normFibre c γ)
    (D.ambientNormFibre γ.val) hY (fun x hx => hx)
    (fun x hx g _ => D.twistedConj_mem_ambientNormFibre hx g)
    (fun x _ => D.chartClassIndexingₑ c x)

/-- The chart norm fibre comparison, given class representatives of the regular stable classes
and of the regular norm fibres in every factor. -/
theorem chartNormFibreComparison_of_representatives [Finite I] [Nonempty I]
    (c : ChartMultiplierConstraint)
    (h₀ : ∀ γ : D.J₀ c, D.IsRegular γ.val → ∀ i,
      Nonempty (ConjugacyRepresentatives (MonoidHom.id (D.relative i).base.G)
        {x | (D.relative i).base.IsStablyConjugate (γ.val i) x}))
    (hₑ : ∀ γ : D.J₀ c, D.IsRegular γ.val → ∀ i,
      Nonempty (ConjugacyRepresentatives (D.relative i).action.toMonoidHom
        {δ | (D.relative i).IsNormOf (γ.val i) δ})) :
    ChartNormFibreComparison D c :=
  ⟨D.scalarNorm_scalarsₑ, D.map_scalarNorm_Qₑ_le c, D.Bₑ_inf_ker_scalarNorm, fun γ hγ =>
    ⟨D.normFibre_nonempty_iff c γ,
      fun _ hδ _ hb hN => D.exists_twistedConj_multiplier_eq hδ hb.1 hN,
      fun x _ => D.chartClassIndexing₀ c x, fun δ _ => D.chartClassIndexingₑ c δ,
      fun x _ => D.twistedCentralizer_J₀ c x, fun δ _ => D.twistedCentralizer_Jₑ c δ,
      D.nonempty_conjugacyRepresentatives_ordinaryFibre c γ (h₀ γ hγ),
      D.nonempty_conjugacyRepresentatives_normFibre c γ (hₑ γ hγ)⟩⟩

/-- The chart norm fibre comparison follows from the description of regular classes in every
factor. -/
theorem chartNormFibreComparison_of_classDescription [Finite I] [Nonempty I]
    (c : ChartMultiplierConstraint)
    (h : ∀ i, UnramifiedSimilitudeRegularClassDescription (D.relative i)) :
    ChartNormFibreComparison D c :=
  D.chartNormFibreComparison_of_representatives c
    (fun γ hγ i => (h i (γ.val i) (hγ i)).2.2.2.2.2.2.2.2.2.2.1)
    (fun γ hγ i => (h i (γ.val i) (hγ i)).2.2.2.2.2.2.2.2.2.2.2)

end SimilitudeChartDatum

end Langlands.BaseChange.Unitary
