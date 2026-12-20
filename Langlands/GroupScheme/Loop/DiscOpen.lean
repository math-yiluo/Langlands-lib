import Langlands.Ngo.Local.CameralApproximation
import Langlands.CommutativeAlgebra.MvPowerSeriesFactorial
import Langlands.AnthropicFLT.Theorems.Thm_IsAdicComplete_of_finite_of_isNoetherianRing
import Langlands.AlgebraicGeometry.SmoothReducedBase
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Uniform control of the punctured disc for nearby sections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Langlands.Ngo.Local
universe u

namespace Langlands.GroupScheme.Loop.DiscOpen

variable (k kv k' : Type u) [Field k] [Field kv] [Field k'] [Algebra k kv] [Algebra k k']

/-- Ideal of the special fibre over the extended constants. -/
abbrev specialIdeal : Ideal (DiscExtension k kv k') :=
  Ideal.span {algebraMap (PowerSeries kv) (DiscExtension k kv k') PowerSeries.X}

/-- The open complement of the special fibre of the extended disc. -/
def punctured : (Spec (CommRingCat.of (DiscExtension k kv k'))).Opens :=
  PrimeSpectrum.basicOpen (algebraMap (PowerSeries kv) (DiscExtension k kv k') PowerSeries.X)

theorem complete [FiniteDimensional k k'] :
    IsAdicComplete (specialIdeal k kv k') (DiscExtension k kv k') := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries kv)) (PowerSeries kv) :=
    Langlands.CommutativeAlgebra.MvPowerSeriesFactorial.isAdicComplete_maximalIdeal kv Unit
  have h := IsAdicComplete.of_finite_of_isNoetherianRing
    (IsLocalRing.maximalIdeal (PowerSeries kv)) (DiscExtension k kv k')
  have h' := (IsAdicComplete.map_algebraMap_iff (S := DiscExtension k kv k') _ _).mpr h
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton] at h'
  exact h'

theorem reduced [Finite k] [FiniteDimensional k k'] : _root_.IsReduced (DiscExtension k kv k') := by
  have : Algebra.Etale k k' :=
    ⟨Algebra.FormallyEtale.of_isSeparable k k', Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact Langlands.AlgebraicGeometry.SmoothReducedBase.isReduced_of_smooth (PowerSeries kv) _

open PrimeSpectrum in
theorem dense [Finite k] [FiniteDimensional k k'] :
    Dense (punctured k kv k' : Set (Spec (CommRingCat.of (DiscExtension k kv k')))) := by
  have := reduced k kv k'
  let t := algebraMap (PowerSeries kv) (DiscExtension k kv k') PowerSeries.X
  change Dense (basicOpen t : Set (PrimeSpectrum (DiscExtension k kv k')))
  rw [dense_iff_inter_open]
  rintro U hU ⟨p, hp⟩
  obtain ⟨_, ⟨a, rfl⟩, ha, h⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp hU p hp
  have hne : a ≠ 0 := fun he => (mem_basicOpen a p).mp ha (he ▸ p.asIdeal.zero_mem)
  have hta : t * a ≠ 0 := by
    rw [show t * a = (PowerSeries.X : PowerSeries kv) • a from (Algebra.smul_def _ _).symm]
    exact smul_ne_zero PowerSeries.X_ne_zero hne
  have hne' : basicOpen (t * a) ≠ ⊥ := by
    rw [ne_eq, PrimeSpectrum.basicOpen_eq_bot_iff, isNilpotent_iff_eq_zero]
    exact hta
  rw [basicOpen_mul] at hne'
  have hna : (basicOpen t ⊓ basicOpen a : Set (PrimeSpectrum (DiscExtension k kv k'))).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    exact hne' (SetLike.coe_injective he)
  obtain ⟨x, hx, hy⟩ := hna
  exact ⟨x, h hy, hx⟩

variable {k kv k'} {R : Type u} [CommRing R] {Y : Scheme.{u}}

private def value (x : Spec (CommRingCat.of R) ⟶ Y) (f : Γ(Y, ⊤)) : R :=
  (x.appTop ≫ (Scheme.ΓSpecIso _).hom) f

private theorem value_comp {T : Type u} [CommRing T] (φ : R →+* T)
    (x : Spec (CommRingCat.of R) ⟶ Y) (f : Γ(Y, ⊤)) :
    value (Spec.map (CommRingCat.ofHom φ) ≫ x) f = φ (value x f) := by
  unfold value
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

private theorem value_open (x : Spec (CommRingCat.of R) ⟶ Y) (f : Γ(Y, ⊤)) :
    x ⁻¹ᵁ Y.basicOpen f = PrimeSpectrum.basicOpen (value x f) := by
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  rfl

private theorem punctured_le [FiniteDimensional k k'] (a : PowerSeries kv) (ha : a ≠ 0)
    (b : DiscExtension k kv k') (hb : b - algebraMap (PowerSeries kv) (DiscExtension k kv k') a ∈
      specialIdeal k kv k' ^ (a.order.toNat + 1)) :
    punctured k kv k' ≤ PrimeSpectrum.basicOpen b := by
  let φ := algebraMap (PowerSeries kv) (DiscExtension k kv k')
  let t := φ PowerSeries.X
  let n := a.order.toNat
  obtain ⟨u, hu⟩ := (PowerSeries.isUnit_divided_by_X_pow_order ha).map φ
  have he : t ^ n * ↑u = φ a := by
    rw [hu, ← map_pow, ← map_mul, PowerSeries.X_pow_order_mul_divXPowOrder]
  rw [specialIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
  obtain ⟨z, hz⟩ := hb
  have hc := complete k kv k'
  have ht : t ∈ Ideal.jacobson (⊥ : Ideal (DiscExtension k kv k')) :=
    IsAdicComplete.le_jacobson_bot (specialIdeal k kv k') (Ideal.subset_span (Set.mem_singleton _))
  have hv := (Ideal.mem_jacobson_bot.mp ht (z * ↑u⁻¹)).mul u.isUnit
  have he' : b = t ^ n * ((t * (z * ↑u⁻¹) + 1) * ↑u) := by
    change b - φ a = t ^ (n + 1) * z at hz
    rw [add_mul, mul_assoc, mul_assoc z, Units.inv_mul, mul_one, one_mul, mul_add, he,
      ← mul_assoc, ← pow_succ]
    exact (sub_eq_iff_eq_add.mp hz)
  intro p hp
  rw [PrimeSpectrum.mem_basicOpen, he']
  intro h
  rcases p.isPrime.mem_or_mem h with h|h
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp hp (p.isPrime.mem_of_pow_mem _ h)
  · exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hv)

/-- If an arc meets an open at the generic point, a single order of approximation
forces every nearby arc over any finite extension of constants into the open on
the whole punctured extended disc. -/
theorem uniform (k : Type u) [Field k] [Algebra k kv] [IsAffine Y]
    (x : Spec (CommRingCat.of (PowerSeries kv)) ⟶ Y) (U : Y.Opens)
    (hx : ∃ y, (discGenericPoint kv ≫ x) y ∈ U) :
    ∃ N : ℕ, ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      (d : Spec (CommRingCat.of (DiscExtension k kv k')) ⟶ Y),
      discReduction k kv k' N ≫ d = discReduction k kv k' N ≫ discExtensionMap k kv k' ≫ x →
      punctured k kv k' ≤ d ⁻¹ᵁ U := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨f, hf, hm⟩ := (isAffineOpen_top Y).exists_basicOpen_le (V := U) ⟨_, hy⟩ trivial
  have h : value x f ≠ 0 := by
    intro he
    change discGenericPoint kv y ∈ x ⁻¹ᵁ Y.basicOpen f at hm
    rw [value_open, he, PrimeSpectrum.basicOpen_zero] at hm
    exact hm
  refine ⟨(value x f).order.toNat + 1, ?_⟩
  intro k' _ _ _ d hd
  have he := congrArg (fun q => value q f) hd
  dsimp only [discReduction, discExtensionMap] at he
  rw [value_comp, value_comp, value_comp] at he
  have ht := punctured_le (k := k) (k' := k') _ h (value d f) (Ideal.Quotient.eq.mp he)
  rw [← value_open] at ht
  exact ht.trans (Scheme.Hom.preimage_mono d hf)

end Langlands.GroupScheme.Loop.DiscOpen
