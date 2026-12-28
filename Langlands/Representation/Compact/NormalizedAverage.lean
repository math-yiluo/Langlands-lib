import Langlands.Representation.Compact.InvertibleProOrder
import Langlands.Representation.Compact.CharZeroAverage

/-! # Normalized averaging over compact subgroups of invertible pro-order -/

noncomputable section
namespace Langlands.Compact

universe u v w z

variable {k : Type u} [Field k] {V : Type w} [AddCommGroup V] [Module k V]
  {W : Type z} [AddCommGroup W] [Module k W]

section Counting
variable {P X Y : Type*} [Group P] [MulAction P X] [MulAction P Y]

/-- The finite mean is unchanged by an equivariant pullback to a set whose
cardinality is invertible, provided the target is transitive. -/
theorem finiteMean_comp_of_isUnit [Fintype X] [Fintype Y] [MulAction.IsPretransitive P Y]
    (q : X →[P] Y) (hX : IsUnit (Fintype.card X : k)) (f : Y → V) :
    CharZero.finiteMean (k := k) (f ∘ q) = CharZero.finiteMean (k := k) f := by
  classical
  have hne : Fintype.card X ≠ 0 := fun e => hX.ne_zero (by rw [e, Nat.cast_zero])
  let y₀ := q (Classical.choice (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)))
  let c := Fintype.card {x // q x = y₀}
  have hc (y : Y) : Fintype.card {x // q x = y} = c := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P y y₀
    unfold c
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨g • x.val, by rw [map_smul, x.property, hg]⟩
      invFun := fun x => ⟨g⁻¹ • x.val, by rw [map_smul, x.property, ← hg, inv_smul_smul]⟩
      left_inv := fun x => Subtype.ext (inv_smul_smul g x.val)
      right_inv := fun x => Subtype.ext (smul_inv_smul g x.val) }
  have hcard : Fintype.card X = Fintype.card Y * c := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv q), Fintype.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsum : ∑ x, f (q x) = (c : k) • ∑ y, f y := by
    rw [← Fintype.sum_fiberwise q (fun x => f (q x)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [show ∀ x : {x // q x = y}, f (q x.val) = f y from fun x => congrArg f x.property,
      Finset.sum_const, Finset.card_univ, hc, Nat.cast_smul_eq_nsmul]
  have hu := (InvertibleProOrder.isUnit_of_dvd (show c ∣ Fintype.card X by
    rw [hcard]; exact dvd_mul_left _ _) hX).ne_zero
  simp only [CharZero.finiteMean, Function.comp_apply, hsum, smul_smul, hcard,
    Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hu, mul_one]

end Counting

section Level
variable {P : Type*} [Group P] (τ : Representation k P V)

/-- Any representatives of left cosets of a subgroup fixing `x` give the orbit mean.
The subgroup need not be normal. -/
theorem orbitMean_eq_sum_quotient (x : V) [Finite (CharZero.orbit τ x)]
    (U : Subgroup P) [Fintype (P ⧸ U)] (hu : IsUnit (U.index : k))
    (hx : ∀ g ∈ U, τ g x = x) (s : P ⧸ U → P)
    (hs : ∀ a, QuotientGroup.mk (s a) = a) :
    CharZero.orbitMean τ x = (Fintype.card (P ⧸ U) : k)⁻¹ • ∑ a, τ (s a) x := by
  let := Fintype.ofFinite (CharZero.orbit τ x)
  have he (g : P) (a : P ⧸ U) : τ (s (g • a)) x = τ g (τ (s a) x) := by
    have hq : (QuotientGroup.mk (g * s a) : P ⧸ U) = QuotientGroup.mk (s (g • a)) := by
      rw [hs]
      exact congrArg (g • ·) (hs a)
    have h := congrArg (τ (g * s a)) (hx _ (QuotientGroup.eq.mp hq))
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using h
  let q : (P ⧸ U) →[P] CharZero.orbit τ x :=
    { toFun := fun a => ⟨τ (s a) x, s a, rfl⟩
      map_smul' := fun g a => Subtype.ext (he g a) }
  rw [Subgroup.index, Nat.card_eq_fintype_card] at hu
  rw [CharZero.orbitMean_eq_finiteMean]
  exact (finiteMean_comp_of_isUnit q hu (fun y => y.val)).symm

end Level

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ρ : Representation k G V) (hρ : IsSmooth ρ)
  (A : Subgroup G) (hc : IsCompact (A : Set G)) (ha : InvertibleProOrder k A)

omit [IsTopologicalGroup G] in
include hρ in
theorem exists_open_fixing (x : V) :
    ∃ U : OpenSubgroup A, ∀ a ∈ U, ρ a.val x = x := by
  obtain ⟨U, hU⟩ := hρ x
  exact ⟨U.comap A.subtype continuous_subtype_val, fun a h => hU ⟨a.val, h⟩⟩

include hρ hc ha in
theorem isUnit_card_restrictedOrbit (x : V) :
    IsUnit (Nat.card (CharZero.orbit (ρ.comp A.subtype) x) : k) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let : MulAction A V := CharZero.representationAction (ρ.comp A.subtype)
  obtain ⟨U, hU⟩ := exists_open_fixing ρ hρ A x
  have hle : U.toSubgroup ≤ MulAction.stabilizer A x := fun a h => hU a h
  exact ha.isUnit_card_orbit x (Subgroup.isOpen_mono hle U.isOpen)

include hρ hc in
theorem finite_restrictedOrbit (x : V) : Finite (CharZero.orbit (ρ.comp A.subtype) x) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let : MulAction A V := CharZero.representationAction (ρ.comp A.subtype)
  obtain ⟨U, hU⟩ := exists_open_fixing ρ hρ A x
  have hle : U.toSubgroup ≤ MulAction.stabilizer A x := fun a h => hU a h
  let := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono hle U.isOpen)
  exact Finite.of_equiv (A ⧸ MulAction.stabilizer A x)
    (MulAction.orbitEquivQuotientStabilizer A x).symm

include hρ hc ha in
private theorem level_sum (U : OpenSubgroup A) [Fintype (A ⧸ U.toSubgroup)] (x : V)
    (hx : ∀ a ∈ U, ρ a.val x = x) :
    CharZero.orbitMean (ρ.comp A.subtype) x = (Fintype.card (A ⧸ U.toSubgroup) : k)⁻¹ •
      ∑ a : A ⧸ U.toSubgroup, ρ a.out.val x := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let := finite_restrictedOrbit ρ hρ A hc x
  exact orbitMean_eq_sum_quotient _ x U.toSubgroup (ha.isUnit_index _ U.isOpen) hx
    Quotient.out QuotientGroup.out_eq'

/-- The normalized projector for a compact subgroup of invertible pro-order.
It is evaluated by summing once over each distinct orbit vector. -/
def normalizedAverage : V →ₗ[k] V where
  toFun := CharZero.orbitMean (ρ.comp A.subtype)
  map_add' x y := by
    let : CompactSpace A := isCompact_iff_compactSpace.mp hc
    obtain ⟨U, hx⟩ := exists_open_fixing ρ hρ A x
    obtain ⟨T, hy⟩ := exists_open_fixing ρ hρ A y
    let := Fintype.ofFinite (A ⧸ (U ⊓ T).toSubgroup)
    have e := level_sum ρ hρ A hc ha (U ⊓ T)
    rw [e x (fun a h => hx a h.1), e y (fun a h => hy a h.2),
      e (x + y) (fun a h => by rw [map_add, hx a h.1, hy a h.2])]
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    let : CompactSpace A := isCompact_iff_compactSpace.mp hc
    obtain ⟨U, hx⟩ := exists_open_fixing ρ hρ A x
    let := Fintype.ofFinite (A ⧸ U.toSubgroup)
    have e := level_sum ρ hρ A hc ha U
    rw [e x hx, e (c • x) (fun a h => by rw [map_smul, hx a h])]
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

/-- The finite orbit formula. -/
theorem normalizedAverage_orbit (x : V) [Fintype (CharZero.orbit (ρ.comp A.subtype) x)] :
    normalizedAverage ρ hρ A hc ha x =
      (Fintype.card (CharZero.orbit (ρ.comp A.subtype) x) : k)⁻¹ •
        ∑ y : CharZero.orbit (ρ.comp A.subtype) x, y.val :=
  CharZero.orbitMean_eq_finiteMean _ _

/-- Any open level fixing the vector computes the same average, for arbitrary
representatives. In particular this applies to every open normal level. -/
theorem normalizedAverage_quotient (U : Subgroup A) (ho : IsOpen (U : Set A))
    [Fintype (A ⧸ U)] (x : V) (hx : ∀ a ∈ U, ρ a.val x = x)
    (s : A ⧸ U → A) (hs : ∀ a, QuotientGroup.mk (s a) = a) :
    normalizedAverage ρ hρ A hc ha x =
      (Fintype.card (A ⧸ U) : k)⁻¹ • ∑ a, ρ (s a).val x := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let := finite_restrictedOrbit ρ hρ A hc x
  exact orbitMean_eq_sum_quotient _ x U (ha.isUnit_index U ho) hx s hs

/-- The orbit sum agrees with the sum over all elements for a finite Hausdorff subgroup. -/
theorem normalizedAverage_finite [DiscreteTopology A] [Fintype A] (x : V) :
    normalizedAverage ρ hρ A hc ha x = (Fintype.card A : k)⁻¹ • ∑ a : A, ρ a.val x := by
  let D := CharZero.orbit (ρ.comp A.subtype) x
  let : Fintype D := @Fintype.ofFinite D (finite_restrictedOrbit ρ hρ A hc x)
  let q : A →[A] D :=
    { toFun := fun a => ⟨ρ a.val x, a, rfl⟩
      map_smul' := fun a g => Subtype.ext (by
        change ρ (a.val * g.val) x = ρ a.val (ρ g.val x)
        rw [map_mul]; rfl) }
  have hu := ha.isUnit_card
  rw [Nat.card_eq_fintype_card] at hu
  rw [normalizedAverage_orbit]
  exact (finiteMean_comp_of_isUnit q hu (fun y => y.val)).symm

theorem normalizedAverage_fixed {g : G} (hg : g ∈ A) (x : V) :
    ρ g (normalizedAverage ρ hρ A hc ha x) = normalizedAverage ρ hρ A hc ha x := by
  let := finite_restrictedOrbit ρ hρ A hc x
  exact CharZero.orbitMean_invariant (ρ.comp A.subtype) x ⟨g, hg⟩

theorem normalizedAverage_apply {g : G} (hg : g ∈ A) (x : V) :
    normalizedAverage ρ hρ A hc ha (ρ g x) = normalizedAverage ρ hρ A hc ha x :=
  CharZero.orbitMean_apply (ρ.comp A.subtype) ⟨g, hg⟩ x

/-- A linear test constant on an orbit takes that same value on the mean. -/
theorem map_normalizedAverage_const (f : V →ₗ[k] W) (x : V) (y : W)
    (h : ∀ g ∈ A, f (ρ g x) = y) : f (normalizedAverage ρ hρ A hc ha x) = y := by
  let D := CharZero.orbit (ρ.comp A.subtype) x
  let : Fintype D := @Fintype.ofFinite D (finite_restrictedOrbit ρ hρ A hc x)
  have hu := (isUnit_card_restrictedOrbit ρ hρ A hc ha x).ne_zero
  rw [Nat.card_eq_fintype_card] at hu
  change (Fintype.card D : k) ≠ 0 at hu
  have hf (d : D) : f d.val = y := by
    obtain ⟨a, ha⟩ := d.property
    rw [← ha]
    exact h a a.property
  rw [normalizedAverage_orbit, map_smul, map_sum]
  change (Fintype.card D : k)⁻¹ • ∑ d : D, f d.val = y
  simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hu, one_smul]

theorem normalizedAverage_id {x : V} (hx : ∀ g ∈ A, ρ g x = x) :
    normalizedAverage ρ hρ A hc ha x = x :=
  map_normalizedAverage_const ρ hρ A hc ha LinearMap.id x x hx

theorem normalizedAverage_isProj :
    LinearMap.IsProj (fixedVectors ρ A) (normalizedAverage ρ hρ A hc ha) :=
  ⟨fun x g => normalizedAverage_fixed ρ hρ A hc ha g.property x,
    fun _ hx => normalizedAverage_id ρ hρ A hc ha fun g hg => hx ⟨g, hg⟩⟩

theorem normalizedAverage_range :
    LinearMap.range (normalizedAverage ρ hρ A hc ha) = fixedVectors ρ A := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    exact normalizedAverage_fixed ρ hρ A hc ha g.property y
  · intro hx
    exact ⟨x, normalizedAverage_id ρ hρ A hc ha fun g hg => hx ⟨g, hg⟩⟩

@[simp] theorem normalizedAverage_idempotent (x : V) :
    normalizedAverage ρ hρ A hc ha (normalizedAverage ρ hρ A hc ha x) =
      normalizedAverage ρ hρ A hc ha x :=
  normalizedAverage_id ρ hρ A hc ha fun _ hg => normalizedAverage_fixed ρ hρ A hc ha hg x

/-- Intertwiners commute with the normalized projection. -/
theorem normalizedAverage_natural (ρ : Representation k G V) (hρ : IsSmooth ρ)
    (σ : Representation k G W) (hσ : IsSmooth σ) (A : Subgroup G)
    (hc : IsCompact (A : Set G)) (ha : InvertibleProOrder k A)
    (f : ρ.IntertwiningMap σ) (x : V) :
    f (normalizedAverage ρ hρ A hc ha x) = normalizedAverage σ hσ A hc ha (f x) := by
  have h := map_normalizedAverage_const ρ hρ A hc ha
    ((normalizedAverage σ hσ A hc ha).comp f.toLinearMap) x
    (normalizedAverage σ hσ A hc ha (f x)) (by
      intro g hg
      change normalizedAverage σ hσ A hc ha (f (ρ g x)) = _
      rw [f.isIntertwining ρ σ g x, normalizedAverage_apply _ _ _ _ _ hg])
  refine Eq.trans (normalizedAverage_id σ hσ A hc ha ?_).symm h
  intro g hg
  rw [← f.isIntertwining ρ σ, normalizedAverage_fixed _ _ _ _ _ hg]

/-- Formula for a finite continuous quotient in any universe, with a given
function describing the orbit map on that quotient. -/
theorem normalizedAverage_finiteQuotient {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] [Fintype Q] (q : A →* Q) (hq : Continuous q)
    (hs : Function.Surjective q) (x : V) (f : Q → V) (hf : ∀ a, ρ a.val x = f (q a)) :
    normalizedAverage ρ hρ A hc ha x = (Fintype.card Q : k)⁻¹ • ∑ b, f b := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q hs
  let := Fintype.ofEquiv Q e.toEquiv.symm
  have ho : IsOpen (q.ker : Set A) := (isOpen_discrete ({1} : Set Q)).preimage hq
  have hx (a : A) (ha : a ∈ q.ker) : ρ a.val x = x := by
    rw [hf, show q a = 1 from ha, ← map_one q, ← hf]
    simp
  rw [normalizedAverage_quotient ρ hρ A hc ha q.ker ho x hx Quotient.out QuotientGroup.out_eq',
    Fintype.card_congr e.toEquiv, ← Equiv.sum_comp e.toEquiv f]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hf]
  exact congrArg f (congrArg e (QuotientGroup.out_eq' a))

/-- Agreement with characteristic-zero averaging on compact open subgroups. -/
theorem normalizedAverage_eq_charZero [CharZero k] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    normalizedAverage ρ hρ K.toSubgroup hK InvertibleProOrder.of_charZero =
      CharZero.averageMap ρ hρ K hK := rfl

end Langlands.Compact
