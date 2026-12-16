import Langlands.Endoscopy.Real.RealEllipticWeylSumStatement

/-! # Characters of the elliptic fibre product -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPairing
open EllipticWeil (normalClass)

universe u

namespace EllipticCompound

variable {m : ℕ} {Y : Type u} [CommGroup Y] [TopologicalSpace Y]
  (π : Y →ₜ* (Fin m → Circle))

/-- A twisted cycle together with a lift of its ordinary coordinates. -/
def compatible : Subgroup (cycles m × Y) where
  carrier := {x | ∀ i, x.1.val.2 (some i) = Circle.toUnits (π x.2 i)}
  one_mem' := by intro i; change 1 = Circle.toUnits (π 1 i); simp
  mul_mem' := by
    intro x y hx hy i
    change x.1.val.2 (some i) * y.1.val.2 (some i) = Circle.toUnits (π (x.2 * y.2) i)
    rw [hx, hy, map_mul, Pi.mul_apply, map_mul]
  inv_mem' := by
    intro x hx i
    change (x.1.val.2 (some i))⁻¹ = Circle.toUnits (π x.2⁻¹ i)
    rw [hx, map_inv, Pi.inv_apply, map_inv]

/-- A change of twisted representative leaves the lift unchanged. -/
def changeLift : Points m →* compatible π where
  toFun a := ⟨(boundary m a, 1), by
    intro i
    change (boundary m a).val.2 (some i) = Circle.toUnits (π 1 i)
    rw [boundary_fixed, map_one, Pi.one_apply, map_one]⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' a b := Subtype.ext (Prod.ext (map_mul _ _ _) (one_mul _).symm)

abbrev Lifted := compatible π ⧸ (changeLift π).range

def invariant : compatible π →* Lifted π := QuotientGroup.mk' _

/-- The map induced by including the fibre product in the direct product. -/
def inclusion : Lifted π →ₜ* (H1 m × Y) := by
  let f : compatible π →* H1 m × Y :=
    ((classOf m).prodMap (MonoidHom.id Y)).comp (compatible π).subtype
  have hf : (changeLift π).range ≤ f.ker := by
    rintro _ ⟨a, rfl⟩
    exact Prod.ext ((classOf_eq_one (boundary m a)).mpr ⟨a, rfl⟩) rfl
  refine ⟨QuotientGroup.lift _ f hf, ?_⟩
  rw [(QuotientGroup.isQuotientMap_mk (changeLift π).range).continuous_iff]
  exact Continuous.prodMk (QuotientGroup.continuous_mk.comp (continuous_fst.comp continuous_subtype_val))
    (continuous_snd.comp continuous_subtype_val)

@[simp] theorem inclusion_invariant (x : compatible π) :
    inclusion π (invariant π x) = (classOf m x.val.1, x.val.2) := rfl

theorem inclusion_injective : Function.Injective (inclusion π) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
  change inclusion π (invariant π p) = 1 → invariant π p = 1
  rw [inclusion_invariant]
  intro h
  obtain ⟨g, hg⟩ := (classOf_eq_one p.val.1).mp (congrArg Prod.fst h)
  exact (QuotientGroup.eq_one_iff p).mpr ⟨g, Subtype.ext (Prod.ext hg (congrArg Prod.snd h).symm)⟩

/-- The parameter pair before quotienting by the common torus. -/
abbrev Parameters (m : ℕ) (Y : Type u) [CommGroup Y] [TopologicalSpace Y] :=
  EllipticWeil.H1 m × (Y →ₜ* ℂˣ)

/-- Pull the product character back along the inclusion. -/
def restrict (P : Pairing m) : Parameters m Y →* (Lifted π →ₜ* ℂˣ) where
  toFun d := ((P d.1).coprod d.2).comp (inclusion π)
  map_one' := by
    ext x : 1
    change P 1 (inclusion π x).1 * 1 = 1
    rw [map_one, mul_one]; rfl
  map_mul' a b := by
    ext x : 1
    change P (a.1 * b.1) (inclusion π x).1 * (a.2 (inclusion π x).2 * b.2 (inclusion π x).2) =
      P a.1 (inclusion π x).1 * a.2 (inclusion π x).2 *
        (P b.1 (inclusion π x).1 * b.2 (inclusion π x).2)
    rw [map_mul, ContinuousMonoidHom.mul_apply, mul_mul_mul_comm]

theorem restrict_invariant (P : Pairing m) (d : Parameters m Y) (x : compatible π) :
    restrict π P d (invariant π x) = P d.1 (classOf m x.val.1) * d.2 x.val.2 := rfl

/-- Pull back a weight on the common torus along the connected projection. -/
def pull : Multiplicative (Fin m → ℤ) →* (Y →ₜ* ℂˣ) where
  toFun n :=
    { toFun := fun y => ∏ i, Circle.toUnits (π y i) ^ n.toAdd i
      map_one' := by simp
      map_mul' := by intros; simp [mul_zpow, Finset.prod_mul_distrib]
      continuous_toFun := by
        have hc : Continuous Circle.toUnits :=
          Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
        exact continuous_finsetProd _ fun i _ =>
          (hc.comp ((continuous_apply i).comp π.continuous)).zpow _ }
  map_one' := by
    ext y : 1
    change (∏ i, Circle.toUnits (π y i) ^ (0 : ℤ)) = 1
    simp
  map_mul' a b := by
    ext y : 1
    change (∏ i, Circle.toUnits (π y i) ^ (a.toAdd i + b.toAdd i)) =
      (∏ i, Circle.toUnits (π y i) ^ a.toAdd i) * (∏ i, Circle.toUnits (π y i) ^ b.toAdd i)
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- The common weight acts with opposite signs on the two characters. -/
def anti : Multiplicative (Fin m → ℤ) →* Parameters m Y where
  toFun n := (normalClass m (1, n), (pull π n)⁻¹)
  map_one' := by simp [show ((1 : PairSigns m), (1 : Multiplicative (Fin m → ℤ))) = 1 from rfl]
  map_mul' a b := by
    refine Prod.ext ?_ ?_
    · change normalClass m (1, a * b) = normalClass m (1, a) * normalClass m (1, b)
      rw [← map_mul]; simp
    · change (pull π (a * b))⁻¹ = (pull π a)⁻¹ * (pull π b)⁻¹
      rw [map_mul]
      ext y : 1
      exact mul_inv (pull π a y) (pull π b y)

def common : Subgroup (Parameters m Y) := (anti π).range

abbrev Dual := Parameters m Y ⧸ common π

instance common_normal : (common π).Normal where
  conj_mem x hx y := by
    have h : y * x * y⁻¹ = x := (congrArg (· * y⁻¹) (mul_comm y x)).trans
      (mul_inv_cancel_right x y)
    rw [h]
    exact hx

def project : Parameters m Y →* Dual π := QuotientGroup.mk' _

/-- In ordinary sign and angle coordinates the angle is forced by the lift. -/
theorem coordinates_of_lift (hg : RealEllipticCohomologyStatement) (x : compatible π) :
    ∃! z : PairSigns m, classOf m x.val.1 = comparison m (z, π x.val.2) := by
  obtain ⟨⟨z, v⟩, h⟩ := (hg m).2 (classOf m x.val.1)
  change classOf m (representative m (z, pad m v)) = _ at h
  obtain ⟨a, ha⟩ := (classOf_eq _ _).mp h
  have hv : v = π x.val.2 := by
    funext i
    have ht := boundary_fixed a i
    rw [ha] at ht
    change Circle.toUnits (v i) / x.val.1.val.2 (some i) = 1 at ht
    rw [x.property i, div_eq_one] at ht
    exact Circle.ext (congrArg Units.val ht)
  subst v
  change comparison m (z, π x.val.2) = classOf m x.val.1 at h
  refine ⟨z, h.symm, fun z' hz' => ?_⟩
  exact congrArg Prod.fst ((hg m).1 (hz'.symm.trans h.symm))

/-- Common weights cancel on the fibre product before invoking character duality. -/
theorem common_trivial (hg : RealEllipticCohomologyStatement) {P : Pairing m} (hP : Normalized P)
    (n : Multiplicative (Fin m → ℤ)) : restrict π P (anti π n) = 1 := by
  ext x : 1
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨z, hz, _⟩ := coordinates_of_lift π hg p
  change P (normalClass m (1,n)) (classOf m p.val.1) * (pull π n p.val.2)⁻¹ = 1
  rw [hz, normalized_iff.mp hP]
  change signLabel m 1 z * (pull π n p.val.2) * (pull π n p.val.2)⁻¹ = 1
  rw [map_one, MonoidHom.one_apply, one_mul, mul_inv_cancel]

end EllipticCompound

open EllipticCompound

/-- Duality for the fibre product with any topological abelian group of lifts. -/
def RealEllipticCompoundStatement : Prop :=
  ∀ (m : ℕ) (Y : Type u) [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    (π : Y →ₜ* (Fin m → Circle)) (P : Pairing m), Normalized P →
    ∃ e : Dual π ≃* (Lifted π →ₜ* ℂˣ), ∀ d, e (project π d) = EllipticCompound.restrict π P d

namespace EllipticCompound

open EllipticPlanes

variable {m : ℕ} {Y : Type u} [CommGroup Y] [TopologicalSpace Y]
  {π : Y →ₜ* (Fin m → Circle)}

/-- Project the inverse parameter cocycle and the connected torus character together. -/
def parameter (π : Y →ₜ* (Fin m → Circle)) (r : PairSigns m) (b : Half m → ℕ)
    (τ : Y →ₜ* ℂˣ) : Dual π :=
  project π (normalClass m (frequency r b)⁻¹, τ)

/-- Evaluate the class against a lifted invariant. -/
def deltaIII (e : Dual π ≃* (Lifted π →ₜ* ℂˣ)) (r : PairSigns m) (b : Half m → ℕ)
    (τ : Y →ₜ* ℂˣ) (x : compatible π) : ℂˣ :=
  e (parameter π r b τ) (invariant π x)

variable {P : Pairing m} {e : Dual π ≃* (Lifted π →ₜ* ℂˣ)}
  (he : ∀ d, e (project π d) = restrict π P d)

include he in
theorem split (r : PairSigns m) (b : Half m → ℕ) (τ : Y →ₜ* ℂˣ) (x : compatible π) :
    deltaIII e r b τ x =
      τ x.val.2 * P (normalClass m (frequency r b)⁻¹) (classOf m x.val.1) := by
  rw [deltaIII, parameter, he, restrict_invariant, mul_comm]

include he in
theorem cancel (r : PairSigns m) (b : Half m → ℕ) (τ : Y →ₜ* ℂˣ) (x : compatible π) :
    (deltaIII e r b τ x)⁻¹ * τ x.val.2 =
      (P (normalClass m (frequency r b)⁻¹) (classOf m x.val.1))⁻¹ := by
  rw [split he, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

include he in
theorem cancel_lift (hP : Normalized P) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0)
    (τ : Y →ₜ* ℂˣ) (x : compatible π)
    {d : ℝˣ} {s t : PairSigns m} {a : Chart d s} {f : Chart d t}
    (E : ComplexChart a) (F : ComplexChart f) (w : SignedOrder m)
    {n : full m (complexUnit d)} (hn : ∃ c, n = E.lift w * E.rotate c)
    {u : CompactElliptic m} (hp : E.Represents F (E.transition F * n) u x.val.1) :
    (deltaIII e r b τ x)⁻¹ * τ x.val.2 =
      signLabel m (w.pullSigns t / s) r * ellipticCharacter b (w.pullCircle u) := by
  rw [cancel he, E.pairing_lift F w hn hp hP r b hb, inv_inv]

end EllipticCompound

end Langlands.Endoscopy.Real
