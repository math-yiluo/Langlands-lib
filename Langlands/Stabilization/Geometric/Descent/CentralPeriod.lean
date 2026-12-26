import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Stabilization.Geometric.CentralUnitCharacterProof
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The central quotient for elliptic projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical

universe u

namespace Langlands.Stabilization.Geometric.Descent

open AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

/-- The level and unramified conditions used to form `Z_{S,o} \ Z_S^1`. -/
structure CentralPeriod (ζ : Z.Character) (S : Finset (Place F)) where
  i : G.Index
  K : Levels (G.component i).G
  arch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S
  good : HyperspecialOutside S K
  unramified : ζ.TrivialOnBoundedOutside S

namespace CentralPeriod

/-- Kernel of the sum of local heights on the torus itself. -/
def normOne (Z : GlobalCentralTorus G) (S : Finset (Place F)) : Subgroup (Z.Points S) :=
  letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  (MonoidHom.mk' (fun z => Multiplicative.ofAdd (Z.torusHeight S z)) (by
    intro x y
    change Z.torusHeight S (x * y) = Z.torusHeight S x + Z.torusHeight S y
    simp only [GlobalCentralTorus.torusHeight,
      Pi.mul_apply, map_mul, characterLog_mul, Finset.sum_add_distrib])).ker

theorem mem_normOne (z : Z.Points S) : z ∈ normOne Z S ↔ Z.torusHeight S z = 0 :=
  Iff.rfl

variable (P : CentralPeriod ζ S)

abbrev units := centralUnits S (Z.embed P.i) P.K

theorem unit_height (z : ↥P.units) : Z.rationalAt S z.val ∈ normOne Z S := by
  let : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  rw [mem_normOne, GlobalCentralTorus.torusHeight]
  simp only [Z.toPlacePoints_rationalAt]
  let a := rational F Z.Z.toGrp (GaloisPointComparison.rationalCoeffEquiv F Z.Z.toGrp z.val)
  rw [Finset.sum_coe_sort S (fun v =>
    characterLog F Z.Z.toGrp (ofPlace F Z.Z.toGrp v (atPlace F Z.Z.toGrp v a)))]
  exact AdelicGroupPoints.sum_characterLog_ofPlace_eq_zero a (characterLog_rational F _ _) S
    (Z.atPlace_rational_mem_compact_of_centralUnits P.arch P.i P.good z.property)

def diagonal : P.units →* normOne Z S :=
  ((Z.rationalAt S).comp P.units.subtype).codRestrict _ P.unit_height

abbrev space := normOne Z S ⧸ P.diagonal.range

def point : normOne Z S → P.space := QuotientGroup.mk

theorem onto : Function.Surjective P.point := QuotientGroup.mk_surjective

def weight {ζ : Z.Character} (z : normOne Z S) : ℂ := ζ.onPlaces S z.val

theorem weight_unit (z : normOne Z S) (w : P.units) :
    weight (ζ := ζ) (z * P.diagonal w) = weight (ζ := ζ) z := by
  change (ζ.onPlaces S (z.val * Z.rationalAt S w.val) : ℂ) = _
  rw [map_mul, Z.onPlaces_rationalAt_centralUnits ζ P.unramified P.arch P.i P.good w.property,
    mul_one]
  rfl

theorem weight_eq {x y : normOne Z S} (h : P.point x = P.point y) :
    weight (ζ := ζ) x = weight (ζ := ζ) y := by
  obtain ⟨w, hw⟩ := QuotientGroup.eq.mp h
  have he : x * P.diagonal w = y := by rw [hw, mul_inv_cancel_left]
  exact (P.weight_unit x w).symm.trans (congrArg (weight (ζ := ζ)) he)

def character : P.space → ℂ :=
  Quotient.lift (weight (ζ := ζ)) (fun _ _ h => P.weight_eq (Quotient.sound h))

theorem character_point (z : normOne Z S) : P.character (P.point z) = weight (ζ := ζ) z := rfl

@[instance_reducible] def localTopology (Z : GlobalCentralTorus G) (v : Place F) :
    TopologicalSpace (Z.LocalPoints v) :=
  letI : IsAffine (Z.localTorus v).Z.X.left := (Z.localTorus v).induced.isAffine
  Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology (AtPlace F v)
    (Z.localTorus v).Z.X

attribute [local instance] localTopology

@[instance_reducible] def topology : TopologicalSpace P.space := inferInstance

attribute [local instance] topology

@[instance_reducible] def measurable : MeasurableSpace P.space := borel _

attribute [local instance] measurable

structure Volume where
  volume : Measure P.space
  haar : volume.IsHaarMeasure

namespace Volume

variable {P} (m : P.Volume)

/-- Descent of an integrand to the quotient together with integrability and
the value of its integral. The character is included in the integrand. -/
def Integrates (f : normOne Z S → ℂ) (a : ℂ) : Prop :=
  ∃ g : P.space → ℂ, (∀ z, g (P.point z) = f z) ∧ Integrable g m.volume ∧
    (∫ x, g x ∂m.volume) = a

namespace Integrates

variable {m} {f g : normOne Z S → ℂ} {a b : ℂ}

theorem periodic (h : m.Integrates f a) (z : normOne Z S) (w : P.units) :
    f (z * P.diagonal w) = f z := by
  obtain ⟨r, hr, _⟩ := h
  rw [← hr, ← hr z]
  apply congrArg r
  symm
  exact QuotientGroup.eq.mpr ⟨w, (inv_mul_cancel_left _ _).symm⟩

theorem unique (hf : m.Integrates f a) (hg : m.Integrates g b)
    (he : ∀ z, f z = g z) : a = b := by
  obtain ⟨r, hr, _, rfl⟩ := hf
  obtain ⟨s, hs, _, rfl⟩ := hg
  have : r = s := by
    funext x
    obtain ⟨z, rfl⟩ := P.onto x
    rw [hr, hs, he]
  rw [this]

theorem congr (hf : m.Integrates f a) (he : ∀ z, f z = g z) : m.Integrates g a :=
  funext he ▸ hf

theorem sub (hf : m.Integrates f a) (hg : m.Integrates g b) :
    m.Integrates (fun z => f z - g z) (a - b) := by
  obtain ⟨r, hr, ir, rfl⟩ := hf
  obtain ⟨s, hs, is, rfl⟩ := hg
  refine ⟨fun x => r x - s x, fun z => ?_, ir.sub is, integral_sub ir is⟩
  simp only [hr, hs]

theorem weighted {I : Type*} [Finite I] {u : I → normOne Z S → ℂ} {v : I → ℂ}
    (c : I → ℂ) (h : ∀ e, m.Integrates (u e) (v e)) :
    m.Integrates (fun z => ∑ᶠ e, c e * u e z) (∑ᶠ e, c e * v e) := by
  let := Fintype.ofFinite I
  unfold Integrates at h
  choose r hr ir er using h
  have hi : ∀ e ∈ (Finset.univ : Finset I), Integrable (fun x => c e * r e x) m.volume :=
    fun e _ => (ir e).const_mul _
  refine ⟨fun x => ∑ e, c e * r e x, fun z => ?_, integrable_finsetSum _ hi, ?_⟩
  · simp only [hr, finsum_eq_sum_of_fintype]
  · rw [integral_finsetSum _ hi, finsum_eq_sum_of_fintype]
    simp only [integral_const_mul, er]

end Integrates
end Volume

end CentralPeriod
end Langlands.Stabilization.Geometric.Descent
