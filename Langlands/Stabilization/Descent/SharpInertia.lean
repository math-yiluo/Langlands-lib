import Langlands.Stabilization.Descent.DescentCharacterFibre

/-! # The auxiliary quotient torus at inertia, MW VII.6.5 -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Descent.InertiaDiagram

open Endoscopy.Data Endoscopy.Parameter

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {R : DescentChart L} {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
    {P : InertiaCover L A C} {I : Type} [Group I] {f : I →* W}

/-- The dual auxiliary torus `Z` as a quotient of `R.A × A`.
The convention is that `(x,y)` maps to `h x / j y`. -/
structure Sharp (D : InertiaDiagram R P f) where
  Z : Type
  [group : CommGroup Z]
  action : I →* MulAut Z
  h : R.A →* Z
  j : A →* Z
  d : Z →* R.B
  dh : ∀ x, d (h x) = R.C.d x
  dj : ∀ y, d (j y) = R.p (D.k y)
  actH : ∀ w x, action w (h x) = h (R.C.act₀ (f w) x)
  actJ : ∀ w y, action w (j y) = j (D.ρ w y)
  generates : ∀ z, ∃ x y, z = h x * j y
  relation : ∀ x y, h x = j y ↔
    ∃ a, R.q (D.k a) = x ∧ a * (P.τ a)⁻¹ = y

attribute [instance] Sharp.group

namespace Sharp

variable {D : InertiaDiagram R P f} (S : D.Sharp)

/-- Total boundaries in the auxiliary complex. -/
def boundary : S.Z →* ((I → S.Z) × R.B) where
  toFun z := (fun w => z⁻¹ * S.action w z, S.d z)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_assoc, mul_comm, mul_left_comm]

/-- The ambient quotient of pairs. Only classes of cycles are used for
the parameter comparison. -/
abbrev Classes := ((I → S.Z) × R.B) ⧸ S.boundary.range

/-- Projection of the two entries, before taking classes. -/
def push : ((I → R.A) × R.B) →* ((I → S.Z) × R.B) where
  toFun x := (S.h ∘ x.1, x.2)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private theorem push_change (x : R.A) :
    S.push (restrictPair R f (R.change x)) = S.boundary (S.h x) := by
  apply Prod.ext
  · funext w
    change S.h (x⁻¹ * R.C.act₀ (f w) x) = (S.h x)⁻¹ * S.action w (S.h x)
    rw [map_mul, map_inv, S.actH]
  exact (S.dh x).symm

/-- The map in the right column of the diagram of VII.6.5. -/
def toSharp : LocalClasses R f →* S.Classes :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp S.push) (by
    rintro _ ⟨x, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨S.h x, (S.push_change x).symm⟩)

theorem toSharp_mk (x : (I → R.A) × R.B) :
    S.toSharp (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (S.push x) := rfl

private theorem toSharp_localPair {a : A} {v : I → A}
    (hv : ∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a * a⁻¹) :
    S.toSharp (D.localPair v a) = 1 := by
  rw [localPair, S.toSharp_mk]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨S.j a, Prod.ext ?_ (S.dj a)⟩
  funext w
  change (S.j a)⁻¹ * S.action w (S.j a) = S.h (R.q (D.k (v w)))
  rw [S.actJ, mul_comm, ← map_inv, ← map_mul]
  exact ((S.relation _ _).mpr ⟨v w, rfl, hv w⟩).symm

variable (φ : D.FixedClasses →* LocalClasses R f)
    (hφ : ∀ (a : D.eligible) (v : I → A),
      (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a.val * a.val⁻¹) →
      φ a = D.localPair v a.val)

include hφ in
/-- Exactness at the middle term. The projection to the auxiliary torus
kills exactly the classes coming from the fixed cosets. -/
theorem mem_range_iff (x : LocalClasses R f) : x ∈ φ.range ↔ S.toSharp x = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    have h (w) : ∃ t, t * (P.τ t)⁻¹ = D.ρ w a.val * a.val⁻¹ := a.property w
    choose v hv using h
    rw [hφ a v hv]
    exact S.toSharp_localPair hv
  · obtain ⟨x, rfl⟩ := (QuotientGroup.mk'_surjective _ x)
    rw [S.toSharp_mk]
    intro hx
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨u, a, rfl⟩ := S.generates z
    let y := x / restrictPair R f (R.change u)
    have hy : S.push y = S.boundary (S.j a) := by
      unfold y
      rw [map_div, S.push_change, ← hz, map_mul, mul_div_cancel_left]
    have he (w : I) : S.h (y.1 w) = S.j (D.ρ w a * a⁻¹) := by
      have e := congrFun (congrArg Prod.fst hy) w
      change S.h (y.1 w) = (S.j a)⁻¹ * S.action w (S.j a) at e
      rw [e, S.actJ, map_mul, map_inv, mul_comm]
    choose v hv using fun w => (S.relation _ _).mp (he w)
    let a' : D.eligible := ⟨a, fun w => ⟨v w, (hv w).2⟩⟩
    refine ⟨QuotientGroup.mk' _ a', ?_⟩
    change φ ↑a' = _
    rw [hφ a' v (fun w => (hv w).2)]
    have hpair : (R.q ∘ D.k ∘ v, R.p (D.k a'.val)) = y :=
      Prod.ext (funext fun w => (hv w).1) ((S.dj a).symm.trans (congrArg Prod.snd hy).symm)
    rw [localPair, hpair]
    unfold y
    rw [map_div, show QuotientGroup.mk' ((restrictPair R f).comp R.change).range
      (restrictPair R f (R.change u)) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩, div_one]

/-- Once inertia fixes the kernel of `d`, any chosen preimage of the
second entry tests triviality of the projected class. -/
theorem test_lift (hun : ∀ w z, S.d z = 1 → S.action w z = z)
    (x : (I → R.A) × R.B) (z : S.Z) (hz : S.d z = x.2) :
    S.toSharp (QuotientGroup.mk' _ x) = 1 ↔ ∀ w, S.h (x.1 w) = z⁻¹ * S.action w z := by
  rw [S.toSharp_mk]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).mp h
    have hyd : S.d y = x.2 := congrArg Prod.snd hy
    intro w
    have he : y⁻¹ * S.action w y = S.h (x.1 w) := congrFun (congrArg Prod.fst hy) w
    have hw := hun w (y / z) (by rw [map_div, hyd, hz, div_self'])
    rw [map_div, div_eq_div_iff_mul_eq_mul] at hw
    rw [← he, mul_comm, mul_comm (z⁻¹), ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff_mul_eq_mul, mul_comm (S.action w z)]
    exact hw
  · intro h
    exact (QuotientGroup.eq_one_iff _).mpr ⟨z, Prod.ext (funext fun w => (h w).symm) hz⟩

end Sharp

end Langlands.Stabilization.Descent.InertiaDiagram

namespace Langlands.Stabilization.Descent.DescentCharacterFibre.Edges

open Global GeometricCoefficients DescentFibre InertiaDiagram

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {V : Finset (Place F)}
    {R : DescentChart X.L} [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] {P : InertiaCover X.L A C}
    {S : Type} [CommGroup S] {π : R.B →* S} {s₀ : S}
    {M : Model X V R P π s₀} {σ : X.base.W →* MulAut S}
    (E : Edges M σ) (v : Outside V) (Z : (M.localDiagram v).Sharp)

/-- Exactness applied to the inertia condition on descent parameters. -/
theorem inertia_iff (p : R.Parameters) :
    E.r v p ∈ (E.φ v).range ↔ Z.toSharp (E.r v p) = 1 :=
  Z.mem_range_iff (E.φ v) (E.covering v) _

/-- The test on one chosen preimage of the second entry. The inertia
action on the auxiliary centre is required to be trivial. -/
theorem inertia_iff_lift (hun : ∀ w z, Z.d z = 1 → Z.action w z = z)
    (x : R.liftedCycles) (z : Z.Z) (hz : Z.d z = R.p x.val.2) :
    E.r v (R.parameter x) ∈ (E.φ v).range ↔
      ∀ w, Z.h (R.q (x.val.1 (inertia X v w))) = z⁻¹ * Z.action w z := by
  rw [E.inertia_iff v Z, (E.formulas x).2.2 v]
  exact Z.test_lift hun _ z hz

end Langlands.Stabilization.Descent.DescentCharacterFibre.Edges
