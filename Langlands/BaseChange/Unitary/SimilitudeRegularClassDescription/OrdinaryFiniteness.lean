import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.OrdinaryClasses
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.PowerClasses
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Mathlib.RingTheory.Etale.Field

/-! # Finitely many conjugacy classes in a regular stable class

The centralizer of a regular semisimple element of the ambient unit group is the unit group
of a finite reduced algebra over the component fields, so it has finitely many power classes.
Gram parameters of the conjugacy classes inside the stable class of a regular similitude
differ by self-adjoint centralizer units, and parameters differing by a square of such a unit
are equivalent. -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Shimura.KottwitzLocal Langlands.TraceFormula Polynomial
open scoped BigOperators Matrix

namespace Langlands.BaseChange.Unitary

universe u v r

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (U : UnramifiedUnitaryDatum.{u, v} n)

/-- The centralizer of an element of the ambient unit group. -/
abbrev unitCentralizer (g : U.H) : Subgroup U.H := Subgroup.centralizer {g}

theorem mem_unitCentralizer_iff {g s : U.H} : s ∈ U.unitCentralizer g ↔ Commute s g :=
  Subgroup.mem_centralizer_singleton_iff

/-- The centralizer of a regular semisimple element is commutative. -/
abbrev unitCentralizerCommGroup {g : U.H} (hg : U.IsRegularSemisimple g) :
    CommGroup (U.unitCentralizer g) where
  __ := (inferInstance : Group (U.unitCentralizer g))
  mul_comm a b := Subtype.ext (Commute.units_of_val
    (U.commute_of_commute_regular hg
      ((U.mem_unitCentralizer_iff).mp a.property).units_val
      ((U.mem_unitCentralizer_iff).mp b.property).units_val)).eq

/-- The centralizer of a regular semisimple element is the unit group of the product of the
algebras `B_w[X]/(P_w)`, where `P_w` is the characteristic polynomial of the component at
`w`. -/
theorem nonempty_unitCentralizer_mulEquiv {g : U.H} (hg : U.IsRegularSemisimple g) :
    Nonempty ((∀ w, (AdjoinRoot (g.val w).charpoly)ˣ) ≃* U.unitCentralizer g) := by
  classical
  let A (w : U.W) := AdjoinRoot (g.val w).charpoly
  let M (w : U.W) := Matrix (Fin n) (Fin n) (U.B w)
  let eval (w : U.W) : A w →ₐ[U.B w] M w := charpolyRootEvaluation (g.val w)
  have eval_inj (w : U.W) : Function.Injective (eval w) :=
    (regularMatrixCentralizerAlgebra (U.B w) n (g.val w) (hg w)).2.2.1
  have eval_range (w : U.W) (a : M w) : a ∈ Set.range (eval w) ↔ Commute a (g.val w) :=
    (regularMatrixCentralizerAlgebra (U.B w) n (g.val w) (hg w)).2.2.2 a
  let f (w : U.W) : (A w)ˣ →* (M w)ˣ := Units.map (eval w).toMonoidHom
  let φ : (∀ w, (A w)ˣ) →* U.H := MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (f w).comp (Pi.evalMonoidHom (fun w => (A w)ˣ) w))
  have hφ (x : ∀ w, (A w)ˣ) : φ x ∈ U.unitCentralizer g := by
    apply (U.mem_unitCentralizer_iff).mpr
    apply Commute.units_of_val
    funext w
    exact ((eval_range w _).mp ⟨(x w).val, rfl⟩).eq
  let φC := φ.codRestrict (U.unitCentralizer g) hφ
  have hinj : Function.Injective φC := by
    intro x y hxy
    funext w
    apply Units.ext
    apply eval_inj w
    exact congrFun (congrArg (fun t : U.unitCentralizer g => t.val.val) hxy) w
  have hsurj : Function.Surjective φC := by
    intro c
    have preimage (t : U.unitCentralizer g) (w : U.W) :
        ∃ a : A w, eval w a = t.val.val w :=
      (eval_range w _).mpr
        (congrFun ((U.mem_unitCentralizer_iff).mp t.property).units_val.eq w)
    choose a ha using preimage c
    choose b hb using preimage c⁻¹
    have hab (w : U.W) : a w * b w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.val_inv w)
    have hba (w : U.W) : b w * a w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.inv_val w)
    exact ⟨fun w => ⟨a w, b w, hab w, hba w⟩, Subtype.ext (Units.ext (funext ha))⟩
  exact ⟨MulEquiv.ofBijective φC ⟨hinj, hsurj⟩⟩

/-- The centralizer of a regular semisimple element has finitely many `m`-th power classes and
finitely many elements of order dividing `m`, for `m ≠ 0`. -/
theorem powerClassFinite_unitCentralizer {g : U.H} (hg : U.IsRegularSemisimple g) {m : ℕ}
    (hm : m ≠ 0) :
    letI := U.unitCentralizerCommGroup hg
    PowerClassFinite m (U.unitCentralizer g) := by
  let := U.unitCentralizerCommGroup hg
  obtain ⟨e⟩ := U.nonempty_unitCentralizer_mulEquiv hg
  refine PowerClassFinite.of_mulEquiv e.symm (PowerClassFinite.pi fun w => ?_)
  let : Module.Finite (U.B w) (AdjoinRoot (g.val w).charpoly) :=
    (g.val w).charpoly_monic.finite_adjoinRoot
  let := (regularMatrixCentralizerAlgebra (U.B w) n (g.val w) (hg w)).1
  let : IsReduced (AdjoinRoot (g.val w).charpoly) :=
    Algebra.FormallyUnramified.isReduced_of_field (U.B w) _
  exact PowerClassFinite.finiteAlgebra hm (U.B w) _

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The adjoint of a unit commuting with the matrix of a similitude commutes with it. -/
theorem adjoint_commute (γ : C.G) {x : C.H} (hx : Commute x (C.matrixUnit γ)) :
    Commute (C.adjoint.units x) (C.matrixUnit γ) := by
  have h1 : Commute (C.adjoint.units (C.matrixUnit γ)) (C.adjoint.units x) := by
    have := congrArg C.adjoint.units hx.eq
    rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_mul] at this
    exact this
  have hιg : C.adjoint.units (C.matrixUnit γ) =
      (C.matrixUnit γ)⁻¹ * AlgebraInvolution.scalarUnits (C.multiplier γ) := by
    rw [eq_inv_mul_iff_mul_eq]
    exact C.matrixUnit_similitude γ
  rw [hιg] at h1
  have h2 : Commute (C.adjoint.units x) (AlgebraInvolution.scalarUnits (C.multiplier γ)) :=
    (AlgebraInvolution.scalarUnits_commute _ _).symm
  have h3 := h1.symm.mul_right h2.inv_right
  rw [mul_inv_cancel_right] at h3
  exact Commute.inv_right_iff.mp h3

/-- The adjoint as an automorphism of the commutative centralizer of a regular similitude. -/
def centralizerAdjoint {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    MulAut (C.unitary.unitCentralizer (C.matrixUnit γ)) where
  toFun x := ⟨C.adjoint.units x.val, (C.unitary.mem_unitCentralizer_iff).mpr
    (C.adjoint_commute γ ((C.unitary.mem_unitCentralizer_iff).mp x.property))⟩
  invFun x := ⟨C.adjoint.units x.val, (C.unitary.mem_unitCentralizer_iff).mpr
    (C.adjoint_commute γ ((C.unitary.mem_unitCentralizer_iff).mp x.property))⟩
  left_inv x := Subtype.ext (AlgebraInvolution.units_units _ _)
  right_inv x := Subtype.ext (AlgebraInvolution.units_units _ _)
  map_mul' x y := Subtype.ext (by
    change C.adjoint.units (x.val * y.val) = C.adjoint.units x.val * C.adjoint.units y.val
    rw [AlgebraInvolution.units_mul]
    exact Units.ext (C.unitary.commute_of_commute_regular hγ
      (C.adjoint_commute γ ((C.unitary.mem_unitCentralizer_iff).mp y.property)).units_val
      (C.adjoint_commute γ ((C.unitary.mem_unitCentralizer_iff).mp x.property)).units_val).eq)

@[simp] theorem centralizerAdjoint_val {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (x : C.unitary.unitCentralizer (C.matrixUnit γ)) :
    (C.centralizerAdjoint hγ x).val = C.adjoint.units x.val := rfl

/-- The elements stably conjugate to a regular semisimple similitude fall into finitely many
conjugacy classes. -/
theorem nonempty_ordinaryRepresentatives {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id C.G)
      {x : C.G | C.IsStablyConjugate γ x}) := by
  classical
  let := C.unitary.unitCentralizerCommGroup hγ
  let T := C.unitary.unitCentralizer (C.matrixUnit γ)
  let ι := C.centralizerAdjoint hγ
  let Z := fixedFamily (fun _ : Unit => ι)
  have := finite_fixedFamily_sqClasses
    (C.unitary.powerClassFinite_unitCentralizer hγ two_ne_zero) (fun _ : Unit => ι)
  let X : Set C.G := {x : C.G | C.IsStablyConjugate γ x}
  have gram : ∀ x : X, ∃ a : C.H,
      C.IsRegularGram γ a ∧ C.PresentsOrdinaryClass γ x.val a :=
    fun x => C.exists_regularGram hγ x.property
  choose a ha hpres using gram
  have amem (x : X) : a x ∈ T :=
    (C.unitary.mem_unitCentralizer_iff).mpr (C.commute_of_inRegularAlgebra hγ (ha x).1)
  let aT (x : X) : T := ⟨a x, amem x⟩
  have afix (x : X) : ι (aT x) = aT x := Subtype.ext (ha x).2.1
  by_cases hX : Nonempty X
  swap
  · exact nonempty_representatives_of_codes (I := Unit) (fun _ => ())
      fun x _ _ => (hX ⟨x⟩).elim
  obtain ⟨x₀⟩ := hX
  have zmem (x : X) : aT x * (aT x₀)⁻¹ ∈ Z := (mem_fixedFamily _ _).mpr fun _ => by
    change ι (aT x * (aT x₀)⁻¹) = _
    rw [map_mul, map_inv, afix, afix]
  let code (x : X) : Z ⧸ (powMonoidHom 2 : Z →* Z).range :=
    ((⟨aT x * (aT x₀)⁻¹, zmem x⟩ : Z) : Z ⧸ (powMonoidHom 2 : Z →* Z).range)
  refine nonempty_representatives_of_codes code fun x x' hxx' => ?_
  obtain ⟨v, hv⟩ := QuotientGroup.eq.mp hxx'
  have hvT : v.val ^ 2 = (aT x * (aT x₀)⁻¹)⁻¹ * (aT x' * (aT x₀)⁻¹) :=
    congrArg Subtype.val hv
  have hvfix : ι v.val = v.val := (mem_fixedFamily _ _).mp v.property ()
  rw [eq_inv_mul_iff_mul_eq, mul_right_comm, mul_left_inj] at hvT
  have hT : aT x' = v.val * aT x * v.val := by
    rw [← hvT, mul_comm v.val (aT x), mul_assoc, ← pow_two]
  rw [C.isConjugate_iff_isEquivalentRegularGram hγ (x.property.1.symm.trans x'.property.1)
    (hpres x) (hpres x')]
  refine ⟨1, v.val.val, (C.inRegularAlgebra_iff hγ _).mpr
    ((C.unitary.mem_unitCentralizer_iff).mp v.val.property).units_val, ?_⟩
  have hval : a x' = v.val.val * a x * v.val.val := congrArg Subtype.val hT
  have hιv : C.adjoint.units v.val.val = v.val.val := congrArg Subtype.val hvfix
  rw [map_one, one_mul, hιv]
  exact hval

end SimilitudeModel

end Langlands.BaseChange.Unitary
