import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent
import Langlands.Shimura.Unitary.UnitaryTwistedNorm
import Langlands.Algebra.BaseChangeElementCentralizer
import Langlands.TraceFormula.UnitDiscriminantCosetProof

/-! # Regular conjugacy and commutants in the unitary charts -/

noncomputable section

open NumberField
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open KottwitzLocal KottwitzUnramified Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "F" => BaseField p
local notation "L" => PadicAlgCl p
local notation "B" => (F ⊗[ℚ] A)
local notation "Bbar" => (L ⊗[ℚ] A)
local notation "s" => D.rationalInvolution.baseChange F
local notation "bc" => AlgebraInvolution.changeCoefficients (A := A) (baseEmbedding p)

/-- The inverse of the coordinate isomorphism on the full groups of units. -/
def chartLinearEquiv (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n) :
    LinearPoints K n p ≃* Bˣ :=
  Units.mapEquiv (chartEquiv c.charts).symm.toMulEquiv

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

@[simp] theorem chartLinearEquiv_apply (x : LinearPoints K n p) :
    chartLinearEquiv c x = linearUnit c x := rfl

@[simp] theorem linearUnit_chartUnit (x : UnitaryPoints p D) :
    linearUnit c (chartUnit c x) = unitaryUnit p D x := by
  apply Units.ext
  exact (chartEquiv c.charts).symm_apply_apply _

@[simp] theorem linearUnit_chartTwist (x : LinearPoints K n p) :
    linearUnit c (chartTwist c x) = (s).inverseUnits (linearUnit c x) := by
  apply Units.ext
  exact (chartEquiv c.charts).symm_apply_apply _

@[simp] theorem linearUnit_twistedNorm (x : LinearPoints K n p) :
    linearUnit c (twistedNorm c x) = (s).twistedNorm (linearUnit c x) := by
  rw [twistedNorm, map_mul, linearUnit_chartTwist, AlgebraInvolution.twistedNorm]

@[simp] theorem unitaryUnit_units (x : UnitaryPoints p D) :
    (s).units (unitaryUnit p D x) = (unitaryUnit p D x)⁻¹ := by
  have h := ((s).mem_unitary_iff (unitaryUnit p D x)).mp
    (D.unitaryLocalPointsEquiv (rationalPrimePlace p) x).property
  exact mul_eq_one_iff_eq_inv'.mp (Units.ext h)

private local instance : Algebra F L := (baseEmbedding p).toRingHom.toAlgebra

private local instance : IsScalarTower ℚ F L :=
  IsScalarTower.of_algebraMap_eq' (baseEmbedding p).comp_algebraMap.symm

/-- Geometrically conjugate units in the chart algebra have conjugate matrix coordinates
when the reference characteristic polynomials are separable. -/
theorem exists_chart_conjugator {u : UnitaryPoints p D} {v : LinearPoints K n p}
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable)
    (hgeo : ∃ g : Bbarˣ, g⁻¹ * geometricUnit A p (linearUnit c v) * g =
      geometricUnit A p (unitaryUnit p D u)) :
    ∃ h : LinearPoints K n p, h * chartUnit c u * h⁻¹ = v := by
  classical
  obtain ⟨g, hg⟩ := hgeo
  have hconj (w : FinitePlacesAbove K (rationalPrimePlace p)) :
      ∃ z : (Matrix (Fin n) (Fin n) (w.1.adicCompletion K))ˣ,
        (v.val w) * z.val = z.val * (chartUnit c u).val w := by
    let J := w.1.adicCompletion K
    let f : J →ₐ[F] L := IsAlgClosed.lift
    let ev : J ⊗[F] L →ₐ[F] L :=
      Algebra.TensorProduct.lift f (AlgHom.id F L) (fun _ _ => Commute.all _ _)
    let proj : Bbar →+* Matrix (Fin n) (Fin n) L :=
      ev.toRingHom.mapMatrix.comp ((Pi.evalRingHom _ w).comp (extensionChart c L).toRingHom)
    have heval (a : Bˣ) : proj (geometricUnit A p a).val = (chartEquiv c.charts a.val w).map f := by
      ext i j
      change ev (extensionChart c L (bc a.val) w i j) = f (chartEquiv c.charts a.val w i j)
      rw [show baseEmbedding p = IsScalarTower.toAlgHom ℚ F L from rfl, extensionChart_baseChange]
      simp [ev]
    let z := Units.map proj.toMonoidHom g
    have hz := congrArg (Units.map proj.toMonoidHom) hg
    simp only [map_mul, map_inv] at hz
    have hc : ((v.val w).map f).charpoly = (((chartUnit c u).val w).map f).charpoly := by
      have hm := congrArg Units.val hz
      change z.inv * proj (geometricUnit A p (linearUnit c v)).val * z.val =
        proj (geometricUnit A p (unitaryUnit p D u)).val at hm
      rw [heval, heval] at hm
      have huv : chartEquiv c.charts (linearUnit c v).val = v.val :=
        (chartEquiv c.charts).apply_symm_apply _
      rw [huv] at hm
      change z.inv * (v.val w).map f * z.val = ((chartUnit c u).val w).map f at hm
      rw [← hm, Matrix.charpoly_mul_comm, ← mul_assoc, z.val_inv, one_mul]
    change ((v.val w).map f.toRingHom).charpoly =
      (((chartUnit c u).val w).map f.toRingHom).charpoly at hc
    rw [Matrix.charpoly_map, Matrix.charpoly_map] at hc
    have hp := Polynomial.map_injective f.toRingHom f.injective hc
    exact Langlands.TraceFormula.exists_units_conj_of_charpoly_separable hp (by rw [hp]; exact hreg w)
  choose z hz using hconj
  let h : LinearPoints K n p :=
    { val := fun w => (z w).val
      inv := fun w => (z w).inv
      val_inv := funext fun w => (z w).val_inv
      inv_val := funext fun w => (z w).inv_val }
  refine ⟨h, Units.ext (funext fun w => ?_)⟩
  change (z w).val * (chartUnit c u).val w * (z w).inv = v.val w
  rw [← hz, mul_assoc, (z w).val_inv, mul_one]

/-- The ordinary commutant of a placewise regular matrix is commutative. -/
theorem commute_of_chart_regular {u : UnitaryPoints p D}
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable) {a b : B}
    (ha : Commute (unitaryUnit p D u).val a) (hb : Commute (unitaryUnit p D u).val b) :
    Commute a b := by
  apply (chartEquiv c.charts).injective
  simp only [map_mul]
  funext w
  let ev := (Pi.evalRingHom _ w).comp (chartEquiv c.charts).toRingHom
  exact (commute_of_separable_charpoly (hreg w) (ha.map ev) (hb.map ev)).eq

/-- The geometric commutant remains commutative after scalar extension. -/
theorem commute_geometric_of_chart_regular {u : UnitaryPoints p D}
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable) {a b : Bbar}
    (ha : Commute (geometricUnit A p (unitaryUnit p D u)).val a)
    (hb : Commute (geometricUnit A p (unitaryUnit p D u)).val b) : Commute a b := by
  let t := (unitaryUnit p D u).val
  let C := Subalgebra.centralizer F {t}
  let : CommRing C := { (inferInstance : Ring C) with
    mul_comm := fun x y => Subtype.ext (commute_of_chart_regular c hreg
      (((Subalgebra.mem_centralizer_iff _).mp x.property) t rfl)
      (((Subalgebra.mem_centralizer_iff _).mp y.property) t rfl)).eq }
  let e := extensionTowerEquiv (p := p) (A := A) L
  have ht (x : B) : e (bc x) = 1 ⊗ₜ[F] x := by
    change (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ F L L A).symm (bc x) = _
    apply (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ F L L A).injective
    rw [LinearEquiv.apply_symm_apply]
    induction x using TensorProduct.inductionOn with
    | tmul f x =>
      rw [AlgebraInvolution.changeCoefficients_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy]
  have into (x : Bbar) (hx : Commute (bc t) x) :
      e x ∈ Subalgebra.centralizer L {(1 : L) ⊗ₜ[F] t} := by
    rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton, ← ht t]
    exact (hx.map e).eq
  let f := Langlands.CentralSimple.baseChangeElementCentralizer («F» := F) L t
  have h := (Commute.all (f.symm ⟨e a, into a ha⟩) (f.symm ⟨e b, into b hb⟩)).map f
  rw [f.apply_symm_apply, f.apply_symm_apply] at h
  have h' := congrArg Subtype.val h.eq
  change e a * e b = e b * e a at h'
  exact e.injective (by simpa only [map_mul] using h')

end Langlands.Shimura.UnitaryFundamentalLemma
