import Langlands.BaseChange.Unitary.RegularUnitClasses
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.LocalField.SmallUnitRoots
import Mathlib.RingTheory.Etale.Field

/-! # Small roots in the centralizer of a regular semisimple matrix unit

For an unramified unitary datum, the centralizer of a regular semisimple unit `Y` of the
matrix product is a commutative group, topologically isomorphic to the product over the
components of the unit groups of the finite reduced algebras `B_w[T] / (χ_{Y_w}(T))`. Hence, for
`d ≠ 0`, its `d`-th power map has finite kernel and is open, and it has small `d`-th roots.
See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open Topology Polynomial
open Langlands.LocalField

namespace Langlands.BaseChange.Unitary

namespace UnramifiedUnitaryDatum

universe u v

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

/-- The centralizer of a regular semisimple unit of the matrix product is commutative. -/
abbrev regularCentralizerCommGroup {Y : D.H} (hY : D.IsRegularSemisimple Y) :
    CommGroup (Subgroup.centralizer ({Y} : Set D.H)) where
  __ := (inferInstance : Group (Subgroup.centralizer ({Y} : Set D.H)))
  mul_comm a b := Subtype.ext (Commute.units_of_val
    (D.commute_of_commute_regular hY
      (show Commute (a : D.H) Y from Subgroup.mem_centralizer_singleton_iff.mp a.property).units_val
      (show Commute (b : D.H) Y from
        Subgroup.mem_centralizer_singleton_iff.mp b.property).units_val)).eq

variable (Y : D.H)

private abbrev ComponentAlgebra (w : D.W) := AdjoinRoot (Y.val w).charpoly

private instance (w : D.W) : Module.Finite (D.B w) (ComponentAlgebra D Y w) :=
  (Y.val w).charpoly_monic.finite_adjoinRoot

private instance (w : D.W) : TopologicalSpace (ComponentAlgebra D Y w) :=
  moduleTopology (D.B w) (ComponentAlgebra D Y w)

private instance (w : D.W) : IsModuleTopology (D.B w) (ComponentAlgebra D Y w) :=
  ⟨rfl⟩

private instance (w : D.W) : IsTopologicalRing (ComponentAlgebra D Y w) :=
  IsModuleTopology.isTopologicalRing (D.B w) (ComponentAlgebra D Y w)

variable {Y} (hY : D.IsRegularSemisimple Y)

include hY in
private theorem componentAlgebra_isReduced (w : D.W) : IsReduced (ComponentAlgebra D Y w) := by
  let := (regularMatrixCentralizerAlgebra (D.B w) n (Y.val w) (hY w)).1
  exact Algebra.FormallyUnramified.isReduced_of_field (D.B w) _

/-- In the centralizer of a regular semisimple unit, the `d`-th power map has finite kernel and
is open, for `d ≠ 0`. -/
theorem powerMapProperties_regularCentralizer {d : ℕ} (hd : d ≠ 0) :
    letI := D.regularCentralizerCommGroup hY
    PowerMapProperties d (Subgroup.centralizer ({Y} : Set D.H)) := by
  classical
  let A := ComponentAlgebra D Y
  let M (w : D.W) := Matrix (Fin n) (Fin n) (D.B w)
  let eval (w : D.W) : A w →ₐ[D.B w] M w := charpolyRootEvaluation (Y.val w)
  have eval_inj (w : D.W) : Function.Injective (eval w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (Y.val w) (hY w)).2.2.1
  have eval_range (w : D.W) (a : M w) : a ∈ Set.range (eval w) ↔ Commute a (Y.val w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (Y.val w) (hY w)).2.2.2 a
  let _ (w : D.W) : T2Space (A w) := (finiteAlgebraTopology (D.B w) (A w)).1
  have eval_emb (w : D.W) : IsClosedEmbedding (eval w) := by
    let : NontriviallyNormedField (D.B w) := LocalGalois.localNormedField (D.B w)
    let : CompleteSpace (D.B w) := LocalGalois.localNormedField_complete (D.B w)
    exact LinearMap.isClosedEmbedding_of_injective (f := (eval w).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (eval_inj w))
  let f (w : D.W) : (A w)ˣ →* (M w)ˣ := Units.map (eval w).toMonoidHom
  let g : (∀ w, (A w)ˣ) →* D.H := ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (f w).comp (Pi.evalMonoidHom (fun w => (A w)ˣ) w))
  have hg (x : ∀ w, (A w)ˣ) : g x ∈ Subgroup.centralizer ({Y} : Set D.H) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    show Commute (g x) Y
    apply Commute.units_of_val
    funext w
    exact ((eval_range w _).mp ⟨(x w).val, rfl⟩).eq
  let fC := g.codRestrict (Subgroup.centralizer ({Y} : Set D.H)) hg
  have hfC : IsEmbedding fC := IsEmbedding.subtypeVal.of_comp_iff.mp
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.isEmbedding.comp
      (IsEmbedding.piMap fun w => (eval_emb w).units_map.isEmbedding))
  have hsurj : Function.Surjective fC := by
    intro c
    have preimage (t : Subgroup.centralizer ({Y} : Set D.H)) (w : D.W) :
        ∃ a : A w, eval w a = t.val.val w :=
      (eval_range w _).mpr (congrFun (show Commute (t : D.H) Y from
        Subgroup.mem_centralizer_singleton_iff.mp t.property).units_val.eq w)
    choose a ha using preimage c
    choose b hb using preimage c⁻¹
    have hab (w : D.W) : a w * b w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.val_inv w)
    have hba (w : D.W) : b w * a w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.inv_val w)
    exact ⟨fun w => ⟨a w, b w, hab w, hba w⟩, Subtype.ext (Units.ext (funext ha))⟩
  let e := MulEquiv.ofBijective fC ⟨hfC.injective, hsurj⟩
  let eTop : (∀ w, (A w)ˣ) ≃ₜ* Subgroup.centralizer ({Y} : Set D.H) :=
    { e with
      continuous_toFun := hfC.continuous
      continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing hfC.isInducing).continuous_invFun }
  let := D.regularCentralizerCommGroup hY
  apply PowerMapProperties.of_equiv eTop.symm
  apply PowerMapProperties.pi
  intro w
  let := componentAlgebra_isReduced D hY w
  exact powerMapProperties_units_finiteAlgebra (D.B w) (A w) hd

/-- The centralizer of a regular semisimple unit has small `d`-th roots, for `d ≠ 0`. -/
theorem hasSmallRoots_regularCentralizer {d : ℕ} (hd : d ≠ 0) :
    letI := D.regularCentralizerCommGroup hY
    HasSmallRoots d (Subgroup.centralizer ({Y} : Set D.H)) :=
  letI := D.regularCentralizerCommGroup hY
  (D.powerMapProperties_regularCentralizer hY hd).hasSmallRoots

end UnramifiedUnitaryDatum

end Langlands.BaseChange.Unitary
