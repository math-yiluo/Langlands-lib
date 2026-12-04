import Langlands.Covering.KazhdanPatterson.SplitCorootLifts

/-! # Lifting a diagonal subgroup on which the coroot defects vanish -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The canonical coroot words have trivial defects on pairs of parameters from `V`. -/
abbrev HasTrivialCorootDefectsOn (V : Subgroup Fˣ) : Prop :=
  ∀ (i j : Fin (r + 1)) (hij : i ≠ j), ∀ a ∈ V, ∀ b ∈ V,
    rootCorootPowerDefect e hq he hc hk hij a b = 1

variable {V : Subgroup Fˣ} (h : HasTrivialCorootDefectsOn e hq he hc hk V)

/-- On `V` the coroot word of a fixed root is a group homomorphism in its parameter. -/
def integralCorootHom {i j : Fin (r + 1)} (hij : i ≠ j) : V →* W where
  toFun a := rootCorootPowerLift e hq hij a
  map_one' := mul_inv_cancel _
  map_mul' a b := by
    have hh := congrArg Subtype.val (h i j hij a a.property b b.property)
    change rootCorootPowerLift e hq hij a * rootCorootPowerLift e hq hij b *
      (rootCorootPowerLift e hq hij (a * b))⁻¹ = 1 at hh
    exact (mul_inv_eq_one.mp hh).symm

theorem integralCorootHom_apply {i j : Fin (r + 1)} (hij : i ≠ j) (a : V) :
    integralCorootHom e hq he hc hk h hij a = rootCorootPowerLift e hq hij a := rfl

/-- The coroot homomorphisms on `V` commute: monomial conjugation by one of them rescales
the parameter of the other by an element of `V`, and the defects on `V` vanish. -/
theorem commute_integralCorootHom {i j a b : Fin (r + 1)} (hij : i ≠ j) (hab : a ≠ b) (x y : V) :
    Commute (integralCorootHom e hq he hc hk h hij x) (integralCorootHom e hq he hc hk h hab y) := by
  let g := integralCorootHom e hq he hc hk h hij x
  let t (j' : Fin (r + 1)) : Fˣ := if j' = i then x else if j' = j then (x : Fˣ)⁻¹ else 1
  have ht (k : Fin (r + 1)) : t k ∈ V := by
    simp only [t]
    split_ifs
    · exact x.property
    · exact V.inv_mem x.property
    · exact V.one_mem
  have hg : toGL (q g) = monomialRepresentative 1 t := by
    change toGL (q (rootCorootPowerLift e hq hij x)) = _
    rw [toGL_rootCorootPowerLift e hq he hc hk, monomialRepresentative, map_one, one_mul]
  have hw := monomial_conj_rootCorootPowerLift e hq hc hk g 1 t hg hab y
  let d : Fˣ := t a / t b
  have hd : d ∈ V := V.div_mem (ht a) (ht b)
  have hh := congrArg Subtype.val (h a b hab y y.property d hd)
  change rootCorootPowerLift e hq hab y * rootCorootPowerLift e hq hab d *
    (rootCorootPowerLift e hq hab (y * d))⁻¹ = 1 at hh
  have hmul : rootCorootPowerLift e hq hab (d * y) =
      rootCorootPowerLift e hq hab y * rootCorootPowerLift e hq hab d := by
    rw [mul_comm d]
    exact (mul_inv_eq_one.mp hh).symm
  change g * rootCorootPowerLift e hq hab y * g⁻¹ =
    rootCorootPowerLift e hq hab (d * y) * (rootCorootPowerLift e hq hab d)⁻¹ at hw
  rw [hmul, mul_inv_cancel_right] at hw
  apply mul_right_cancel (b := g⁻¹)
  change g * rootCorootPowerLift e hq hab y * g⁻¹ =
    rootCorootPowerLift e hq hab y * g * g⁻¹
  rw [mul_inv_cancel_right]
  exact hw

/-- The lift of the diagonal subgroup with simple coroot parameters in `V`: the product of
the commuting simple coroot homomorphisms. -/
def integralTorusLift : (Fin r → V) →* W :=
  MonoidHom.noncommPiCoprod (fun i => integralCorootHom e hq he hc hk h
    (Fin.castSucc_lt_succ (i := i)).ne)
    (fun _ _ _ a b => commute_integralCorootHom e hq he hc hk h _ _ a b)

theorem integralTorusLift_mulSingle (i : Fin r) (a : V) :
    integralTorusLift e hq he hc hk h (Pi.mulSingle i a) =
      rootCorootPowerLift e hq (Fin.castSucc_lt_succ (i := i)).ne a :=
  MonoidHom.noncommPiCoprod_mulSingle
    (fun j : Fin r => integralCorootHom e hq he hc hk h (Fin.castSucc_lt_succ (i := j)).ne) i a

/-- The coordinatewise inclusion of `V`-valued parameters into unit-valued ones. -/
abbrev unitParameters (V : Subgroup Fˣ) (r : ℕ) : (Fin r → V) →* (Fin r → Fˣ) :=
  V.subtype.compLeft (Fin r)

theorem unitParameters_mulSingle (i : Fin r) (a : V) :
    unitParameters V r (Pi.mulSingle i a) = Pi.mulSingle i (a : Fˣ) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [Pi.mulSingle_eq_of_ne hk]

theorem integralTorusLift_projects (x : Fin r → V) :
    q (integralTorusLift e hq he hc hk h x) =
      (slDiagonalCorootEquiv r F (unitParameters V r x)).val := by
  have hcomp : q.comp (integralTorusLift e hq he hc hk h) =
      ((slDiagonalTorus r F).subtype.comp (slDiagonalCorootEquiv r F).toMonoidHom).comp
        (unitParameters V r) := by
    apply MonoidHom.pi_ext
    intro i a
    change q (integralTorusLift e hq he hc hk h (Pi.mulSingle i a)) =
      (slDiagonalCorootEquiv r F (unitParameters V r (Pi.mulSingle i a))).val
    rw [integralTorusLift_mulSingle, unitParameters_mulSingle]
    exact (powerMonomialLiftData e hq he).simpleCoroot_projects i (a : Fˣ)
  exact DFunLike.congr_fun hcomp x

/-- The diagonal entries of a determinant-one diagonal with simple coroot parameters in `V`
lie in `V`. -/
theorem simpleCorootCoordinates_symm_apply_mem (x : Fin r → V) (k : Fin (r + 1)) :
    ((simpleCorootCoordinates r Fˣ).symm (unitParameters V r x)).val k ∈ V := by
  rw [simpleCorootCoordinates_symm_eq_prod, Subgroup.val_finsetProd, Finset.prod_apply]
  apply Subgroup.prod_mem
  intro i _
  rw [simpleCorootCoordinates_symm_mulSingle, Pi.mul_apply]
  refine V.mul_mem ?_ ?_
  · rw [Pi.mulSingle_apply]
    split_ifs
    · exact (x i).property
    · exact V.one_mem
  · rw [Pi.mulSingle_apply]
    split_ifs
    · exact V.inv_mem (x i).property
    · exact V.one_mem

theorem toGL_slDiagonalCorootEquiv (x : Fin r → Fˣ) :
    toGL (slDiagonalCorootEquiv r F x).val =
      diagonalUnits ((simpleCorootCoordinates r Fˣ).symm x).val :=
  Units.ext rfl

/-- The lifted torus element projects to a diagonal matrix whose entries lie in `V`. -/
theorem toGL_integralTorusLift (x : Fin r → V) :
    toGL (q (integralTorusLift e hq he hc hk h x)) =
      monomialRepresentative 1 ((simpleCorootCoordinates r Fˣ).symm (unitParameters V r x)).val := by
  rw [integralTorusLift_projects, toGL_slDiagonalCorootEquiv, monomialRepresentative, map_one,
    one_mul]

/-- Conjugation by a lifted torus element rescales the canonical root lifts. -/
theorem integralTorusLift_conj_transvectionPowerLift (x : Fin r → V) {i j : Fin (r + 1)}
    (hij : i ≠ j) (a : F) :
    let d := ((simpleCorootCoordinates r Fˣ).symm (unitParameters V r x)).val
    integralTorusLift e hq he hc hk h x * transvectionPowerLift e hq hij a *
        (integralTorusLift e hq he hc hk h x)⁻¹ =
      transvectionPowerLift e hq hij ((↑(d i / d j) : F) * a) :=
  conj_transvectionPowerLift e hq hc hk _ hij hij _
    (monomial_conj_transvection _ 1 _ (toGL_integralTorusLift e hq he hc hk h x) hij) a

end Langlands.KazhdanPatterson
