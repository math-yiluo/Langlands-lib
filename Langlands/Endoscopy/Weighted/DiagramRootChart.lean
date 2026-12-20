import Langlands.Endoscopy.Weighted.DiagramRootOrbit
import Langlands.Endoscopy.Weighted.RootField
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # Restricted root orbits and their fields on a quotient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Character coordinates for the quotient torus. The Galois action on
fixed cocharacters is dual to that on characters via the projection.
`period` describes the twist orbits above a pair of proportional roots. -/
structure DiagramRootChart (C : DiagramAmbient P H G) (K : Type) [Field K] [Algebra F K]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) where
  coord : D'.X ≃+ characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)
  act : Representation ℤ (K ≃ₐ[F] K) G.Y
  dual : ∀ (σ : K ≃ₐ[F] K) χ y,
    D'.datum.toLinearMap (coord.symm (characterLattice.galoisRepresentation F K S σ (coord χ)))
      (T.π (C.g y)) = D'.datum.toLinearMap χ (T.π (C.g (act σ⁻¹ y)))
  norms : ∀ α, ∃ χ, IsDiagramNorm T α χ
  period : ∀ α, ¬DiagramHasHalfRoot C α → ∀ β,
    (∀ y, diagramRestriction C β y = 2 * diagramRestriction C α y) →
    Function.minimalPeriod T.θ.indexEquiv α = 2 * Function.minimalPeriod T.θ.indexEquiv β

namespace DiagramRootChart
variable (R : DiagramRootChart C K S)

set_option backward.isDefEq.respectTransparency false in
/-- The image of a rational point in diagram coordinates. -/
def point (g : rationalPoints S.toGrp) : D'.X →+ Additive Kˣ where
  toFun χ := Additive.ofMul (Lie.characterValue (R.coord χ)
    (rationalCoeffEquiv K (baseChanged F K S.toGrp) (rationalExtend F K S.toGrp g)))
  map_zero' := by rw [map_zero, IndependentWeightProduct.characterValue_zero]; rfl
  map_add' χ ψ := by rw [map_add, IndependentWeightProduct.characterValue_add]; rfl

/-- Two original roots give the same index if their restrictions are
Galois conjugate. This also identifies equal restrictions. -/
def rel : Setoid {α : D.I // ¬DiagramHasHalfRoot C α} where
  r α β := ∃ σ, ∀ y, diagramRestriction C α.val (R.act σ y) = diagramRestriction C β.val y
  iseqv := by
    constructor
    · intro α
      exact ⟨1, fun y => by rw [map_one]; rfl⟩
    · rintro α β ⟨σ, hσ⟩
      exact ⟨σ⁻¹, fun y => by
        rw [← hσ, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩
    · rintro α β c ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact ⟨σ * τ, fun y => by rw [map_mul, Module.End.mul_apply, hσ, hτ]⟩

/-- Galois orbits of indivisible restricted roots. -/
def Index := Quotient R.rel

instance : Fintype R.Index := by
  unfold Index
  exact Fintype.ofFinite _

/-- A representative in each orbit, with its quotient character. -/
def orbit (i : R.Index) : DiagramRootOrbit C where
  α := (Quotient.out (s := R.rel) i).val
  indivisible := (Quotient.out (s := R.rel) i).property
  χ := (R.norms (Quotient.out (s := R.rel) i).val).choose
  norm := (R.norms (Quotient.out (s := R.rel) i).val).choose_spec
  period := R.period _ (Quotient.out (s := R.rel) i).property

theorem existsUnique_orbit (α : D.I) (hα : ¬DiagramHasHalfRoot C α) :
    ∃! i : R.Index, ∃ σ, ∀ y, diagramRestriction C (R.orbit i).α (R.act σ y) =
      diagramRestriction C α y := by
  let a : {α : D.I // ¬DiagramHasHalfRoot C α} := ⟨α, hα⟩
  let i := Quotient.mk R.rel a
  refine ⟨i, Quotient.exact (Quotient.out_eq i), ?_⟩
  intro j hj
  exact (Quotient.out_eq (s := R.rel) j).symm.trans (Quotient.sound hj)

def character (i : R.Index) := R.coord (R.orbit i).χ

abbrev rootField (i : R.Index) := torusCharacterField K S (R.character i)

theorem mem_stabilizer_iff (i : R.Index) (σ : K ≃ₐ[F] K) :
    σ ∈ torusCharacterStabilizer K S (R.character i) ↔ ∀ y,
      diagramRestriction C (R.orbit i).α (R.act σ⁻¹ y) = diagramRestriction C (R.orbit i).α y := by
  let a := fun χ => R.coord.symm (characterLattice.galoisRepresentation F K S σ (R.coord χ))
  rw [← (R.orbit i).norm.fixed_iff C a (R.act σ⁻¹) (R.dual σ _)]
  exact (R.coord.symm_apply_eq).symm

theorem mem_rootField_iff (i : R.Index) (x : K) :
    x ∈ R.rootField i ↔ ∀ σ : K ≃ₐ[F] K, (∀ y,
      diagramRestriction C (R.orbit i).α (R.act σ⁻¹ y) = diagramRestriction C (R.orbit i).α y) →
      σ x = x := by
  rw [rootField, torusCharacterField, IntermediateField.mem_fixedField_iff]
  simp_rw [R.mem_stabilizer_iff]

/-- The root norm at a rational point, in its own root field. -/
def value (g : rationalPoints S.toGrp) (i : R.Index) : R.rootField i :=
  rootFieldValue K S (R.character i) g

theorem value_eq (g : rationalPoints S.toGrp) (i : R.Index) :
    (R.value g i : K) = ((R.point g (R.orbit i).χ).toMul : K) := rfl

theorem regular {g : rationalPoints S.toGrp} (hr : DiagramGroupRegular C (R.point g))
    (s : D.Y →+ Additive ℂˣ) (r : ∀ i, RootFactor (R.rootField i))
    (hk : ∀ i, (r i).kind = (R.orbit i).kind s) (i : R.Index) :
    (r i).Regular (R.value g i) :=
  (R.orbit i).regular hr R.norms (R.rootField i).val.toRingHom
    (z := R.value g i) (R.value_eq g i) s (r i) (hk i)

end DiagramRootChart
end Langlands.Endoscopy.Weighted
