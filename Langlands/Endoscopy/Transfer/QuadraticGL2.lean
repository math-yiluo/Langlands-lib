import Langlands.Endoscopy.Transfer.Orbital
import Langlands.Endoscopy.EllipticSL2.LabesseLanglands
import Langlands.Endoscopy.EllipticSL2.RootCover

/-! # Quadratic determinant twist on GL₂ -/

noncomputable section
open scoped MatrixGroups
open Langlands.LocalClassField Matrix.SpecialLinearGroup MeasureTheory
namespace Langlands.Endoscopy.Transfer.QuadraticGL2
open EllipticSL2 SimultaneousTransfer

variable {F : Type} [Field F] {d : F}

/-- The multiplication representation in the ordered basis `(1, η)`, where `η² = d`. -/
def mulRep (d : F) : (Extension d)ˣ →* GL (Fin 2) F :=
  (MulAut.conj (basisSwap F)).toMonoidHom.comp (Units.map (matrix d).toMonoidHom)

/-- The square root of the absolute discriminant on the regular orbit. -/
def discr (v : AbsoluteValue F ℝ) (z : (Extension d)ˣ) : ℂ :=
  (Real.sqrt (v (4 * d * z.val.im ^ 2)) / Real.sqrt (v (Algebra.norm F z.val)) : ℝ)

variable [Fact (¬ IsSquare d)]

/-- The norm sign of the determinant. -/
def detTwist (h : (normSubgroup d).index = 2) : GL (Fin 2) F →* ℂˣ where
  toFun g := let a := normSign (Extension d) (Matrix.GeneralLinearGroup.det g)
             ⟨a, a, by dsimp [a, normSign]; split <;> simp,
               by dsimp [a, normSign]; split <;> simp⟩
  map_one' := Units.ext (by simp [normSign])
  map_mul' g k := by
    apply Units.ext
    simp only [Units.val_mul, normSign]
    unfold normSubgroup at h
    rw [map_mul, Subgroup.mul_mem_iff_of_index_two h]
    split_ifs <;> simp_all

/-- Labesse–Langlands' nonsplit `d(γ)` for the reference element `r`. -/
def llWeight (v : AbsoluteValue F ℝ) (L : ℂ) (r z : (Extension d)ˣ) : ℂ :=
  L * normWeight d (z.val.im / r.val.im) * discr v z

/-- The sign on the orbit in lower-left coordinates. -/
def entryWeight (d : F) [Fact (¬ IsSquare d)] (f : GL (Fin 2) F → ℂ) (x : GL (Fin 2) F) : ℂ :=
  normWeight d (x.val 1 0) * f x

/-- The norm index at nonsplit places, the regular orbit, its character and
its transfer equation in matrix entries. -/
def QuadraticGL2Statement : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (a : K) [Fact (¬ IsSquare a)], (normSubgroup a).index = 2) ∧
  (∀ a : ℝ, ∀ [Fact (¬ IsSquare a)], (normSubgroup a).index = 2) ∧
  ∀ (K : Type) [Field K] [CharZero K] (a : K) [Fact (¬ IsSquare a)]
    (h : (normSubgroup a).index = 2),
    detTwist h ≠ 1 ∧ (∀ g, detTwist h g ^ 2 = 1) ∧
    ∀ (v : AbsoluteValue K ℝ) (L : ℂ) (r : (Extension a)ˣ), r.val.im ≠ 0 →
      (∀ w : Torus a, mulRep a w.val = toGL (llEmbed w) ∧
        llWeight v L r w.val = llFactor v L r w) ∧
      ∀ z : (Extension a)ˣ, z.val.im ≠ 0 →
        let y := mulRep a z
        let C := (TwistedSpace.ofAut (MulEquiv.refl _)).centralizer y
        C = (mulRep a).range ∧ C ≤ (detTwist h).ker ∧
        (∀ x : GL (Fin 2) K, (∃ g, g⁻¹ * y * g = x) ↔
          x.val.trace = 2 * z.val.re ∧ x.val.det = Algebra.norm K z.val) ∧
        (∀ g : GL (Fin 2) K,
          normWeight a ((g⁻¹ * y * g).val 1 0) =
            normWeight a z.val.im * (detTwist h g : ℂ)) ∧
        ∀ [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
          [MeasurableSpace (GL (Fin 2) K)] [BorelSpace (GL (Fin 2) K)]
          (dg : Measure (GL (Fin 2) K)) [dg.IsHaarMeasure] (m : OrbitMeasure dg C)
          (f : GL (Fin 2) K → ℂ),
          llWeight v L r z * twistedOrbitalIntegral (MulEquiv.refl _) y m (detTwist h) f =
            L * normWeight a r.val.im * discr v z * orbitalIntegral y m (entryWeight a f)

end Langlands.Endoscopy.Transfer.QuadraticGL2
