import Langlands.Endoscopy.Cover.PseudoFundamental
import Langlands.Endoscopy.Data.SL2NormOneDual
import Langlands.Endoscopy.DualTorus
import Langlands.GroupTheory.CocycleExtension
import Mathlib.Topology.Algebra.Group.Extension

/-! # The twisted L-group of a torus and cochains for its parameters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality Multiplicative
open NormalizedTwoCocycle.Extension

universe u v

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  (ρ : Representation ℤ Γ M)

/-- Complex dual with the evaluation topology and the action indexed by `ρ`. -/
def AnalyticDual (_ρ : Representation ℤ Γ M) := DualPoints M

instance : CommGroup (AnalyticDual ρ) := inferInstanceAs (CommGroup (DualPoints M))
instance : TopologicalSpace (AnalyticDual ρ) := evaluationTopology M

/-- The underlying character. -/
def AnalyticDual.character : AnalyticDual ρ ≃* DualPoints M := MulEquiv.refl _

/-- The coordinates defining the topology. -/
def AnalyticDual.coordinates : AnalyticDual ρ →* (M → ℂˣ) where
  toFun a m := character ρ a (ofAdd m)
  map_one' := rfl
  map_mul' _ _ := rfl

instance : IsTopologicalGroup (AnalyticDual ρ) :=
  isTopologicalGroup_induced (AnalyticDual.coordinates ρ)

instance : MulDistribMulAction Γ (AnalyticDual ρ) where
  smul s a := dualAct ρ s a
  one_smul a := DFunLike.congr_fun (map_one (Data.SL2EllipticTorus.latticeDualAction ρ
    (MonoidHom.id Γ))) (AnalyticDual.character ρ a)
  mul_smul s r a := DFunLike.congr_fun (map_mul (Data.SL2EllipticTorus.latticeDualAction ρ
    (MonoidHom.id Γ)) s r) (AnalyticDual.character ρ a)
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

variable {ρ} (t : TwoCocycle ρ)

/-- The normalized two-cocycle valued in the analytic dual. -/
def lCocycle : NormalizedTwoCocycle Γ (AnalyticDual ρ) where
  toFun p := (AnalyticDual.character ρ).symm (TwoCocycle.eval ρ t p)
  normalized := ((TwoCocycle.rep ρ t).property.2.1 1)
  cocycle s r q := by
    rw [mul_comm]
    apply (AnalyticDual.character ρ).injective
    apply MonoidHom.ext
    exact fun m => (TwoCocycle.rep ρ t).property.2.2.2 s r q m.toAdd

/-- Kaletha (2.2.2), with the product topology. -/
abbrev TorusLGroup := (lCocycle t).Extension

variable {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)

/-- Continuous L-homomorphisms over `q`, before conjugating. -/
abbrev ParameterLift := {φ : W →ₜ* TorusLGroup t // ∀ w, projection (lCocycle t) (φ w) = q w}

/-- A continuous cochain with inverse differential equal to the inflation of `t`. -/
abbrev ParameterCochain := {c : C(W, AnalyticDual ρ) // ∀ w v,
  c (w * v) = c w * (q w • c v) * lCocycle t (q w, q v)}

/-- Difference by a principal one-cocycle. -/
def DiffersByBoundary (c d : ParameterCochain t q) : Prop :=
  ∃ a : AnalyticDual ρ, ∀ w, d.val w = a * c.val w * (q w • a⁻¹)

/-- Conjugacy by an element of the dual torus in the L-group. -/
def DualConjugate (φ ψ : ParameterLift t q) : Prop :=
  ∃ a : AnalyticDual ρ, ∀ w, ψ.val w = inl (lCocycle t) a * φ.val w * (inl (lCocycle t) a)⁻¹

/-- The cochain fibre modulo coboundaries. -/
abbrev CochainClasses := Quot (DiffersByBoundary t q)

/-- Parameters up to dual-torus conjugacy. -/
abbrev ParameterClasses := Quot (DualConjugate t q)

/-- The extension and the cochain description of parameters, retaining the
specified graph at both the representative and the class level. -/
def LGroupAt : Prop :=
  IsTopologicalGroup (TorusLGroup t) ∧
  TopologicalGroup.IsSES (inl (lCocycle t)) (projection (lCocycle t)) ∧
  ∃ e : ParameterCochain t q ≃ ParameterLift t q,
    (∀ c w, ((e c).val w).left = c.val w) ∧
    (∀ c d, DiffersByBoundary t q c d ↔ DualConjugate t q (e c) (e d)) ∧
    ∃ E : CochainClasses t q ≃ ParameterClasses t q,
      ∀ c, E (Quot.mk _ c) = Quot.mk _ (e c)

/-- Equation (2.2.2) and the parameter side of Corollary 2.2.4(3)–(4)
for the geometric cocharacters of an actual torus. -/
def TorusLGroupStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
    (z : TwoCocycle (torusAction F K T))
    (V : Type v) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (p : V →ₜ* (K ≃ₐ[F] K)), LGroupAt z p

end Langlands.Endoscopy.Cover
