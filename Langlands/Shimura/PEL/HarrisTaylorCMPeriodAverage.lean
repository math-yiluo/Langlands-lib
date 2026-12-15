import Langlands.Shimura.PEL.HarrisTaylorCMPeriodTransport
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFrameLattice
import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionAverage
import Langlands.AbelianScheme.Tate.WeilHom0Pullback
import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof

/-! # The rational row of the averaged CM pairing -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open scoped TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open NumberField
namespace InitialPolarization

variable {S : Scheme.{0}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
    {P : Prerequisites.{0}} (J : InitialPolarization P X)
    {M : Type} [Field M] [NumberField M] [IsCMField M]
    (ρ : M →+* End0 X) (ψ : LinearMap.BilinForm ℚ M)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {p : ℕ} {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (t : Over S)

local notation "R" => PrimeToFiniteAdeles p
local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "V" => R ⊗[ℚ] M
local notation "tw" => Γ(t.left, ⊤)
local notation "MU" => TateTwist.Divisibility.primeToFiniteAdeleModule tw hAway
local notation "MX" => GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp t hAway
local notation "pair" => rationalWeilAlongHom0BilinearMap P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    J.W.hasDual J.W.geometry J.W.inverseBundle J.W.evaluation compatibility t
local notation "act" => Tate.rationalHomMap t Away

/-- The basis and value coordinates of the regular away frame. -/
structure RegularCoordinates where
  frame : letI := MX; (V) ≃ₗ[R] Tate.RationalAway X t p
  twist : letI := MU; TateTwist.Divisibility.RationalAway tw p ≃ₗ[R] R
  right : ∀ b : M, ∀ x, act (ρ b).asHom (frame x) = frame (x * (1 ⊗ₜ[ℚ] b))
  pairing : ∀ x y : M, twist (pair (homToHom0 J.lam) Away
    (frame (1 ⊗ₜ[ℚ] x)) (frame (1 ⊗ₜ[ℚ] y))) = algebraMap ℚ R (ψ x y)

omit [IsCMField M] in
theorem nonempty_regularCoordinates
    (F : J.RegularAway ρ.toRatAlgHom ψ compatibility hAway t) :
    Nonempty (J.RegularCoordinates ρ ψ compatibility hAway t) := by
  let := MX
  let := MU
  let := scalarExtensionAlgebraModule M M R
  let := Tate.primeToFiniteAdeleAlgebraModule X t hAway ρ.toRatAlgHom
  let e : (V) ≃ₗ[R] Tate.RationalAway X t p :=
    { F.1.toAddEquiv with
      map_smul' := by
        intro r x
        change F.1 (r • x) = Tate.primeToFiniteAdeleAction X t hAway r (F.1 x)
        have he := F.1.map_smul ((1 : M) ⊗ₜ[ℚ] r) x
        rw [scalarExtensionAlgebraModule_one_tmul_smul] at he
        change F.1 (r • x) = Tate.primeToFiniteAdeleAlgebraAction X t hAway ρ.toRatAlgHom
          ((1 : M) ⊗ₜ[ℚ] r) (F.1 x) at he
        simpa only [Tate.primeToFiniteAdeleAlgebraAction_tmul, map_one, Module.End.one_apply]
          using he }
  obtain ⟨a, ha⟩ := F.2
  refine ⟨e, a.symm, ?_, ?_⟩
  · intro b x
    have he := F.1.map_smul (b ⊗ₜ[ℚ] (1 : R)) x
    change F.1 ((b ⊗ₜ[ℚ] (1 : R)) • x) = Tate.primeToFiniteAdeleAlgebraAction X t hAway
      ρ.toRatAlgHom (b ⊗ₜ[ℚ] (1 : R)) (F.1 x) at he
    rw [Tate.primeToFiniteAdeleAlgebraAction_tmul, map_one, Module.End.one_apply,
      Tate.rationalEndAction_apply] at he
    refine he.symm.trans (congrArg F.1 ?_)
    clear he
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, hx, hy, add_mul]
    | tmul r y => rw [scalarExtensionAlgebraModule_tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, smul_eq_mul, mul_comm b]
  · intro x y
    apply a.symm_apply_eq.mpr
    have he := ha ((1 : R) ⊗ₜ[ℚ] x) ((1 : R) ⊗ₜ[ℚ] y)
    rw [LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one] at he
    exact he

/-- The rational bilinear form given by the weighted trace-basis pullbacks. -/
def averageForm (B : CMTraceBasis M) : LinearMap.BilinForm ℚ M :=
  ∑ i, B.weight i • ψ.compl₁₂ (LinearMap.mul ℚ M (B.basis i)) (LinearMap.mul ℚ M (B.basis i))

variable {J ρ ψ compatibility hAway t} (E : J.RegularCoordinates ρ ψ compatibility hAway t)

namespace RegularCoordinates

local notation "v[" x "]" => E.frame ((1 : R) ⊗ₜ[ℚ] x)

omit [IsCMField M] in
private theorem acts (x y : M) : act (ρ x).asHom (v[y]) = v[x * y] := by
  rw [E.right, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm y]

theorem average (B : CMTraceBasis M) (x y : M) :
    E.twist (pair (J.W.cmAverage P ρ (homToHom0 J.lam) B) Away (v[x]) (v[y])) =
      algebraMap ℚ R (averageForm ψ B x y) := by
  let := MU
  let L : Hom0 X (J.W.dual P) →ₗ[ℚ] TateTwist.Divisibility.RationalAway tw p :=
    { toFun := fun f => pair f Away (v[x]) (v[y])
      map_add' := fun f g => rationalWeilAlongHom0BilinearMap_add ..
      map_smul' := fun q f => rationalWeilAlongHom0BilinearMap_smul .. }
  change E.twist (L (J.W.cmAverage P ρ (homToHom0 J.lam) B)) = _
  simp only [DualWitness.cmAverage, averageForm, map_sum, LinearMap.sum_apply,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_rat_smul, map_rat_smul]
  apply congrArg (B.weight i • ·)
  have he := rationalWeilAlongHom0BilinearMap_pullback P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.hasDual
    J.W.geometry J.W.geometry J.W.inverseBundle J.W.evaluation J.W.inverseBundle J.W.evaluation
    (J.W.additivity P J.W) compatibility rationalWeilFunctoriality t Away
    (ρ (B.basis i)).asHom (homToHom0 J.lam) (v[x]) (v[y])
  rw [E.acts, E.acts] at he
  exact (congrArg E.twist he.symm).trans (E.pairing _ _)

theorem scaled_average (B : CMTraceBasis M) (c x : M) :
    E.twist (pair (comp0 _ _ _ (ρ c).asHom (J.W.cmAverage P ρ (homToHom0 J.lam) B))
      Away (E.frame 1) (v[x])) = algebraMap ℚ R (averageForm ψ B 1 (c * x)) := by
  have he := E.average B 1 (c * x)
  rw [← E.acts, ← Algebra.TensorProduct.one_def] at he
  have hc : act (comp0 _ _ _ (ρ c).asHom (J.W.cmAverage P ρ (homToHom0 J.lam) B)) (v[x]) =
      act (J.W.cmAverage P ρ (homToHom0 J.lam) B) (act (ρ c).asHom (v[x])) :=
    LinearMap.congr_fun (Tate.rationalHomMap_comp t Away (ρ c).asHom
      (J.W.cmAverage P ρ (homToHom0 J.lam) B)) (v[x])
  erw [rationalWeilAlongHom0BilinearMap_apply, hc]
  exact he

end RegularCoordinates
end InitialPolarization
end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
