import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement
import Langlands.Representation.RealReductive.ParabolicCentralAction

/-! # Finiteness of central orbits after split specialization -/

open Langlands.Algebra Langlands.Algebra.LieCentralRadical
open UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private abbrev leviComplex := ℂ ⊗[ℝ] P.leviLieSubalgebra

private abbrev leviCenter := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviComplex P))

local notation "ZG" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
local notation "ZM" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra)

private theorem leviSplitComplement_commutes (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (X : P.leviLieSubalgebra) (Y : P.zeroLevi.lieAlgebra) :
    ⁅X - P.zeroLeviToLevi hz (P.leviZeroProjection hz X), P.zeroLeviToLevi hz Y⁆ = 0 := by
  have h := (P.mem_leviLie.mp (P.zeroLeviToLevi hz Y).property).2 _ (P.splitProj_mem X)
  apply Subtype.ext
  change (((X : 𝔸) - ((X : 𝔸) - P.splitProj X)) * (Y : 𝔸) -
    (Y : 𝔸) * ((X : 𝔸) - ((X : 𝔸) - P.splitProj X))) = 0
  rw [sub_sub_cancel]
  exact sub_eq_zero.mpr h.eq.symm

private theorem complexLeviSplitComplement_commutes (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (X : leviComplex P) (Y : P.zeroLevi.complexLieAlgebra) :
    ⁅X - baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz)
        (baseChangeHom (K := ℂ) (P.leviZeroProjection hz) X),
      baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) Y⁆ = 0 := by
  induction X using TensorProduct.inductionOn with
  | add X X' hX hX' =>
    simp only [map_add, add_sub_add_comm, add_lie, hX, hX', add_zero]
  | tmul c X =>
    induction Y using TensorProduct.inductionOn with
    | add Y Y' hY hY' => rw [map_add, LieRing.lie_add, hY, hY', add_zero]
    | tmul d Y =>
      simp only [baseChangeHom_tmul, ← TensorProduct.tmul_sub, LieAlgebra.ExtendScalars.bracket_tmul,
        P.leviSplitComplement_commutes hz, TensorProduct.tmul_zero]

/-- Every central element of the zero Levi lifts to a central element before
specializing the split factor. -/
theorem leviCenterSpecialization_surjective (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (ν : P.ComplexDual) : Function.Surjective (P.leviCenterSpecialization hz ν) := by
  let j := baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz)
  let i := LieEnvelopingEquiv.centerMapOfComplement j
    (baseChangeHom (K := ℂ) (P.leviZeroProjection hz)) (P.complexLeviSplitComplement_commutes hz)
  have hleft : (P.leviEvaluationProjection hz ν).comp (LieEnvelopingEquiv.map j) =
      AlgHom.id ℂ _ := by
    apply hom_ext
    apply LieHom.ext
    intro X
    change P.leviEvaluationProjection hz ν (LieEnvelopingEquiv.map j (ι ℂ X)) = ι ℂ X
    rw [LieEnvelopingEquiv.map_generator, P.leviEvaluationProjection_ι]
    have hproj (Y : P.zeroLevi.complexLieAlgebra) :
        baseChangeHom (K := ℂ) (P.leviZeroProjection hz) (j Y) = Y := by
      induction Y using TensorProduct.inductionOn with
      | add X Y hX hY => simp [hX, hY]
      | tmul c Y => simp [j, P.leviZeroProjection_zeroLevi hz]
    have hshift (Y : P.zeroLevi.complexLieAlgebra) : P.leviEvaluationShift ν (j Y) = 0 := by
      induction Y using TensorProduct.inductionOn with
      | add X Y hX hY => simp [hX, hY]
      | tmul c Y => simp [j, P.leviEvaluationShift_tmul, P.leviSplitProjection_zeroLevi hz]
    rw [hproj, hshift, map_zero, add_zero]
  intro z
  refine ⟨i z, Subtype.ext ?_⟩
  exact DFunLike.congr_fun hleft z.val

private theorem finiteOrbit_of_finiteAlgHom
    {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    (c : A →ₐ[ℂ] B) (hfin : c.Finite) (act : B →ₐ[ℂ] Module.End ℂ W) (x : W)
    (χ : A →ₐ[ℂ] ℂ) (hχ : ∀ z, act (c z) x = χ z • x) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : B => act a x)) := by
  let _ : Algebra A B := c.toRingHom.toAlgebra
  have hmodule : Module.Finite A B := hfin
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hmodule.fg_top
  let T (a : B) : W := act a x
  let F : Submodule ℂ W := Submodule.span ℂ (Set.range fun i : Fin n => T (b i))
  have hT (a : B) : T a ∈ F := by
    have ha : a ∈ Submodule.span A (Set.range b) := hb.symm ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp [T]
    | add a b ha hb h₁ h₂ =>
      simpa only [T, map_add, LinearMap.add_apply] using F.add_mem h₁ h₂
    | smul z a ha ih =>
      change act (c z * a) x ∈ F
      rw [mul_comm, map_mul, Module.End.mul_apply, hχ, map_smul]
      exact F.smul_mem _ ih
  have hle : Submodule.span ℂ (Set.range T) ≤ F := Submodule.span_le.mpr
    (fun _ ⟨a, ha⟩ => ha ▸ hT a)
  let _ : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- After a finite parabolic projection and split specialization, a vector
on which the ambient center acts through scalars has finite zero-Levi central orbit. -/
def ZeroLeviCenterFinitenessStatement : Prop :=
  ∀ (hz : ZeroLeviLieAlgebraStatement.{u, v}) (ν : P.ComplexDual)
    (p : ZG →ₐ[ℂ] leviCenter P), p.Finite →
    ∀ {W : Type w} [AddCommGroup W] [Module ℂ W]
      (d : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (x : W)
      (χ : ZG →ₐ[ℂ] ℂ),
      (∀ z : ZG, lift ℂ d (P.leviCenterSpecialization hz ν (p z)).val x = χ z • x) →
      IsEnvelopingCenterFinite P.zeroLevi d x

set_option maxHeartbeats 800000 in
theorem zeroLeviCenterFiniteness : ZeroLeviCenterFinitenessStatement.{u, v, w} P := by
  intro hz ν p hp W _ _ d x χ hχ
  let s : leviCenter P →ₐ[ℂ] ZM := P.leviCenterSpecialization hz ν
  have hs : Function.Surjective s := P.leviCenterSpecialization_surjective hz ν
  have hfin : (s.comp p).Finite := (AlgHom.Finite.of_surjective s hs).comp hp
  let act : ZM →ₐ[ℂ] Module.End ℂ W := (lift ℂ d).comp (ZM).val
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : ZM => act a x))
  exact finiteOrbit_of_finiteAlgHom (s.comp p) hfin act x χ hχ

end Langlands.RealReductive.ParabolicPair
