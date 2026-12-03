import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsFreeDescent

/-!
# Descent of specified free lattices for condensed coefficients

Integral transition isomorphisms allow descent of the free lattices spanned
by fixed trivializations. The descended lattice is included in the restriction
of scalars, and its local bases identify the specified local inclusions.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.AlgebraicGeometry

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
  [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
  (a : Λ ⟶ Λ') [IsMonHom a] {S : Scheme.{u}}
  (L : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ' S))
  (𝒰 : Scheme.Cover.{u} Scheme.proetalePrecoverage S) {n : 𝒰.I₀ → ℕ}
  (e : ∀ i, Mod.finiteFree (condensedRingObj Λ' (𝒰.X i)) (n i) ≅
    (CondensedRing.upperStar Λ' (𝒰.f i)).obj L)

/-- A lattice with the specified local bases, expressed by its inclusion into the
restriction of scalars of `L`. -/
def HasSpecifiedFreeLattice : Prop :=
  ∃ (M : Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ S))
    (inclusion : M ⟶ (Mod.comap (coefficientMap a S)).obj L),
    Mono inclusion ∧
      IsIso (((Mod.extendRestrictAdjunction (coefficientMap a S)).homEquiv _ _).symm inclusion) ∧
      ∃ b : ∀ i, Mod.finiteFree (condensedRingObj Λ (𝒰.X i)) (n i) ≅
          (CondensedRing.upperStar Λ (𝒰.f i)).obj M,
        ∀ i, (b i).hom ≫ (CondensedRing.upperStar Λ (𝒰.f i)).map inclusion =
          finiteFreeLatticeUpperStar a (e i)

set_option maxHeartbeats 5000000 in
/-- If the transition isomorphisms and their inverses are defined over `Λ`, the
specified free lattices on the members of a finite pro-étale cover glue. -/
theorem hasSpecifiedFreeLattice_of_isDefinedOver [Finite 𝒰.I₀]
    {P : 𝒰.I₀ → 𝒰.I₀ → Scheme.{u}} {p₁ : ∀ i j, P i j ⟶ 𝒰.X i}
    {p₂ : ∀ i j, P i j ⟶ 𝒰.X j}
    (hP : ∀ i j, IsPullback (p₁ i j) (p₂ i j) (𝒰.f i) (𝒰.f j))
    (hmono : ∀ i, Mono ((Mod.extendRestrictAdjunction (coefficientMap a (𝒰.X i))).unit.app
      (Mod.finiteFree (condensedRingObj Λ (𝒰.X i)) (n i))))
    (hdef : ∀ i j,
      IsDefinedOver a (p₁ i j) (p₂ i j) (finiteFreeTransition (hP i j) (e i) (e j)).hom ∧
        IsDefinedOver a (p₂ i j) (p₁ i j) (finiteFreeTransition (hP i j) (e i) (e j)).inv) :
    HasSpecifiedFreeLattice a L 𝒰 e := by
  have (i : 𝒰.I₀) : WeaklyEtale (𝒰.f i) :=
    Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ 𝒰.mem₀ (.mk i)
  let σ (i : 𝒰.I₀) := finiteFreeLatticeUpperStar a (e i)
  have (i : 𝒰.I₀) : Mono (σ i) := by
    have := hmono i
    exact mono_finiteFreeLatticeUpperStar a (e i)
  choose ψ hψ using fun i j ↦
    exists_iso_upperStar_cokernel_finiteFreeLatticeUpperStar a (hP i j) (e i) (e j) (hdef i j)
  let M₀ := (Mod.comap (coefficientMap a S)).obj L
  let π (i : 𝒰.I₀) := cokernel.π (σ i)
  let d := kernelDescentMap Λ 𝒰.f M₀ π
  choose b hb using fun i ↦
    exists_iso_upperStar_kernel_kernelDescentMap hP hψ i (σ i) (cokernel.condition _)
      (Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _))
  have hK : IsIso (((Mod.extendRestrictAdjunction (coefficientMap a S)).homEquiv _ _).symm
      (kernel.ι d)) := by
    refine isIso_homEquiv_symm_of_cover a _ 𝒰 fun i ↦ ?_
    rw [(Iso.eq_inv_comp (b i)).2 (hb i), Category.assoc,
      Adjunction.homEquiv_naturality_left_symm]
    have := isIso_homEquiv_symm_finiteFreeLatticeUpperStar a (e i)
    infer_instance
  exact ⟨kernel d, kernel.ι d, inferInstance, hK, b, hb⟩

end Langlands.AlgebraicGeometry
