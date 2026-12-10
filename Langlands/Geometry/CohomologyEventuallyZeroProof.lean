import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Geometry.EtaleCohomologicalDimensionProof
import Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift
import WeilConjectures.AlgebraicGeometry.DimensionFiniteTypeField

/-!
# Vanishing of λ-adic cohomology in large degrees

The levels of a lisse reduction system with finite residue field are finite locally constant,
hence killed by a nonzero integer; Artin's bound `cd(X) ≤ 2 dim X` kills their cohomology above
twice the dimension, and the λ-adic cohomology, a scalar extension of the limit, vanishes there.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz

/-- Multiples of a morphism of sheaves are computed sectionwise. -/
theorem sheafHom_nsmul_app {C : Type*} [Category C] {J : GrothendieckTopology C} {A : Type*}
    [Category A] [Preadditive A] {P Q : Sheaf J A} (m : ℕ) (f : P ⟶ Q) (U : Cᵒᵖ) :
    (m • f).hom.app U = m • f.hom.app U := by
  induction m with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ m ih => rw [succ_nsmul, succ_nsmul, Sheaf.Hom.add_app, ih]

/-- A sheaf of modules is killed by `N` when its underlying abelian sheaf, lifted one universe
up, is killed by `N`. -/
theorem nsmul_id_eq_zero_of_moduleLiftSheaf {R : Type u} [CommRing R] {X : Scheme.{u}}
    (T : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) {N : ℕ}
    (h : N • 𝟙 (Langlands.Cohomology.moduleLiftSheaf T) = 0) : N • 𝟙 T = 0 := by
  ext U s
  have h1 : ((N • 𝟙 (Langlands.Cohomology.moduleLiftSheaf T)).hom.app U).hom
      (ULift.up s : (Langlands.Cohomology.moduleLiftFunctor R).obj (T.obj.obj U)) = 0 := by
    rw [h]; rfl
  rw [sheafHom_nsmul_app, AddCommGrpCat.hom_nsmul] at h1
  rw [sheafHom_nsmul_app, ModuleCat.hom_nsmul]
  change N • s = 0
  exact congrArg ULift.down h1

/-- Each level of a lisse reduction system with finite residue field is finite locally
constant. -/
theorem isFiniteLocallyConstant_of_isLisse {𝒪 : Type u} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsNoetherianRing 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)] {X : Scheme.{u}}
    (L : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) (hL : IsLisseReductionSystem L) (n : ℕ) :
    Langlands.Cohomology.IsFiniteLocallyConstantEtaleSheaf (L.obj (op n)) := by
  intro x
  obtain ⟨U, r, hx, e⟩ := hL.1 n x
  exact ⟨U, _, hx, inferInstanceAs (Finite (Fin r → _)), e⟩

/-- A scheme of finite type over a field has dimension at most some natural number. -/
theorem exists_topologicalKrullDim_le {K : Type u} [Field K] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a] :
    ∃ d : ℕ, topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
  have h := topologicalKrullDim_lt_top_of_finiteType a
  induction h' : topologicalKrullDim X with
  | bot => exact ⟨0, bot_le⟩
  | coe m =>
    induction m with
    | top => rw [h'] at h; exact absurd h (lt_irrefl _)
    | coe d => exact ⟨d, le_rfl⟩

/-- The scalar extension of the limit of a diagram of zero modules is zero. -/
theorem subsingleton_lambdaSpace {𝒪 : Type u} [CommRing 𝒪] (K : Type u) [Field K]
    [Algebra 𝒪 K] (D : ℕᵒᵖ ⥤ ModuleCat.{u} 𝒪) (hD : ∀ n, Subsingleton (D.obj n)) :
    Subsingleton (lambdaSpace K D) := by
  have hz : IsZero (limit D) := by
    rw [IsZero.iff_id_eq_zero]
    refine limit.hom_ext fun j => ?_
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
  have : Subsingleton (limit D : ModuleCat.{u} 𝒪) := ModuleCat.subsingleton_of_isZero hz
  have h0 : ∀ z : lambdaSpace K D, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- The λ-adic étale cohomology of a lisse reduction system on a proper scheme over an
algebraic closure of a finite field vanishes above twice the dimension. -/
theorem cohomologyEventuallyZero : CohomologyEventuallyZeroStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ _ _ X _ S
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le X.base.hom
  refine ⟨2 * d + 1, fun i hi => subsingleton_lambdaSpace K _ fun n => ?_⟩
  have hfl := isFiniteLocallyConstant_of_isLisse S.obj S.property n.unop
  have : CompactSpace X.base.left :=
    QuasiCompact.compactSpace_of_compactSpace X.base.hom
  obtain ⟨N, hN0, hN, -⟩ := Langlands.Cohomology.moduleLiftSheaf_properties _ hfl
  exact torsionCohomologicalDimension Ω X.base.left X.base.hom d hd 𝒪 (S.obj.obj n) N hN0
    (nsmul_id_eq_zero_of_moduleLiftSheaf _ hN) i (by omega)

end Langlands.Geometry.LambdaAdicRealization
