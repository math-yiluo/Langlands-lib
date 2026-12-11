import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.ParabolicLeviCartanConnected

/-! # The complex Lie directions of a Levi Cartan centralizer -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.LinearLieGroup NormedSpace Set

open private complexHullLie complexHullLie_smul exists_complexLie_lift complexLieInclusion
  complexLieInclusion_lie instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

open private includeRight_mem_complexHullLie
  from Langlands.Representation.RealReductive.ComplexHullExponential

open private i_smul_cartanInclusion_fixed
  from Langlands.Representation.RealReductive.ParabolicLeviCartanDensity

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "M₀" => P.zeroLevi.identityComponent
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands instCompleteSpaceTensorProductRealComplex_langlands

private def complexLeviCartanGenerators (T : LieSubalgebra ℝ (M₀).lieAlgebra) : Set B :=
  range (fun a : P.splitPart => j (a : A)) ∪ range (P.complexLeviCartanInclusion T)

/-- The complex span of the split component and the chosen Cartan directions of the zero Levi. -/
def complexLeviCartanDirections (T : LieSubalgebra ℝ (M₀).lieAlgebra) : Submodule ℂ B :=
  Submodule.span ℂ (P.complexLeviCartanGenerators T)

private theorem complexLeviCartanGenerators_commute {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hT : (M₀).IsCartanSubalgebra T) :
    ∀ x ∈ P.complexLeviCartanGenerators T, ∀ y ∈ P.complexLeviCartanGenerators T, Commute x y := by
  have hsplit (a : P.splitPart) (t : T) :
      Commute (a : A) ((t : (M₀).lieAlgebra) : A) := by
    have ht : ((t : (M₀).lieAlgebra) : A) ∈ P.zeroLevi.lieAlgebra :=
      P.zeroLevi.identityComponent_lieAlgebra ▸ (t : (M₀).lieAlgebra).property
    exact (P.mem_lieAlgebra_leviGroup.mp
      (P.mem_leviGroup_lieAlgebra_of_mem_zeroLevi ht)).2 a a.property
  rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩) _ (⟨b, rfl⟩ | ⟨s, rfl⟩)
  · have hab : Commute (a : A) (b : A) := P.commute a a.property b b.property
    exact hab.map j
  · exact (hsplit a s).map j
  · exact (hsplit b t).symm.map j
  · exact ((M₀).commute_of_mem_cartan hT t.property s.property).map j

/-- The complex Cartan directions commute in the ambient algebra. -/
theorem commute_of_mem_complexLeviCartanDirections {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hT : (M₀).IsCartanSubalgebra T) {x y : B}
    (hx : x ∈ P.complexLeviCartanDirections T) (hy : y ∈ P.complexLeviCartanDirections T) :
    Commute x y := by
  have hspan (a : B) (ha : a ∈ P.complexLeviCartanGenerators T) :
      Commute a y := by
    induction hy using Submodule.span_induction with
    | mem b hb => exact P.complexLeviCartanGenerators_commute hT a ha b hb
    | zero => exact Commute.zero_right a
    | add b c _ _ hb hc => exact hb.add_right hc
    | smul z b _ hb => exact hb.smul_right z
  induction hx using Submodule.span_induction with
  | mem a ha => exact hspan a ha
  | zero => exact Commute.zero_left y
  | add a b _ _ ha hb => exact ha.add_left hb
  | smul z a _ ha => exact ha.smul_left z

private theorem complexLeviCartanDirections_mem_complexHullLie
    {T : LieSubalgebra ℝ (M₀).lieAlgebra} {x : B}
    (hx : x ∈ P.complexLeviCartanDirections T) : x ∈ complexHullLie P.leviGroup := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · let a' : P.leviGroup.lieAlgebra := ⟨a, P.mem_lieAlgebra_leviGroup.mpr
        ⟨P.splitPart_le a.property, fun b hb => P.commute b hb a a.property⟩⟩
      exact includeRight_mem_complexHullLie P.leviGroup a'
    · have ht : ((t : (M₀).lieAlgebra) : A) ∈ P.zeroLevi.lieAlgebra :=
        P.zeroLevi.identityComponent_lieAlgebra ▸ (t : (M₀).lieAlgebra).property
      exact includeRight_mem_complexHullLie P.leviGroup
        ⟨_, P.mem_leviGroup_lieAlgebra_of_mem_zeroLevi ht⟩
  | zero => exact (complexHullLie P.leviGroup).zero_mem
  | add x y _ _ hx hy => exact (complexHullLie P.leviGroup).add_mem hx hy
  | smul z x _ hx => exact complexHullLie_smul P.leviGroup z hx

/-- On full real points, the real exponential Lie algebra of a compact Cartan centralizer
is the underlying real space of the complex Cartan directions. -/
theorem mem_complexLeviCartanDirections_iff {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hT : (M₀).IsCompactCartan T) {x : B} :
    x ∈ P.complexLeviCartanDirections T ↔
      ∀ s : ℝ, expUnit B (s • x) ∈ P.complexLeviCartanCentralizer T := by
  constructor
  · intro hx s
    refine ⟨P.complexLeviCartanDirections_mem_complexHullLie hx s, fun t => ?_⟩
    have ht : P.complexLeviCartanInclusion T t ∈ P.complexLeviCartanDirections T :=
      Submodule.subset_span (Or.inr ⟨t, rfl⟩)
    exact ((P.commute_of_mem_complexLeviCartanDirections hT.1 hx ht).smul_left s).exp_left
  · intro hx
    let T' := P.zeroLevi.identityComponentSubalgebra T
    let eT := P.zeroLevi.identityComponentSubalgebraEquiv T
    have hT' : P.zeroLevi.IsCompactCartan T' :=
      P.zeroLevi.isCompactCartan_identityComponentSubalgebra T hT
    obtain ⟨H, e, hH, he⟩ :=
      P.exists_cartan_sum Langlands.RealReductive.zeroLeviLieAlgebra T' hT'.isThetaStableCartan
    have heT (t : T) : ((eT t : P.zeroLevi.lieAlgebra) : A) =
        ((t : (M₀).lieAlgebra) : A) :=
      P.zeroLevi.coe_identityComponentLieAlgebraEquiv t
    have hmem (z : H) : j ((z : R.lieAlgebra) : A) ∈ P.complexLeviCartanDirections T := by
      obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective z
      obtain ⟨t, rfl⟩ := eT.surjective t
      rw [he, map_add, heT]
      exact (P.complexLeviCartanDirections T).add_mem (Submodule.subset_span (Or.inl ⟨a, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨t, rfl⟩))
    have hcomm (z : H) : Commute x (j ((z : R.lieAlgebra) : A)) := by
      apply commute_of_forall_exp_smul
      intro s
      obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective z
      obtain ⟨t, rfl⟩ := eT.surjective t
      rw [he, map_add, heT]
      exact (P.complexLeviHull_commute_split (hx s).1 a.property).add_right ((hx s).2 t)
    have hxR : x ∈ complexHullLie R := fun s => P.complexLeviHull_le_complexHull (hx s).1
    obtain ⟨X, hX⟩ := exists_complexLie_lift R hR hxR
    change R.complexLieToAmbient X = x at hX
    obtain ⟨X₁, X₂, rfl⟩ := exists_eq_one_tmul_add_I_tmul' X
    have hparts (z : H) : ⁅X₁, (z : R.lieAlgebra)⁆ = 0 ∧ ⁅X₂, (z : R.lieAlgebra)⁆ = 0 := by
      have hbr : ⁅(1 : ℂ) ⊗ₜ[ℝ] X₁ + Complex.I ⊗ₜ[ℝ] X₂,
          (1 : ℂ) ⊗ₜ[ℝ] (z : R.lieAlgebra)⁆ = 0 := by
        apply R.complexLieToAmbient_injective
        rw [map_zero]
        change complexLieInclusion R _ = _
        rw [complexLieInclusion_lie]
        have hreal : j ((z : R.lieAlgebra) : A) =
            R.complexLieToAmbient ((1 : ℂ) ⊗ₜ[ℝ] (z : R.lieAlgebra)) := rfl
        have hc := (hcomm z).eq
        rw [← hX, hreal] at hc
        exact sub_eq_zero.mpr hc
      rw [add_lie, LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
        one_mul, mul_one] at hbr
      exact ⟨by simpa only [map_zero, complexRePart_one_tmul_add_I_tmul] using
        congrArg complexRePart hbr,
        by simpa only [map_zero, complexImPart_one_tmul_add_I_tmul] using congrArg complexImPart hbr⟩
    have hX₁ : X₁ ∈ H := by
      rw [← hH.self_normalizing]
      exact (H.mem_normalizer_iff X₁).mpr fun z hz => (hparts ⟨z, hz⟩).1 ▸ H.zero_mem
    have hX₂ : X₂ ∈ H := by
      rw [← hH.self_normalizing]
      exact (H.mem_normalizer_iff X₂).mpr fun z hz => (hparts ⟨z, hz⟩).2 ▸ H.zero_mem
    rw [← hX, map_add, R.complexLieToAmbient_tmul, R.complexLieToAmbient_tmul]
    have hI : Complex.I ⊗ₜ[ℝ] (X₂ : A) = Complex.I • j (X₂ : A) := by
      simp only [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
    rw [hI]
    exact (P.complexLeviCartanDirections T).add_mem (hmem ⟨X₁, hX₁⟩)
      ((P.complexLeviCartanDirections T).smul_mem Complex.I (hmem ⟨X₂, hX₂⟩))

/-- The Cartan directions are spanned over `ℂ` by the self-adjoint directions
for the conjugate extension of the ambient involution. -/
theorem span_fixed_complexLeviCartanDirections {T : LieSubalgebra ℝ (M₀).lieAlgebra}
    (hT : (M₀).IsCompactCartan T) :
    Submodule.span ℂ {x ∈ P.complexLeviCartanDirections T |
      R.dagger.conjBaseChange x = x} = P.complexLeviCartanDirections T := by
  refine le_antisymm (Submodule.span_le.2 fun _ hx => hx.1) (Submodule.span_le.2 ?_)
  rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩)
  · refine Submodule.subset_span ⟨Submodule.subset_span (Or.inl ⟨a, rfl⟩), ?_⟩
    change R.dagger.conjBaseChange ((1 : ℂ) ⊗ₜ[ℝ] (a : A)) = _
    rw [Langlands.Shimura.AlgebraInvolution.conjBaseChange_tmul, star_one]
    change (1 : ℂ) ⊗ₜ[ℝ] R.dagger (a : A) = _
    rw [P.dagger_eq _ a.property]
    rfl
  · let D := Submodule.span ℂ {x ∈ P.complexLeviCartanDirections T |
        R.dagger.conjBaseChange x = x}
    have ht : Complex.I • P.complexLeviCartanInclusion T t ∈ D :=
      Submodule.subset_span ⟨(P.complexLeviCartanDirections T).smul_mem Complex.I
        (Submodule.subset_span (Or.inr ⟨t, rfl⟩)), i_smul_cartanInclusion_fixed P hT t⟩
    change P.complexLeviCartanInclusion T t ∈ D
    simpa only [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] using
      D.smul_mem Complex.I⁻¹ ht

private local instance : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

/-- Every element of the compact Cartan centralizer in the complex Levi is
the exponential of a complex Cartan direction. -/
theorem exists_expUnit_eq_of_mem_complexLeviCartanCentralizer
    {T : LieSubalgebra ℝ (M₀).lieAlgebra} (hR : R.IsConnectedRealPoints)
    (hT : (M₀).IsCompactCartan T) {z : Bˣ} (hz : z ∈ P.complexLeviCartanCentralizer T) :
    ∃ x ∈ P.complexLeviCartanDirections T, expUnit B x = z := by
  let H := P.complexLeviCartanCentralizer T
  let L := lieSubmodule H (P.isClosed_complexLeviCartanCentralizer T)
  let E : IsExpLieAlgebra H L := isExpLieAlgebra_of_isClosed H
    (P.isClosed_complexLeviCartanCentralizer T)
  have hL (x : L) : (x : B) ∈ P.complexLeviCartanDirections T :=
    (P.mem_complexLeviCartanDirections_iff hR hT).mpr x.property
  let f : Multiplicative L →* H :=
    { toFun := fun x => E.expG x.toAdd
      map_one' := E.expG_zero
      map_mul' := fun x y => Subtype.ext (Units.ext (by
        change exp ((x.toAdd : B) + (y.toAdd : B)) =
          exp (x.toAdd : B) * exp (y.toAdd : B)
        exact exp_add_of_commute' (P.commute_of_mem_complexLeviCartanDirections hT.1
          (hL x.toAdd) (hL y.toAdd)))) }
  have hopen : IsOpen (f.range : Set H) := by
    apply f.range.isOpen_of_mem_nhds (g := 1)
    have hN := (E.isOpen_nhdOne.preimage (continuous_val_val H)).mem_nhds
      (show ((↑(1 : H) : Bˣ) : B) ∈ E.nhdOne from E.one_mem_nhdOne)
    refine Filter.mem_of_superset hN fun u hu => ?_
    let X : L := ⟨(expPartialHomeomorph B).symm ((u : Bˣ) : B), E.symm_mem_lie hu⟩
    exact ⟨Multiplicative.ofAdd X, Subtype.ext (Units.ext (E.exp_symm hu))⟩
  let : ConnectedSpace H := P.connectedSpace_complexLeviCartanCentralizer hT
  have hc : IsClopen (f.range : Set H) := ⟨f.range.isClosed_of_isOpen hopen, hopen⟩
  have hu : (⟨z, hz⟩ : H) ∈ connectedComponent (1 : H) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  obtain ⟨x, hx⟩ := hc.connectedComponent_subset f.range.one_mem hu
  exact ⟨x.toAdd, hL x.toAdd, congrArg Subtype.val hx⟩

end Langlands.RealReductive.ParabolicPair
