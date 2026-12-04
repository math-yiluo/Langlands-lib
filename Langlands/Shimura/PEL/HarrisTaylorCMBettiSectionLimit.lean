import Langlands.Shimura.PEL.HarrisTaylorCMBettiCoefficientSectionsSystem
import Langlands.Shimura.PEL.HarrisTaylorCMEllAdicGaloisCohomology
import Langlands.Cohomology.DivisibleSystem.HarrisLatticeLimit
import Langlands.Topology.LocallyConstantAdelicSections

/-! # Compatible finite sections and integral Betti sections

For the coefficient prime `ℓ`, integral Betti-frame sections on the preimage of an open
identify with compatible families of equivariant finite sections on the actual fine
coefficient levels (`cmHarrisBettiSectionLimitEquiv`). The proof uses the adic completeness
of the Harris lattice and local connectedness of the archimedean domain. -/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "R" => HarrisCoefficientIntegers K p
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "Points" => (C.Domain × Gf)
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "eU" => CompactOpenLevel.inverseOppositeEquiv U.obj
local notation "Λ" => harrisLattice ρ p Kf

open Langlands.Cohomology.DivisibleSystem

local notation "ℓ" => harrisCoefficientPrime p
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
local notation "Iℓ" => harrisCoefficientScalarIdeal K p ℓ
local notation "coeff" => (cmHarrisCoefficientDiagram D ρ p U ℓ hℓ).obj
local notation "act" => ρ.harrisAdelic p
local notation "Q(" O "," j ")" => cmHarrisBettiCoefficientProjection D C ρ p U ℓ hℓ O j
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "Up(" O ")" => cmHarrisComplexProjection D C U ⁻¹' (O : Set Sh)
local notation "IL(" O ")" => cmHarrisIntegralBettiLocalSections D C ρ p U (O : Set Sh)
local notation "S(" O ")" => cmHarrisBettiCoefficientSectionSystem D C ρ p U ℓ hℓ O
local notation "L(" O ")" => ModuleCat.sectionsSubmodule (S(O))
local notation "frame(" g ")" => cmHarrisBettiLatticeFrame D ρ p U g

private instance : IsAdicComplete Iℓ Λ := by
  let : NeZero ℓ := ⟨hℓ⟩
  exact isAdicComplete_harrisLattice ℓ ρ Kf (harrisCoefficientPrime_mem p)

/-- The reductions of an integral section, as a compatible family. -/
def cmHarrisBettiSectionToLimit (O : Opens Sh) : IL(O) →ₗ[R] L(O) where
  toFun s := ⟨fun i => cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O i.unop s, fun {_ _} f =>
    cmHarrisBettiCoefficientReduce_latticeReduce D C ρ p U ℓ hℓ O f s⟩
  map_add' s t := Subtype.ext (funext fun j =>
    map_add (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j.unop) s t)
  map_smul' r s := Subtype.ext (funext fun j =>
    map_smul (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j.unop) r s)

private abbrev reductionValue (O : Opens Sh) (t : L(O)) (x : Up(O)) (j : ℕ) : (coeff).obj (op j) :=
  (t.val (op j)).val (Q(O,j) x)

private def completionValue (O : Opens Sh) (t : L(O)) (x : Up(O)) : AdicCompletion Iℓ Λ :=
  ⟨fun j => reductionValue D C ρ p U O t x j, by
    intro i j h
    let f : op j ⟶ op i := (homOfLE h).op
    have e := t.property f
    change (S(O)).map f (t.val (op j)) = t.val (op i) at e
    have e' := congrArg (fun s : (S(O)).obj (op i) => s.val (Q(O,i) x)) e
    change (cmHarrisBettiCoefficientReduce D C ρ p U ℓ hℓ O f (t.val (op j))).val (Q(O,i) x) =
      (t.val (op i)).val (Q(O,i) x) at e'
    rw [cmHarrisBettiCoefficientReduce_apply] at e'
    exact e'⟩

private def relativeValue (O : Opens Sh) (t : L(O)) (x : Up(O)) : Λ :=
  (AdicCompletion.ofLinearEquiv Iℓ Λ).symm (completionValue D C ρ p U O t x)

@[simp] private theorem mk_relativeValue (O : Opens Sh) (t : L(O)) (x : Up(O)) (j : ℕ) :
    (Submodule.Quotient.mk (relativeValue D C ρ p U O t x) : (coeff).obj (op j)) =
      reductionValue D C ρ p U O t x j :=
  congrArg (fun v : AdicCompletion Iℓ Λ => v.val j)
    ((AdicCompletion.ofLinearEquiv Iℓ Λ).apply_symm_apply _)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem lattice_reductions_separate {z w : Λ}
    (h : ∀ j, (Submodule.Quotient.mk z : (coeff).obj (op j)) = Submodule.Quotient.mk w) : z = w :=
  (AdicCompletion.ofLinearEquiv Iℓ Λ).injective (AdicCompletion.ext h)

private theorem relativeValue_equivariant (O : Opens Sh) (t : L(O)) (x y : Up(O))
    (γ : D.rationalInvolution.similitudes) (k : (Kf).subgroup)
    (h₁ : y.val.1 = γ • x.val.1)
    (h₂ : y.val.2 = D.rationalInvolution.finiteAdelicDiagonal γ * x.val.2 * k) :
    relativeValue D C ρ p U O t y = ((harrisLatticeAction ρ p Kf).ρ k⁻¹).asHom.hom
      (relativeValue D C ρ p U O t x) := by
  let a := (eU).symm (k⁻¹)
  have ha : MulOpposite.unop a.val = (k : Gf) := by
    have h := congrArg Subtype.val ((eU).apply_symm_apply (k⁻¹))
    change (MulOpposite.unop a.val)⁻¹ = (k : Gf)⁻¹ at h
    exact inv_injective h
  apply lattice_reductions_separate D ρ p U
  intro j
  have he := cmHarrisBettiCoefficientProjection_equivariant D C ρ p U ℓ hℓ O j x y γ a h₁
    (by simpa only [ha] using h₂)
  have hd := (t.val (op j)).property.2 a (Q(O,j) x)
  rw [← (eU).apply_symm_apply (k⁻¹), ← cmHarrisCoefficientDiagram_action_mk, mk_relativeValue,
    mk_relativeValue]
  change (t.val (op j)).val (Q(O,j) y) = _
  rw [← he]
  exact hd

private def sectionFromLimitFun (O : Opens Sh) (t : L(O)) (x : Up(O)) : B ⊗[K] W :=
  (frame(x.val.2) (relativeValue D C ρ p U O t x)).val

private theorem sectionFromLimitFun_equivariant (O : Opens Sh) (t : L(O)) (x y : Up(O))
    (γ : D.rationalInvolution.similitudes) (k : (Kf).subgroup)
    (h₁ : y.val.1 = γ • x.val.1)
    (h₂ : y.val.2 = D.rationalInvolution.finiteAdelicDiagonal γ * x.val.2 * k) :
    sectionFromLimitFun D C ρ p U O t y =
      act (D.rationalInvolution.finiteAdelicDiagonal γ) (sectionFromLimitFun D C ρ p U O t x) := by
  unfold sectionFromLimitFun
  rw [cmHarrisBettiLatticeFrame_apply, cmHarrisBettiLatticeFrame_apply,
    relativeValue_equivariant D C ρ p U O t x y γ k h₁ h₂]
  change act y.val.2 (act ((k⁻¹ : (Kf).subgroup) : Gf)
    (relativeValue D C ρ p U O t x : B ⊗[K] W)) = _
  rw [h₂, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
    ← LinearEquiv.mul_apply (act k), ← map_mul]
  simp

/-- Evaluation of integral Betti sections takes values in the transported lattice. -/
def cmHarrisIntegralBettiEvaluation (O : Opens Sh) (x : Up(O)) :
    IL(O) →ₗ[R] cmHarrisBettiLattice D ρ p U x.val.2 where
  toFun s := cmHarrisIntegralBettiLocalValue D C ρ p U O s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [LocallyConnectedSpace C.Domain]

private theorem sectionFromLimitFun_locallyConstant (O : Opens Sh) (t : L(O)) :
    IsLocallyConstant (sectionFromLimitFun D C ρ p U O t) := by
  apply Langlands.Topology.isLocallyConstant_of_separatingReductions (Kf).openSubgroup
    (cmHarrisComplexProjection D C U) (continuous_cmHarrisComplexProjection D C U)
    O.isOpen (r := fun j x => reductionValue D C ρ p U O t x j)
  · intro x y he ⟨k, hk⟩
    simpa only [map_one, one_mul, LinearEquiv.coe_one, id_eq] using
      sectionFromLimitFun_equivariant D C ρ p U O t x y 1 k (by simpa using he.symm) (by simpa using hk)
  · intro j
    exact (t.val (op j)).property.1.comp_continuous
      (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U ℓ hℓ O j).continuous
  · intro x y hxy hred
    have hv : relativeValue D C ρ p U O t x = relativeValue D C ρ p U O t y :=
      lattice_reductions_separate D ρ p U fun j =>
        (mk_relativeValue D C ρ p U O t x j).trans
          ((hred j).trans (mk_relativeValue D C ρ p U O t y j).symm)
    simp only [sectionFromLimitFun, cmHarrisBettiLatticeFrame_apply, hxy, hv]

private def sectionFromLimit (O : Opens Sh) (t : L(O)) : IL(O) := by
  refine ⟨sectionFromLimitFun D C ρ p U O t, ⟨⟨sectionFromLimitFun_locallyConstant D C ρ p U O t,
    ?_⟩, ?_⟩⟩
  · intro x y γ k hk h₁ h₂
    exact sectionFromLimitFun_equivariant D C ρ p U O t x y γ ⟨k, hk⟩ h₁ h₂
  · intro x _
    exact (frame(x.val.2) (relativeValue D C ρ p U O t x)).property

/-- On every open, integral Betti sections identify linearly with compatible finite
coefficient sections. Evaluation uses the actual reductions of the transported lattice. -/
def cmHarrisBettiSectionLimitEquiv (O : Opens Sh) : IL(O) ≃ₗ[R] L(O) := by
  apply LinearEquiv.ofBijective (cmHarrisBettiSectionToLimit D C ρ p U O)
  constructor
  · intro s s' h
    apply Subtype.ext
    funext x
    let v := cmHarrisIntegralBettiRelativeValue D C ρ p U (O : Set Sh) s x
    let v' := cmHarrisIntegralBettiRelativeValue D C ρ p U (O : Set Sh) s' x
    have he : v = v' := by
      apply lattice_reductions_separate D ρ p U
      intro j
      have hj := congrArg (fun t : L(O) => reductionValue D C ρ p U O t x j) h
      change (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j s).val (Q(O,j) x) =
        (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j s').val (Q(O,j) x) at hj
      rw [cmHarrisBettiLatticeReduce_apply, cmHarrisBettiLatticeReduce_apply] at hj
      exact hj
    have hs (s'' : IL(O)) : (frame(x.val.2)
        (cmHarrisIntegralBettiRelativeValue D C ρ p U (O : Set Sh) s'' x)).val = s''.1 x := by
      unfold cmHarrisIntegralBettiRelativeValue
      rw [LinearEquiv.apply_symm_apply]
      rfl
    exact (hs s).symm.trans ((congrArg (fun w : Λ => (frame(x.val.2) w).val) he).trans (hs s'))
  · intro t
    refine ⟨sectionFromLimit D C ρ p U O t, ?_⟩
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ :=
      (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U ℓ hℓ O j.unop).surjective y
    change (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j.unop
      (sectionFromLimit D C ρ p U O t)).val (Q(O,j.unop) x) = _
    rw [cmHarrisBettiLatticeReduce_apply]
    change Submodule.Quotient.mk ((frame(x.val.2)).symm (frame(x.val.2)
      (relativeValue D C ρ p U O t x))) = _
    rw [LinearEquiv.symm_apply_apply, mk_relativeValue]

/-- When evaluating at one compatible lift trivializes every finite coefficient module,
integral evaluation identifies the sections with the transported lattice. -/
theorem cmHarrisIntegralBettiEvaluation_bijective_of_finite (O : Opens Sh) (x : Up(O))
    (hfinite : ∀ j : ℕᵒᵖ, Function.Bijective
      fun s : (S(O)).obj j => s.val (Q(O,j.unop) x)) :
    Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x) := by
  constructor
  · intro s t h
    apply (cmHarrisBettiSectionLimitEquiv D C ρ p U O).injective
    apply Subtype.ext
    funext j
    apply (hfinite j).1
    change (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j.unop s).val (Q(O,j.unop) x) =
      (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ O j.unop t).val (Q(O,j.unop) x)
    rw [cmHarrisBettiLatticeReduce_apply, cmHarrisBettiLatticeReduce_apply]
    exact congrArg (fun z => Submodule.Quotient.mk ((frame(x.val.2)).symm z)) h
  · intro v
    let w := (frame(x.val.2)).symm v
    let t (j : ℕᵒᵖ) : (S(O)).obj j :=
      Classical.choose ((hfinite j).2 (Submodule.Quotient.mk w))
    have ht (j : ℕᵒᵖ) : (t j).val (Q(O,j.unop) x) = Submodule.Quotient.mk w :=
      Classical.choose_spec ((hfinite j).2 (Submodule.Quotient.mk w))
    have hcompat {i j : ℕᵒᵖ} (f : i ⟶ j) : (S(O)).map f (t i) = t j := by
      apply (hfinite j).1
      change (cmHarrisBettiCoefficientReduce D C ρ p U ℓ hℓ O f (t i)).val (Q(O,j.unop) x) =
        (t j).val (Q(O,j.unop) x)
      rw [cmHarrisBettiCoefficientReduce_apply, ht, ht]
      exact cmHarrisCoefficientDiagram_transition_mk D ρ p U ℓ hℓ f w
    let T : L(O) := ⟨t, fun f => hcompat f⟩
    refine ⟨sectionFromLimit D C ρ p U O T, ?_⟩
    have hv : relativeValue D C ρ p U O T x = w := by
      apply lattice_reductions_separate D ρ p U
      intro j
      rw [mk_relativeValue]
      exact ht (op j)
    change frame(x.val.2) (relativeValue D C ρ p U O T x) = v
    rw [hv, LinearEquiv.apply_symm_apply]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
