import Langlands.AbelianScheme.ArtinianHodgeSignedFunctions
import Langlands.AbelianScheme.RationalBaseChange
import Langlands.Algebra.ArtinianComplexResidue
import Langlands.Algebra.SplitCycleBaseChange
import Langlands.AlgebraicGeometry.AffineCechFunctionBaseChange
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarStructure

/-! # Freeness of first function cohomology over an Artinian abelian scheme -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1300000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.Algebra
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (fibreMap)

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀]

local notation "k" => IsLocalRing.ResidueField R

private abbrev residueAbelian := (baseChange (fibreMap (R := CommRingCat.of R) k)).obj B

omit [IsArtinianRing R] [Algebra ℚ R] in
private lemma fibre_inversion_fst : ι[(residueAbelian B).X].left ≫ fibreProjection B.X.hom k =
    fibreProjection B.X.hom k ≫ ι[B.X].left := by
  let b := fibreMap (R := CommRingCat.of R) k
  have eq : (baseChange b).map (-(𝟙 B)) = -(𝟙 (residueAbelian B)) := by
    rw [Functor.map_neg]
    exact congrArg Neg.neg ((baseChange b).map_id B)
  change hom (-(𝟙 (residueAbelian B))) ≫ fibreProjection B.X.hom k =
    fibreProjection B.X.hom k ≫ hom (-(𝟙 B))
  rw [← eq]
  change ((Over.pullback b).map (groupHom (-(𝟙 B))).hom.hom).left ≫ pullback.fst B.X.hom b = _
  exact pullback.lift_fst _ _ _

variable (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)

private abbrev residueCover := fibreAffineCover B.X.hom k U

omit [Finite U.I₀] [IsArtinianRing R] [Algebra ℚ R] in
include hβ in
private lemma residueCover_le_inversion (i : U.I₀) : coverOpens (residueCover B U) i ≤
    ι[(residueAbelian B).X].left ⁻¹ᵁ coverOpens (residueCover B U) (β i) :=
  fibreCover_le_preimage B.X.hom k U ι[B.X].left ι[(residueAbelian B).X].left
    (fibre_inversion_fst B) β hβ i

include hInv in
private def residueSignEquiv (s : R) (hs : s * s = 1) (p : ℕ) :
    k ⊗[R] signedFunctions B U β hβ s p ≃ₗ[k]
    signedFunctions (residueAbelian B) (residueCover B U) β (residueCover_le_inversion B U β hβ)
      (algebraMap R k s) p :=
  involutionPartBaseChange (K := k) _ (functionInversion_involutive B U β hβ hInv p)
    (functionInversion (residueAbelian B) (residueCover B U) β (residueCover_le_inversion B U β hβ) p)
    (functionInversion_involutive (residueAbelian B) (residueCover B U) β
      (residueCover_le_inversion B U β hβ) hInv p) (fibreFunctionCochainEquiv B.X.hom k U p)
    (fibreFunctionCochainEquiv_pullFunctions B.X.hom k U ι[B.X].left (Over.w ι[B.X])
      ι[(residueAbelian B).X].left (Over.w ι[(residueAbelian B).X]) (fibre_inversion_fst B) β hβ p)
    s (half R) hs (half_add_half R)

omit [IsArtinianRing R] in
private lemma residueSignEquiv_d (s : R) (hs : s * s = 1) (p : ℕ)
    (x : k ⊗[R] signedFunctions B U β hβ s p) :
    residueSignEquiv B U β hβ hInv s hs (p + 1) ((signedFunctionD B U β hβ s p).baseChange k x) =
      signedFunctionD (residueAbelian B) (residueCover B U) β (residueCover_le_inversion B U β hβ)
        (algebraMap R k s) p (residueSignEquiv B U β hβ hInv s hs p x) := by
  apply Subtype.ext
  unfold residueSignEquiv
  rw [involutionPartBaseChange_val, involutionPartMap_val, involutionPartBaseChange_val]
  refine .trans ?_ (fibreFunctionCochainEquiv_cechD B.X.hom k U p
    ((signedFunctions B U β hβ s p).subtype.baseChange k x))
  congr 1
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  rfl

omit [IsArtinianRing R] in
include hInv in
private lemma exact_residueSign (s : R) (hs : s * s = 1) (p : ℕ)
    (h : Function.Exact
      (signedFunctionD (residueAbelian B) (residueCover B U) β (residueCover_le_inversion B U β hβ)
        (algebraMap R k s) p)
      (signedFunctionD (residueAbelian B) (residueCover B U) β (residueCover_le_inversion B U β hβ)
        (algebraMap R k s) (p + 1))) :
    Function.Exact ((signedFunctionD B U β hβ s p).baseChange k)
      ((signedFunctionD B U β hβ s (p + 1)).baseChange k) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h (residueSignEquiv B U β hβ hInv s hs (p + 1) x)).mp (by
      rw [← residueSignEquiv_d, hx, map_zero])
    refine ⟨(residueSignEquiv B U β hβ hInv s hs p).symm y,
      (residueSignEquiv B U β hβ hInv s hs (p + 1)).injective ?_⟩
    rw [residueSignEquiv_d, LinearEquiv.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, signedFunctionD_comp,
      LinearMap.baseChange_zero]
    rfl

omit [IsLocalRing R] [IsArtinianRing R] in
include hInv in
private lemma signedFunctions_flat (s : R) (hs : s * s = 1) (p : ℕ) :
    Module.Flat R (signedFunctions B U β hβ s p) := by
  have := functionCochain_flat B U p
  exact involutionPart_flat _ (functionInversion_involutive B U β hβ hInv p)
    s (half R) hs (half_add_half R)

include hInv in
/-- The positive sign subcomplex is exact in degree one over the Artinian base. -/
theorem signedFunction_even_exact_artinian :
    Function.Exact (signedFunctionD B U β hβ 1 0) (signedFunctionD B U β hβ 1 1) := by
  have (p : ℕ) : Module.Flat R (signedFunctions B U β hβ 1 p) :=
    signedFunctions_flat B U β hβ hInv 1 (one_mul 1) p
  refine exact_of_residue_exact _ _ (signedFunctionD_comp B U β hβ 1 0)
    (exact_residueSign B U β hβ hInv 1 (one_mul 1) 0 ?_)
  rw [map_one]
  exact signedFunction_even_exact_one (residueAbelian B) (residueCover B U)
    β (residueCover_le_inversion B U β hβ) hInv

include hβ hInv in
/-- Every first function cohomology class has an odd function cocycle representative. -/
lemma exists_odd_function_cocycle (z : structureH1 B.X.hom U) :
    ∃ x : structureCocycles B.X.hom U,
      functionInversion B U β hβ 1 x.val = -x.val ∧ (structureBoundaries B.X.hom U).mkQ x = z := by
  let p := structureBoundaries B.X.hom U
  obtain ⟨x, rfl⟩ := p.mkQ_surjective z
  let xm := functionSignProjector B U β hβ hInv (-1) (by simp) 1 x.val
  let xp := functionSignProjector B U β hβ hInv 1 (one_mul 1) 1 x.val
  have hm : cechD U (functions B.X.hom) 1 xm.val = 0 := by
    change (signedFunctionD B U β hβ (-1) 1 (functionSignProjector B U β hβ hInv (-1)
      (by simp) 1 x.val)).val = 0
    rw [functionSignProjector_comm, x.property, map_zero]
    rfl
  have hp : signedFunctionD B U β hβ 1 1 xp = 0 := by
    apply Subtype.ext
    change (signedFunctionD B U β hβ 1 1 (functionSignProjector B U β hβ hInv 1
      (one_mul 1) 1 x.val)).val = 0
    rw [functionSignProjector_comm, x.property, map_zero]
    rfl
  obtain ⟨y, hy⟩ := (signedFunction_even_exact_artinian B U β hβ hInv xp).mp hp
  have hy' : cechD U (functions B.X.hom) 0 y.val = xp.val := congrArg Subtype.val hy
  let w : structureCocycles B.X.hom U := ⟨xm.val, hm⟩
  have hx' : w + structureBoundaryMap B.X.hom U y.val = x := by
    apply Subtype.ext
    change xm.val + cechD U (functions B.X.hom) 0 y.val = x.val
    rw [hy']
    change half R • (x.val + (-1 : R) • functionInversion B U β hβ 1 x.val) +
      half R • (x.val + (1 : R) • functionInversion B U β hβ 1 x.val) = x.val
    rw [one_smul, neg_one_smul, smul_add, smul_add, smul_neg]
    calc
      _ = half R • x.val + half R • x.val := by abel
      _ = x.val := half_smul_add_half_smul (R := R) x.val
  refine ⟨w, ?_, ?_⟩
  · simpa only [neg_one_smul] using mem_involutionPart.mp xm.property
  · change p.mkQ w = p.mkQ x
    have h0 : p.mkQ (structureBoundaryMap B.X.hom U y.val) = 0 :=
      (Submodule.Quotient.mk_eq_zero p).mpr ⟨y.val, rfl⟩
    rw [← hx', map_add, h0, add_zero]

private abbrev signedFunctionBoundary (s : R) :=
  (signedFunctionD B U β hβ s 0).codRestrict (signedFunctionD B U β hβ s 1).ker
    (fun x => LinearMap.congr_fun (signedFunctionD_comp B U β hβ s 0) x)

private abbrev signedFunctionH1 (s : R) : Type u :=
  @HasQuotient.Quotient _ _
    (Submodule.hasQuotient (R := R) (M := ((signedFunctionD B U β hβ s 1).ker : Type u)))
    (signedFunctionBoundary B U β hβ s).range

include hβ hInv in
private def oddFunctionH1Equiv :
    signedFunctionH1 B U β hβ (-1) ≃ₗ[R] structureH1 B.X.hom U := by
  let d₁ := signedFunctionD B U β hβ (-1) 1
  let j := signedFunctionBoundary B U β hβ (-1)
  let Z := structureCocycles B.X.hom U
  let I : d₁.ker →ₗ[R] Z := ((signedFunctions B U β hβ (-1) 1).subtype.comp d₁.ker.subtype).codRestrict Z
    (fun z => congrArg Subtype.val z.property)
  let p := structureBoundaries B.X.hom U
  let c : d₁.ker →ₗ[R] structureH1 B.X.hom U := p.mkQ.comp I
  have hker : j.range = c.ker := by
    ext x
    change (∃ y, j y = x) ↔ p.mkQ (I x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · intro hx
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
      have hy' : cechD U (functions B.X.hom) 0 y = x.val.val := congrArg Subtype.val hy
      refine ⟨functionSignProjector B U β hβ hInv (-1) (by simp) 0 y,
        Subtype.ext (Subtype.ext ?_)⟩
      change (signedFunctionD B U β hβ (-1) 0
        (functionSignProjector B U β hβ hInv (-1) (by simp) 0 y)).val = x.val.val
      rw [functionSignProjector_comm, hy']
      exact congrArg Subtype.val (functionSignProjector_on_part B U β hβ hInv (-1) (by simp) 1 x.val)
  have hc : Function.Surjective c := by
    intro z
    obtain ⟨x, hx, hclass⟩ := exists_odd_function_cocycle B U β hβ hInv z
    have hx' : x.val ∈ signedFunctions B U β hβ (-1) 1 :=
      mem_involutionPart.mpr (by simpa only [neg_one_smul] using hx)
    let w : d₁.ker := ⟨⟨x.val, hx'⟩, Subtype.ext x.property⟩
    exact ⟨w, hclass⟩
  let e := LinearMap.quotKerEquivOfSurjective (R := R) (M := ↥d₁.ker)
    (M₂ := structureH1 B.X.hom U) c hc
  exact (Submodule.quotEquivOfEq _ _ hker).trans e

omit [IsArtinianRing R] in
include hβ hInv in
private lemma oddFunctionD_residue_exact :
    Function.Exact ((signedFunctionD B U β hβ (-1) 1).baseChange k)
      ((signedFunctionD B U β hβ (-1) 2).baseChange k) := by
  refine exact_residueSign B U β hβ hInv (-1) (by simp) 1 ?_
  rw [map_neg, map_one]
  exact signedFunction_odd_exact_two (residueAbelian B) (residueCover B U)
    β (residueCover_le_inversion B U β hβ) hInv

include hβ hInv in
/-- When using an inversion-compatible cover, the function cohomology is free
by the negative sign complex of the residue fibre. -/
theorem structureH1_free_of_inversion_cover : Module.Free R (structureH1 B.X.hom U) := by
  have (p : ℕ) : Module.Flat R (signedFunctions B U β hβ (-1) p) :=
    signedFunctions_flat B U β hβ hInv (-1) (by simp) p
  let d₀ := signedFunctionD B U β hβ (-1) 0
  let d₁ := signedFunctionD B U β hβ (-1) 1
  let d₂ := signedFunctionD B U β hβ (-1) 2
  have hx : Function.Injective (d₀.baseChange k) := by
    let e := residueSignEquiv B U β hβ hInv (-1) (by simp) 0
    intro x y hxy
    apply e.injective
    have h : Function.Injective (signedFunctionD (residueAbelian B) (residueCover B U) β
        (residueCover_le_inversion B U β hβ) (algebraMap R k (-1)) 0) := by
      rw [map_neg, map_one]
      exact signedFunctionD_neg_zero_injective (residueAbelian B)
        (residueCover B U) β (residueCover_le_inversion B U β hβ)
    apply h
    rw [← residueSignEquiv_d, ← residueSignEquiv_d]
    exact congrArg (residueSignEquiv B U β hβ hInv (-1) (by simp) 1) hxy
  have := free_h1_of_residue d₀ d₁ d₂ (signedFunctionD_comp B U β hβ (-1) 0)
    (signedFunctionD_comp B U β hβ (-1) 1) hx (oddFunctionD_residue_exact B U β hβ hInv)
  exact Module.Free.of_equiv (oddFunctionH1Equiv B U β hβ hInv)

/-- The function term of the Hodge sequence on every supplied finite affine cover is free. -/
theorem structureH1_free_artinian : Module.Free R (structureH1 B.X.hom U) := by
  let V := inversionCover B U
  let β := swapChart U ι[B.X].left
  have := structureH1_free_of_inversion_cover B V β
    (doubledCover_le_preimage U ι[B.X].left (inversion_left_sq B))
    (swapChart_swapChart U ι[B.X].left)
  exact Module.Free.of_equiv ((structureH1Equiv B.X.hom V).trans (structureH1Equiv B.X.hom U).symm)

include hβ hInv in
private def structureH1ResidueEquivOnInversionCover :
    k ⊗[R] structureH1 B.X.hom U ≃ₗ[k] structureH1 (residueAbelian B).X.hom (residueCover B U) := by
  let : Algebra ℚ k := ((algebraMap R k).comp (algebraMap ℚ R)).toAlgebra
  let d := signedFunctionD B U β hβ (-1)
  have (p : ℕ) : Module.Flat R (signedFunctions B U β hβ (-1) p) :=
    signedFunctions_flat B U β hβ hInv (-1) (by simp) p
  let h01 : (d 1).comp (d 0) = 0 := signedFunctionD_comp B U β hβ (-1) 0
  let h12 : (d 2).comp (d 1) = 0 := signedFunctionD_comp B U β hβ (-1) 1
  have hsplit := exists_rangeRetraction_of_residue_exact (d 1) (d 2) h12
    (oddFunctionD_residue_exact B U β hβ hInv)
  let r := hsplit.choose
  have hr := hsplit.choose_spec
  let s := algebraMap R k (-1 : R)
  let B' := residueAbelian B
  let U' := residueCover B U
  let hβ' := residueCover_le_inversion B U β hβ
  let m := signedFunctionD B' U' β hβ' s
  let h01' : (m 1).comp (m 0) = 0 := signedFunctionD_comp B' U' β hβ' s 0
  have h01K : ((d 1).baseChange k).comp ((d 0).baseChange k) = 0 := by
    rw [← LinearMap.baseChange_comp, h01, LinearMap.baseChange_zero]
  let e := residueSignEquiv B U β hβ hInv (-1) (by simp)
  have he (p : ℕ) : (e (p + 1)).toLinearMap.comp ((d p).baseChange k) =
      (m p).comp (e p).toLinearMap := LinearMap.ext fun x =>
    residueSignEquiv_d B U β hβ hInv (-1) (by simp) p x
  let e₀ := (oddFunctionH1Equiv B U β hβ hInv).symm.baseChange R k _ _
  let e₁ := splitCohomologyBaseChange k (d 1) r hr (d 0) h01
  let e₂ := cohomologyEquivOfIsos ((d 1).baseChange k) ((d 0).baseChange k) h01K
    (m 0) (m 1) h01' (e 0) (e 1) (e 2) (he 0) (he 1)
  let signEquiv (t : k) (ht : t = -1) :
      signedFunctionH1 B' U' β hβ' t ≃ₗ[k] signedFunctionH1 B' U' β hβ' (-1) := by
    subst t
    exact LinearEquiv.refl _ _
  let e₃ := signEquiv s (by simp [s])
  exact e₀.trans (e₁.trans (e₂.trans (e₃.trans (oddFunctionH1Equiv B' U' β hβ' hInv))))

/-- Extending the structure cohomology to the residue field gives the
degree-one structure cohomology of the actual residue abelian scheme. -/
def structureH1ResidueEquiv
    (W : Scheme.AffineOpenCover.{u} (residueAbelian B).X.left) [Finite W.I₀] :
    k ⊗[R] structureH1 B.X.hom U ≃ₗ[k] structureH1 (residueAbelian B).X.hom W := by
  let V := inversionCover B U
  let δ := swapChart U ι[B.X].left
  let e := (structureH1Equiv B.X.hom U).trans (structureH1Equiv B.X.hom V).symm
  let d := structureH1ResidueEquivOnInversionCover B V δ
    (doubledCover_le_preimage U ι[B.X].left (inversion_left_sq B))
    (swapChart_swapChart U ι[B.X].left)
  let w := (structureH1Equiv (residueAbelian B).X.hom (residueCover B V)).trans
    (structureH1Equiv (residueAbelian B).X.hom W).symm
  exact (e.baseChange R k _ _).trans (d.trans w)

private abbrev oddCycleToStructure
    (z : (signedFunctionD B U β hβ (-1) 1).ker) : structureCocycles B.X.hom U :=
  ⟨z.val.val, congrArg Subtype.val z.property⟩

include hβ hInv in
private lemma oddFunctionH1Equiv_class (z : (signedFunctionD B U β hβ (-1) 1).ker) :
    oddFunctionH1Equiv B U β hβ hInv
      (Submodule.Quotient.mk z : signedFunctionH1 B U β hβ (-1)) =
        (structureBoundaries B.X.hom U).mkQ (oddCycleToStructure B U β hβ z) := by
  simp only [oddFunctionH1Equiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

include hβ hInv in
private lemma oddCycleToStructure_class_surjective : Function.Surjective
    (fun z : (signedFunctionD B U β hβ (-1) 1).ker =>
      (structureBoundaries B.X.hom U).mkQ (oddCycleToStructure B U β hβ z)) := by
  intro u
  obtain ⟨x, hx, hu⟩ := exists_odd_function_cocycle B U β hβ hInv u
  have hneg : x.val ∈ signedFunctions B U β hβ (-1) 1 :=
    mem_involutionPart.mpr (by simpa only [neg_one_smul] using hx)
  let z : (signedFunctionD B U β hβ (-1) 1).ker := ⟨⟨x.val, hneg⟩, Subtype.ext x.property⟩
  exact ⟨z, hu⟩

section Scalar

variable (T : Type u) [CommRing T] [Algebra R T]

private abbrev scalarAbelian := (baseChange (scalarBaseMap (R := R) T)).obj B
private abbrev scalarCover := scalarAffineCover B.X.hom T U

omit [IsArtinianRing R] [IsLocalRing R] [Algebra ℚ R] in
private lemma scalar_inversion_fst : ι[(scalarAbelian B T).X].left ≫ scalarProjection B.X.hom T =
    scalarProjection B.X.hom T ≫ ι[B.X].left := by
  let b := scalarBaseMap (R := R) T
  have eq : (baseChange b).map (-(𝟙 B)) = -(𝟙 (scalarAbelian B T)) := by
    rw [Functor.map_neg]
    exact congrArg Neg.neg ((baseChange b).map_id B)
  change hom (-(𝟙 (scalarAbelian B T))) ≫ scalarProjection B.X.hom T =
    scalarProjection B.X.hom T ≫ hom (-(𝟙 B))
  rw [← eq]
  change ((Over.pullback b).map (groupHom (-(𝟙 B))).hom.hom).left ≫ pullback.fst B.X.hom b = _
  exact pullback.lift_fst _ _ _

omit [Finite U.I₀] [IsArtinianRing R] [IsLocalRing R] [Algebra ℚ R] in
include hβ in
private lemma scalarCover_le_inversion (i : U.I₀) : coverOpens (scalarCover B U T) i ≤
    ι[(scalarAbelian B T).X].left ⁻¹ᵁ coverOpens (scalarCover B U T) (β i) :=
  scalarCover_le_preimage B.X.hom T U ι[B.X].left ι[(scalarAbelian B T).X].left
    (scalar_inversion_fst B T) β hβ i

include hInv in
private def scalarSignEquiv (s : R) (hs : s * s = 1) (t : T) (ht : algebraMap R T s = t) (p : ℕ) :
    T ⊗[R] signedFunctions B U β hβ s p ≃ₗ[T]
      signedFunctions (scalarAbelian B T) (scalarCover B U T) β (scalarCover_le_inversion B U β hβ T) t p := by
  subst t
  exact involutionPartBaseChange (K := T) _ (functionInversion_involutive B U β hβ hInv p)
    (functionInversion (scalarAbelian B T) (scalarCover B U T) β (scalarCover_le_inversion B U β hβ T) p)
    (functionInversion_involutive (scalarAbelian B T) (scalarCover B U T) β
      (scalarCover_le_inversion B U β hβ T) hInv p) (scalarFunctionCochainEquiv B.X.hom T U p)
    (scalarFunctionCochainEquiv_pullFunctions B.X.hom T U ι[B.X].left (Over.w ι[B.X])
      ι[(scalarAbelian B T).X].left (Over.w ι[(scalarAbelian B T).X]) (scalar_inversion_fst B T) β hβ p)
    s (half R) hs (half_add_half R)

omit [IsLocalRing R] [IsArtinianRing R] in
include hInv in
private lemma scalarSignEquiv_val (s : R) (hs : s * s = 1) (t : T) (ht : algebraMap R T s = t) (p : ℕ)
    (z : T ⊗[R] signedFunctions B U β hβ s p) :
    (scalarSignEquiv B U β hβ hInv T s hs t ht p z).val =
      scalarFunctionCochainEquiv B.X.hom T U p ((signedFunctions B U β hβ s p).subtype.baseChange T z) := by
  subst t
  apply involutionPartBaseChange_val
  · exact scalarFunctionCochainEquiv_pullFunctions B.X.hom T U ι[B.X].left (Over.w ι[B.X])
      ι[(scalarAbelian B T).X].left (Over.w ι[(scalarAbelian B T).X]) (scalar_inversion_fst B T) β hβ p
  · exact half_add_half R

omit [IsLocalRing R] [IsArtinianRing R] in
include hInv in
private lemma scalarSignEquiv_d (s : R) (hs : s * s = 1) (t : T) (ht : algebraMap R T s = t) (p : ℕ)
    (z : T ⊗[R] signedFunctions B U β hβ s p) :
    scalarSignEquiv B U β hβ hInv T s hs t ht (p + 1) ((signedFunctionD B U β hβ s p).baseChange T z) =
      signedFunctionD (scalarAbelian B T) (scalarCover B U T) β (scalarCover_le_inversion B U β hβ T) t p
        (scalarSignEquiv B U β hβ hInv T s hs t ht p z) := by
  apply Subtype.ext
  rw [scalarSignEquiv_val, involutionPartMap_val, scalarSignEquiv_val]
  refine .trans ?_ (scalarFunctionCochainEquiv_cechD B.X.hom T U p
    ((signedFunctions B U β hβ s p).subtype.baseChange T z))
  congr 1
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  rfl

variable [IsLocalRing T] [IsArtinianRing T]

omit [IsLocalRing T] [IsArtinianRing T] in
include hβ hInv in
private lemma scalarStructureH1_ext_on_odd
    {P Q : T ⊗[R] structureH1 B.X.hom U →ₗ[T]
      structureH1 (scalarAbelian B T).X.hom (scalarCover B U T)}
    (he : ∀ (t : T) (z : (signedFunctionD B U β hβ (-1) 1).ker),
      P (t ⊗ₜ[R] (structureBoundaries B.X.hom U).mkQ (oddCycleToStructure B U β hβ z)) =
      Q (t ⊗ₜ[R] (structureBoundaries B.X.hom U).mkQ (oddCycleToStructure B U β hβ z))) : P = Q := by
  let V := structureH1 (scalarAbelian B T).X.hom (scalarCover B U T)
  let : Module R V := Module.restrictScalars R T _
  let : IsScalarTower R T V := IsScalarTower.restrictScalars R T _
  apply TensorProduct.AlgebraTensorModule.ext
  intro t u
  obtain ⟨z, heq⟩ := oddCycleToStructure_class_surjective B U β hβ hInv u
  simpa only [heq] using he t z

set_option maxHeartbeats 2600000 in
include hβ hInv in
private def structureH1ScalarComparison :
    {E : T ⊗[R] structureH1 B.X.hom U ≃ₗ[T] structureH1 (scalarAbelian B T).X.hom (scalarCover B U T) //
      E.toLinearMap = scalarStructureH1Map B.X.hom T U} := by
  let : Algebra ℚ T := ((algebraMap R T).comp (algebraMap ℚ R)).toAlgebra
  let d := signedFunctionD B U β hβ (-1)
  let B' := scalarAbelian B T
  let U' := scalarCover B U T
  let hβ' := scalarCover_le_inversion B U β hβ T
  let m := signedFunctionD B' U' β hβ' (-1)
  have (p : ℕ) : Module.Flat R (signedFunctions B U β hβ (-1) p) :=
    signedFunctions_flat B U β hβ hInv (-1) (by simp) p
  let h01 : (d 1).comp (d 0) = 0 := signedFunctionD_comp B U β hβ (-1) 0
  let h12 : (d 2).comp (d 1) = 0 := signedFunctionD_comp B U β hβ (-1) 1
  obtain hsplit := exists_rangeRetraction_of_residue_exact (d 1) (d 2) h12
    (oddFunctionD_residue_exact B U β hβ hInv)
  let r := hsplit.choose
  have hr := hsplit.choose_spec
  let h01' : (m 1).comp (m 0) = 0 := signedFunctionD_comp B' U' β hβ' (-1) 0
  have h01T : ((d 1).baseChange T).comp ((d 0).baseChange T) = 0 := by
    rw [← LinearMap.baseChange_comp, h01, LinearMap.baseChange_zero]
  let e := scalarSignEquiv B U β hβ hInv T (-1) (by simp) (-1) (by simp)
  have he (p : ℕ) : (e (p + 1)).toLinearMap.comp ((d p).baseChange T) =
      (m p).comp (e p).toLinearMap := LinearMap.ext fun x =>
    scalarSignEquiv_d B U β hβ hInv T (-1) (by simp) (-1) (by simp) p x
  let E₀ := oddFunctionH1Equiv B U β hβ hInv
  let E₁ := splitCohomologyBaseChange T (d 1) r hr (d 0) h01
  let E₂ := cohomologyEquivOfIsos ((d 1).baseChange T) ((d 0).baseChange T) h01T
    (m 0) (m 1) h01' (e 0) (e 1) (e 2) (he 0) (he 1)
  let E₃ := oddFunctionH1Equiv B' U' β hβ' hInv
  let E := (E₀.symm.baseChange R T _ _).trans (E₁.trans (E₂.trans E₃))
  refine ⟨E, ?_⟩
  apply (scalarStructureH1_ext_on_odd (B := B) (U := U) (T := T)
    (β := β) (hβ := hβ) (hInv := hInv))
  intro t z
  let x := splitCyclesBaseChange T (d 1) r hr (t ⊗ₜ[R] z)
  have hm : m 1 (e 1 x.val) = 0 := by
    have hx : (d 1).baseChange T x.val = 0 := x.property
    have h := LinearMap.congr_fun (he 1) x.val
    change e 2 ((d 1).baseChange T x.val) = m 1 (e 1 x.val) at h
    rw [hx, map_zero] at h
    exact h.symm
  let y : (m 1).ker := ⟨e 1 x.val, hm⟩
  have hval : y.val.val = t • scalarPullFunctions B.X.hom T U 1 z.val.val := by
    change (e 1 (splitCyclesBaseChange T (d 1) r hr (t ⊗ₜ[R] z)).val).val = _
    rw [splitCyclesBaseChange_tmul]
    change (scalarSignEquiv B U β hβ hInv T (-1) (by simp) (-1) (by simp) 1
      (t ⊗ₜ[R] z.val)).val = _
    rw [scalarSignEquiv_val, LinearMap.baseChange_tmul, scalarFunctionCochainEquiv_tmul]
    rfl
  have hz : E₀ (Submodule.Quotient.mk z) =
      (structureBoundaries B.X.hom U).mkQ (oddCycleToStructure B U β hβ z) :=
    oddFunctionH1Equiv_class B U β hβ hInv z
  rw [← hz]
  change E₃ (E₂ (E₁ ((E₀.symm.baseChange R T _ _) (t ⊗ₜ[R] E₀ (Submodule.Quotient.mk z))))) = _
  rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  have e₁ := splitCohomologyBaseChange_tmul_class T (d 1) r hr (d 0) h01 t z
  have e₂ := cohomologyEquivOfIsos_class ((d 1).baseChange T) ((d 0).baseChange T) h01T
    (m 0) (m 1) h01' (e 0) (e 1) (e 2) (he 0) (he 1) x y rfl
  calc
    _ = E₃ (Submodule.Quotient.mk y) := (congrArg (fun w => E₃ (E₂ w)) e₁).trans (congrArg E₃ e₂)
    _ = _ := by
      change oddFunctionH1Equiv B' U' β hβ' hInv (Submodule.Quotient.mk y) =
        scalarStructureH1Map B.X.hom T U
          (t ⊗ₜ[R] oddFunctionH1Equiv B U β hβ hInv (Submodule.Quotient.mk z))
      rw [scalarStructureH1Map_tmul, oddFunctionH1Equiv_class, oddFunctionH1Equiv_class,
        scalarPullStructureH1_class, ← map_smul]
      apply congrArg ((structureBoundaries B'.X.hom U').mkQ)
      exact Subtype.ext hval

include hβ hInv in
/-- On an inversion-compatible cover, the actual degree-one function
cohomology map commutes with scalar extension to an Artinian local algebra. -/
def structureH1ScalarEquivOnInversionCover :
    T ⊗[R] structureH1 B.X.hom U ≃ₗ[T] structureH1 (scalarAbelian B T).X.hom (scalarCover B U T) :=
  (structureH1ScalarComparison (B := B) (U := U) (T := T)
    (β := β) (hβ := hβ) (hInv := hInv)).val

include hβ hInv in
theorem structureH1ScalarEquivOnInversionCover_toLinearMap :
    (structureH1ScalarEquivOnInversionCover (B := B) (U := U) (T := T)
      (β := β) (hβ := hβ) (hInv := hInv)).toLinearMap =
      scalarStructureH1Map B.X.hom T U :=
  (structureH1ScalarComparison (B := B) (U := U) (T := T)
    (β := β) (hβ := hβ) (hInv := hInv)).property

end Scalar

end Langlands.AbelianScheme
