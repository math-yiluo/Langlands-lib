import Langlands.Endoscopy.Weighted.RootOrbitLattice
import Langlands.Endoscopy.Weighted.RootOrbitTate
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # Geometric points and cocharacters of the torus of a symmetric orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits.OrbitTorus
open GroupScheme GroupScheme.TorusPointsTensorGalois LocalDuality
open _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  {τ : Gal(L/F)} (hτ : Function.Involutive τ) (S : OrbitTorus τ K)

local notation "X" => characterLattice (baseChanged F K S.torus)
local notation "Y" => cocharacterLattice (baseChanged F K S.torus)
local notation "A" => affinePoints S.torus.toGrp (CommAlgCat.of F K)

/-- The coordinate character as a homomorphism on geometric points. -/
def value (χ : X) : A →* Kˣ :=
  (show Lie.AffinePoints (baseChanged F K S.torus).toGrp K →* Kˣ from
    { toFun := Lie.characterValue χ
      map_one' := CocharacterDatum.characterValue_one χ
      map_mul' := CocharacterDatum.characterValue_mul χ }).comp
    (Lie.affineBaseChangeEquiv F K S.torus.toGrp K).symm.toMonoidHom

theorem value_neg (χ : X) (x : A) : S.value (-χ) x = (S.value χ x)⁻¹ := by
  let y : Lie.AffinePoints (baseChanged F K S.torus).toGrp K :=
    (Lie.affineBaseChangeEquiv F K S.torus.toGrp K).symm x
  change Lie.characterValue (-χ) y = (Lie.characterValue χ y)⁻¹
  let f := (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom).comp
    (characterLattice.pointCharacters (baseChanged F K S.torus) _ y)
  exact map_inv f (Multiplicative.ofAdd χ)

theorem value_action (σ : Gal(K/F)) (χ : X) (x : A) :
    (S.value (characterLattice.galoisRepresentation F K S.torus σ χ) (σ • x) : K) =
      σ (S.value χ x) := by
  let β := Lie.affineBaseChangeEquiv F K S.torus.toGrp K
  let y := β.symm (σ • x)
  have hy : EquivariantCharacterValueDescent.inverseConjugate F K S.torus σ y = β.symm x := by
    apply β.injective
    have h := EquivariantCharacterValueDescent.affineBaseChangeEquiv_inverseConjugate F K S.torus σ y
    change β _ = σ⁻¹ • β y at h
    rw [h, MulEquiv.apply_symm_apply]
    rw [MulEquiv.apply_symm_apply, inv_smul_smul]
  have h := EquivariantCharacterValueDescent.characterValue_inverseConjugate F K S.torus σ χ y
  rw [hy] at h
  exact σ.symm_apply_eq.mp h.symm

/-- Evaluating the signed generators gives reciprocal tuples. -/
def points (hτ : Function.Involutive τ) : A →* normOne τ K where
  toFun x := ⟨coord.symm (fun i => S.value (S.chars (generator τ hτ i)) x), by
    apply ext
    intro i
    change ((S.value (S.chars (generator τ hτ (i.comp τ.toAlgHom))) x *
      S.value (S.chars (generator τ hτ i)) x : Kˣ) : K) = ((1 : Kˣ) : K)
    rw [generator_neg, S.chars.map_neg, value_neg, inv_mul_cancel]⟩
  map_one' := Subtype.ext (coord.injective (funext fun i =>
    map_one (S.value (S.chars (generator τ hτ i)))))
  map_mul' x y := Subtype.ext (coord.injective (funext fun i =>
    map_mul (S.value (S.chars (generator τ hτ i))) x y))

theorem points_action (σ : Gal(K/F)) (x : A) : S.points hτ (σ • x) = σ • S.points hτ x := by
  apply Subtype.ext
  apply ext
  intro i
  change (S.value (S.chars (generator τ hτ i)) (σ • x) : K) =
    σ (S.value (S.chars (generator τ hτ (σ.symm.toAlgHom.comp i))) x)
  rw [← value_action, ← S.equivariant, generator_action,
    show σ.toAlgHom.comp (σ.symm.toAlgHom.comp i) = i from
      AlgHom.ext fun y => σ.apply_symm_apply (i y)]

variable [IsSepClosure F K]

theorem split : IsSplitTorus (baseChanged F K S.torus).toGrp := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  exact toriAreSplit_of_isSepClosed K _ (IsTorus.baseChange_of_isAlgebraic F K _ S.isTorus)

private def functional (i : L →ₐ[F] K) : X →ₗ[ℤ] ℤ :=
  (show X →+ ℤ from
    { toFun := fun χ => (S.chars.symm χ).val i
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intros; rw [map_add]; rfl }).toIntLinearMap

/-- The cocharacter dual to evaluation at one embedding. -/
def axis (i : L →ₐ[F] K) : Y :=
  (S.split.isPerfPair_latticePairing.bijective_right.surjective (S.functional i)).choose

theorem pairing_axis (i : L →ₐ[F] K) (χ : X) :
    latticePairing _ χ (S.axis i) = (S.chars.symm χ).val i := by
  exact LinearMap.congr_fun
    (S.split.isPerfPair_latticePairing.bijective_right.surjective (S.functional i)).choose_spec χ

theorem axis_neg (i : L →ₐ[F] K) : S.axis (i.comp τ.toAlgHom) = -S.axis i := by
  apply S.split.isPerfPair_latticePairing.bijective_right.injective
  ext χ
  change latticePairing _ χ (S.axis _) = latticePairing _ χ (-S.axis i)
  rw [map_neg, pairing_axis, pairing_axis]
  exact (S.chars.symm χ).property i

theorem axis_action (σ : Gal(K/F)) (i : L →ₐ[F] K) :
    torusAction F K S.torus σ (S.axis i) = S.axis (σ.toAlgHom.comp i) := by
  apply S.split.isPerfPair_latticePairing.bijective_right.injective
  ext χ
  change latticePairing _ χ (cocharacterLattice.galoisRepresentation F K S.torus σ (S.axis i)) =
    latticePairing _ χ (S.axis _)
  obtain ⟨m, rfl⟩ := S.chars.surjective χ
  rw [latticePairing_galoisRepresentation_right, ← S.equivariant, pairing_axis, pairing_axis,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rfl

theorem exists_reversal (i : L →ₐ[F] K) :
    ∃ σ : Gal(K/F), torusAction F K S.torus σ (S.axis i) = -S.axis i := by
  obtain ⟨σ, h⟩ := WeilGm.embeddingActionTransitive F L K i (i.comp τ.toAlgHom)
  change σ.toAlgHom.comp i = i.comp τ.toAlgHom at h
  exact ⟨σ, by rw [axis_action, h, axis_neg]⟩

end Langlands.Endoscopy.Weighted.RootOrbitUnits.OrbitTorus
