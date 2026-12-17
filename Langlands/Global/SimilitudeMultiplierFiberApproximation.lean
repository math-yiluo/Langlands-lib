import Langlands.Global.SimilitudeNormMultiplierFiber
import Langlands.Global.SimilitudeAdelicNormMultiplierImage
import Langlands.Global.AdelicGroupProductNaturality

/-! # Rational approximation in the multiplier-one fiber -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Langlands.GroupScheme
open Langlands.Global Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Langlands.Global.AdelicGroupPoints

local notation "Base" => Spec (CommRingCat.of ℚ)
variable {G D T : GroupScheme Base} [IsAffine G.X.left] [IsAffine D.X.left]
  [IsAffine T.X.left] (f : G ⟶ D) (j : T ⟶ D)

/-- In the image of a torus the rational correction can be chosen in the same
image, provided the adelic homomorphism is open and onto at finite places. -/
theorem exists_mul_map_inv_eq_torus_rational (hT : IsTorus T)
    (hopen : IsOpenMap (map ℚ G D f))
    (hfinite : ∀ v : FinitePlace ℚ,
      Function.Surjective (G.affinePointsTarget f (placeCompletion ℚ (.inr v))))
    (z : AdelicGroupPoints ℚ T) :
    ∃ (x : AdelicGroupPoints ℚ G) (d : RationalGroupPoints ℚ T),
      map ℚ T D j z * (map ℚ G D f x)⁻¹ = map ℚ T D j (rational ℚ T d) := by
  let y := map ℚ T D j z
  let p := infiniteMap ℚ G D f
  let q := infiniteMap ℚ T D j
  have hp : IsOpen (Set.range p) := by
    rw [← Set.image_univ]
    exact isOpenMap_infiniteMap ℚ G D f hopen _ isOpen_univ
  let S := (fun t => (q t)⁻¹ * infinite ℚ D y) ⁻¹' Set.range p
  have hS : IsOpen S := hp.preimage (q.continuous.inv.mul continuous_const)
  have hz : infinite ℚ T z ∈ S := by
    change (q (infinite ℚ T z))⁻¹ * infinite ℚ D y ∈ Set.range p
    rw [show infinite ℚ D y = q (infinite ℚ T z) from infinite_map' j z, inv_mul_cancel]
    exact ⟨1,p.map_one⟩
  obtain ⟨d,b,hb⟩ := (denseRange_infinite_rational_of_isTorus T hT).exists_mem_open hS ⟨_,hz⟩
  let r := map ℚ T D j (rational ℚ T d)
  change p b = (q (infinite ℚ T (rational ℚ T d)))⁻¹ * infinite ℚ D y at hb
  rw [← show infinite ℚ D r = q (infinite ℚ T (rational ℚ T d)) from infinite_map' j _] at hb
  let w := (r * map ℚ G D f (ofInfinite ℚ G b))⁻¹ * y
  have hw : infinite ℚ D w = 1 := by
    dsimp only [w]
    rw [map_mul, map_inv, map_mul, map_ofInfinite, infinite_ofInfinite]
    change (infinite ℚ D r * p b)⁻¹ * infinite ℚ D y = 1
    rw [hb,mul_inv_cancel_left,inv_mul_cancel]
  have hw' : ofFinite ℚ D (finite ℚ D w) = w := by
    apply (split ℚ D).injective
    simp only [split_apply, infinite_ofFinite, finite_ofFinite, hw]
  obtain ⟨x,hx⟩ := ofFinite_mem_range_of_isOpenMap ℚ G f hopen hfinite (finite ℚ D w)
  refine ⟨ofInfinite ℚ G b * x,d,?_⟩
  change y * (map ℚ G D f _ )⁻¹ = r
  rw [map_mul,show map ℚ G D f x = w from hx.trans hw']
  simp only [w, mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Shimura.AlgebraInvolution
open Langlands.Global.AdelicGroupPoints Langlands.ReducedNorm

section Character
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (ρ : AlgebraInvolution ℚ B)
    {D U : GroupScheme (Spec (CommRingCat.of ℚ))} [IsAffine D.X.left] [IsAffine U.X.left]
local notation "G" => SchemeModel.groupScheme b ρ

/-- The character evaluated on the subgroup of character norm one. -/
def characterOnNormOne {H : GroupScheme (Spec (CommRingCat.of ℚ))} (χ : AlgebraicCharacter ℚ H) :
    characterNormOne ℚ H χ →ₜ* AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp where
  toMonoidHom := (AdelicGroupPoints.map ℚ H _ χ).toMonoidHom.comp (characterNormOne ℚ H χ).subtype
  continuous_toFun := (AdelicGroupPoints.map ℚ H _ χ).continuous.comp continuous_subtype_val

private theorem exists_mul_sliceMap_inv_mem_characterFiber (f : G ⟶ D) (χ : AlgebraicCharacter ℚ D)
    (hχ : f ≫ χ = SchemeModel.multiplier b ρ)
    (hopen : IsOpenMap (AdelicGroupPoints.map ℚ G D f))
    (hfinite : ∀ v : Global.FinitePlace ℚ,
      Function.Surjective ((G).affinePointsTarget f (placeCompletion ℚ (.inr v))))
    (j : U ⟶ D) (hu : IsTorus U) (he : ∀ w : AdelicGroupPoints ℚ D,
      (∃ z : AdelicGroupPoints ℚ U, AdelicGroupPoints.map ℚ U D j z = w) ↔
        AdelicGroupPoints.map ℚ D _ χ w = 1)
    (y : characterNormOne ℚ D χ) (hy : characterOnNormOne χ y = 1) :
    ∃ x : ρ.SlicePoints, y * (ρ.sliceMapOfCharacter b f χ hχ x)⁻¹ ∈ rationalCharacterNormOneSubgroup ℚ D χ ∧
      characterOnNormOne χ (y * (ρ.sliceMapOfCharacter b f χ hχ x)⁻¹) = 1 := by
  obtain ⟨z,hz⟩ := (he y).mpr hy
  obtain ⟨x,d,hx⟩ := exists_mul_map_inv_eq_torus_rational f j hu hopen hfinite z
  rw [hz] at hx
  have hd := (he _).mp ⟨rational ℚ U d, hx.symm⟩
  have hj : AdelicGroupPoints.map ℚ U D j (rational ℚ U d) =
      rational ℚ D (U.affinePointsTarget j (CommAlgCat.of ℚ ℚ) d) :=
    (DFunLike.congr_fun (rational_naturality ℚ U j) d).symm
  rw [hj] at hx
  have hm := congrArg (characterNorm ℚ D χ) hx.symm
  rw [characterNorm_rational,_root_.map_mul,_root_.map_inv,show characterNorm ℚ D χ y = 1 from y.property,
    one_mul, ← characterNorm_comp,hχ] at hm
  let x₀ : characterNormOne ℚ G (SchemeModel.multiplier b ρ) := ⟨x,inv_eq_one.mp hm.symm⟩
  let e := ρ.characterNormOneSliceEquiv b
  have hx₀ : (ρ.sliceMapOfCharacter b f χ hχ (e x₀)).val = AdelicGroupPoints.map ℚ G D f x := by
    change AdelicGroupPoints.map ℚ G D f (e.symm (e x₀)).val = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  refine ⟨e x₀,⟨U.affinePointsTarget j (CommAlgCat.of ℚ ℚ) d,Subtype.ext ?_⟩,?_⟩
  · change rational ℚ D (U.affinePointsTarget j (CommAlgCat.of ℚ ℚ) d) = y.val * (ρ.sliceMapOfCharacter b f χ hχ (e x₀)).val⁻¹
    rw [hx₀,hx]
  · change AdelicGroupPoints.map ℚ D _ χ (y.val * (ρ.sliceMapOfCharacter b f χ hχ (e x₀)).val⁻¹) = 1
    rw [hx₀]
    exact hd

end Character

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)
local notation "D" => σ.rationalNormMultiplierGroupScheme hσ
local notation "χ" => σ.rationalNormMultiplierCharacter hσ
local notation "T" => σ.rationalNormMultiplierNormOne hσ
local notation "Δ" => σ.rationalNormMultiplierSubgroup hσ

/-- The adelic multiplier on the norm-one target of the slice. -/
def sliceTargetMultiplier : T →ₜ* AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp :=
  characterOnNormOne χ

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (ρ : AlgebraInvolution ℚ B)
local notation "G" => SchemeModel.groupScheme b ρ

private def TorusParametrized {k : Type} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    (c : AlgebraicCharacter k H) : Prop :=
  ∃ U : GroupScheme (Spec (CommRingCat.of k)), IsTorus U ∧ ∃ j : U ⟶ H,
    ∀ (Y : Over (Spec (CommRingCat.of k))) (w : Y ⟶ H.X),
      (∃ z : Y ⟶ U.X, z ≫ j.hom.hom = w) ↔ w ≫ c.hom.hom = 1

set_option maxHeartbeats 40000 in
private theorem torusParametrized_restricted (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E]
    [FiniteDimensional k F] [FiniteDimensional F E] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    (n : ℕ) : TorusParametrized (restrictedNormMultiplierCharacter k F E n) :=
  ⟨restrictedNormMultiplierGroupScheme k F E 0,
    restrictedNormMultiplierGroupScheme_isTorus k F E 0,
    normMultiplierFiberHom k F E n,normMultiplierFiberHom_range k F E n⟩

private theorem exists_multiplierFiberParametrization : TorusParametrized χ := by
  let := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact torusParametrized_restricted ℚ σ.rationalFixedCenter (RationalCenter B)
    (reducedDegree (RationalCenter B) B)

/-- A rational correction in the multiplier-one fiber exists for any open
slice map arising from a homomorphism surjective at the finite places. -/
theorem exists_mul_sliceMap_inv_mem_multiplierFiber (f : G ⟶ D)
    (hχ : f ≫ χ = SchemeModel.multiplier b ρ)
    (hopen : IsOpenMap (AdelicGroupPoints.map ℚ G D f))
    (hfinite : ∀ v : Global.FinitePlace ℚ,
      Function.Surjective ((G).affinePointsTarget f (placeCompletion ℚ (.inr v))))
    (y : T) (hy : σ.sliceTargetMultiplier hσ y = 1) :
    ∃ x : ρ.SlicePoints, y * (ρ.sliceMapOfCharacter b f χ hχ x)⁻¹ ∈ Δ ∧
      σ.sliceTargetMultiplier hσ (y * (ρ.sliceMapOfCharacter b f χ hχ x)⁻¹) = 1 := by
  obtain ⟨U,hu,j,hj⟩ := σ.exists_multiplierFiberParametrization hσ
  let := hu.relativeTorus.isAffineHom
  have : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  have he (w : AdelicGroupPoints ℚ D) : (∃ z : AdelicGroupPoints ℚ U,
      AdelicGroupPoints.map ℚ U D j z = w) ↔ AdelicGroupPoints.map ℚ D _ χ w = 1 :=
    hj ((algSpec (CommRingCat.of ℚ)).obj (Opposite.op (CommAlgCat.of ℚ (AdeleRing (𝓞 ℚ) ℚ)))) w
  exact exists_mul_sliceMap_inv_mem_characterFiber b ρ f χ hχ hopen hfinite j hu he y hy

end Langlands.Shimura.AlgebraInvolution
