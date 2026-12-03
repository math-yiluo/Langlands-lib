import Langlands.Geometry.Building.Admissible.ClosestPoint.Coordinates
import Langlands.Geometry.Building.Admissible.ClosestPoint.ScalarMetric
import Langlands.Geometry.Building.Admissible.ClosestPoint.Valuation
import Langlands.Geometry.Building.CentralizerNormValuation
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.QuasiSplitApartmentAssembly
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof

/-! # Scalar extension of enlarged apartment normalizer relations -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits
open Langlands.Plancherel.TorusNormKernel (normCharacter)

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G}
  {B : IntegerValuationBuildingData v G} {s : B.S ⟶ T}

local notation "b" => algebraBaseMap k ℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "Sℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b)
  (IntegerValuationBuildingData.S B)
local notation "tℓ" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) t :
  CommGroupScheme.toGrp Tℓ ⟶ Gℓ)
local notation "iℓ" => (CategoryTheory.Functor.map (GroupScheme.baseChange b)
  (IntegerValuationBuildingData.i B) :
  CommGroupScheme.toGrp Sℓ ⟶ Gℓ)

private instance : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

/-- In the quasi-split case the lower normalizer extends through the maximal torus
which centralizes the lower maximal split torus. -/
def scalarExtensionNormalizer (hG : IsQuasiSplit G) (ht : IsMaximalTorus t)
    (hs : CommGroupScheme.groupHom s ≫ t = B.i) (n : normalizerPoints B.i) :
    normalizerPoints (T := Tℓ) tℓ := by
  let : IsClosedImmersion t.hom.hom.left := ht.2.1
  have hc := quasiSplitMaximalTorusCentralizer k G hG T B.S t B.i
    (CommGroupScheme.groupHom s) ht B.isMaximalSplitTorus hs
  exact normalizerPointsFieldExtend (K := ℓ) t
    ⟨n.val, mem_normalizerPoints_of_torusCentralizer B.i t hc n⟩

@[simp] theorem scalarExtensionNormalizer_coe
    (hG : IsQuasiSplit G) (ht : IsMaximalTorus t)
    (hs : CommGroupScheme.groupHom s ≫ t = B.i) (n : normalizerPoints B.i) :
    (scalarExtensionNormalizer (ℓ := ℓ) hG ht hs n : rationalPoints Gℓ) =
      rationalExtend k ℓ G n.val := rfl

variable [FiniteDimensional k ℓ] [IsGalois k ℓ] {e : ℕ}

private theorem scalarExtension_central_displacement
    (hs : CommGroupScheme.groupHom s ≫ t = B.i)
    (hp : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e)
    (hi : ∀ (σ : ℓ ≃ₐ[k] ℓ) z, vℓ (σ z) = vℓ z)
    (n : rationalPoints G) (w w' : V B.S)
    (hn : ∀ ψ : rationalCharacters G,
      eval B.S (Cartan.characterRestriction B.i ψ) w -
        IntegerValuation.order v (rationalCharacterEval ψ n) =
      eval B.S (Cartan.characterRestriction B.i ψ) w')
    (χ : rationalCharacters Gℓ) :
    eval Tℓ (Cartan.characterRestriction tℓ χ)
        ((e : ℝ) • scalarExtensionDirection ℓ s w) -
        IntegerValuation.order vℓ (rationalCharacterEval χ (rationalExtend k ℓ G n)) =
      eval Tℓ (Cartan.characterRestriction tℓ χ) ((e : ℝ) • scalarExtensionDirection ℓ s w') := by
  have hS := B.isMaximalSplitTorus.1.1
  let : IsAffineHom B.S.toGrp.X.hom := hS.isAffineHom
  let : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  obtain ⟨a, ha⟩ := (hS.characterLattice_baseChange_bijective b B.S).surjective
    (Cartan.characterRestriction iℓ χ)
  have ha' : characterRestrict iℓ χ =
      rationalCharacters.baseChange b ((rationalCharacters.equivCharacterLattice B.S).symm a) := by
    apply (rationalCharacters.equivCharacterLattice Sℓ).injective
    exact ha.symm
  have hcomp : (CommGroupScheme.baseChange b).map s ≫ Cartan.characterRestriction tℓ χ =
      Cartan.characterRestriction iℓ χ := by
    change Additive.ofMul
      ((GroupScheme.baseChange b).map (CommGroupScheme.groupHom s) ≫ tℓ ≫ χ.toMul) =
      Additive.ofMul (iℓ ≫ χ.toMul)
    rw [← Category.assoc, ← Functor.map_comp, hs]
  have hval (z : V B.S) :
      eval Tℓ (Cartan.characterRestriction tℓ χ) ((e : ℝ) • scalarExtensionDirection ℓ s z) =
        (e : ℝ) * eval B.S a z := by
    rw [map_smul, smul_eq_mul, scalarExtensionDirection_eq_splitCocharacterBaseChange s hS,
      eval_cocharacterMapReal, hcomp, ← ha, eval_splitCocharacterBaseChange]
  have hnorm := IntegerValuation.order_normCharacter_of_invariant v vℓ hp hi χ n
  have hdown := hn (normCharacter χ)
  rw [IntegerValuation.characterRestriction_normCharacter B.i ha', eval_nsmul_char,
    eval_nsmul_char] at hdown
  rw [hval, hval]
  have hd : (Module.finrank k ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  apply mul_left_cancel₀ hd
  rw [mul_sub, ← hnorm]
  linear_combination (e : ℝ) * hdown

local notation "U" => ((e : ℝ) • scalarExtensionDirection ℓ s)

/-- Any relation between two translates in the lower enlarged apartment holds in the
upper enlarged apartment, with the scaled scalar-extension directions. -/
theorem IsGaloisScalarExtension.normalizer_relation
    [Mono (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k ℓ))
      t).hom.hom.left]
    {D : KPApartmentData (S := Tℓ) (G := Gℓ) tℓ (IntegerValuation.order vℓ)}
    {θ : B.ReducedBuilding → D.ReducedBuilding}
    (hθ : IsGaloisScalarExtension ℓ vℓ t B s D e θ)
    (hG : IsQuasiSplit G) (ht : IsMaximalTorus t)
    {hT : IsMaximalSplitTorus (T := Tℓ) tℓ}
    {hGℓ : IsConnectedReductive Gℓ}
    {C : CentralizerDatum (S := Tℓ) tℓ}
    (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (hp : ∀ a : k, vℓ (algebraMap k ℓ a) = v a ^ e)
    (hi : ∀ (σ : ℓ ≃ₐ[k] ℓ) z, vℓ (σ z) = vℓ z)
    (α : B.Apartment → D.Apartment)
    (hα : ∀ a, θ (B.apartmentMap a) = D.apartmentMap (α a))
    (hαadd : ∀ a w, α ((rootAnnihilator B.i).mkQ w +ᵥ a) =
      (rootAnnihilator (S := Tℓ) tℓ).mkQ (U w) +ᵥ α a)
    (n : normalizerPoints B.i) (w w' : V B.S) (x₀ : B.EnlargedApartment)
    (d : EnlargedCentral vℓ Gℓ)
    (hn : n • (B.enlargedTranslation w +ᵥ x₀) = B.enlargedTranslation w' +ᵥ x₀) :
    let Bℓ : IntegerValuationBuildingData vℓ Gℓ := ⟨hGℓ, Tℓ, tℓ, hT, D, C, hω⟩
    scalarExtensionNormalizer (ℓ := ℓ) hG ht hθ.comp_eq n •
        (Bℓ.enlargedTranslation (U w) +ᵥ (α x₀.1, d)) =
      Bℓ.enlargedTranslation (U w') +ᵥ (α x₀.1, d) := by
  intro Bℓ
  let nℓ := scalarExtensionNormalizer (ℓ := ℓ) hG ht hθ.comp_eq n
  refine Prod.ext ?_ ?_
  · have h := congrArg Prod.fst hn
    change n • ((rootAnnihilator B.i).mkQ w +ᵥ x₀.1) =
      (rootAnnihilator B.i).mkQ w' +ᵥ x₀.1 at h
    have hred := congrArg (fun z => θ (B.apartmentMap z)) h
    rw [← B.normalizer_smul_apartmentMap, hθ.equivariant, hα, hα, hαadd, hαadd] at hred
    change nℓ • ((rootAnnihilator (S := Tℓ) tℓ).mkQ (U w) +ᵥ α x₀.1) =
      (rootAnnihilator (S := Tℓ) tℓ).mkQ (U w') +ᵥ α x₀.1
    apply D.apartmentMap_injective hGℓ hT
    exact (D.apartmentMap_smul nℓ _).trans hred
  · apply (EnlargedCentral.equiv vℓ Gℓ).injective
    apply AddMonoidHom.ext
    intro χ
    change EnlargedCentral.equiv vℓ Gℓ
        ((nℓ : rationalPoints Gℓ) • ((enlargedTranslation Bℓ (U w)).2 + d)) χ =
      EnlargedCentral.equiv vℓ Gℓ ((enlargedTranslation Bℓ (U w')).2 + d) χ
    simp only [EnlargedCentral.smul_apply, map_add, AddMonoidHom.add_apply,
      enlargedTranslation_snd_apply]
    have hdown (ψ : rationalCharacters G) := congrArg
      (fun x : B.EnlargedApartment => EnlargedCentral.equiv v G x.2 ψ) hn
    have hdisp (ψ : rationalCharacters G) :
        eval B.S (Cartan.characterRestriction B.i ψ) w -
          IntegerValuation.order v (rationalCharacterEval ψ n.val) =
        eval B.S (Cartan.characterRestriction B.i ψ) w' := by
      have h := hdown ψ
      change EnlargedCentral.equiv v G
          ((n : rationalPoints G) • ((B.enlargedTranslation w).2 + x₀.2)) ψ =
        EnlargedCentral.equiv v G ((B.enlargedTranslation w').2 + x₀.2) ψ at h
      simp only [EnlargedCentral.smul_apply, map_add, AddMonoidHom.add_apply,
        enlargedTranslation_snd_apply] at h
      linarith
    simp only [nℓ, scalarExtensionNormalizer_coe, LinearMap.smul_apply]
    linarith only [scalarExtension_central_displacement hθ.comp_eq hp hi n.val w w' hdisp χ]

end Langlands.Geometry.Building
