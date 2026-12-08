import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.AveragedMetric
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness

/-! # A Weyl and Galois invariant norm on split cocharacter coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj BigOperators

universe u

set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

open Langlands.Analysis

variable {k E K : Type u} [Field k] [Field E] [Field K]
  [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)

local notation "TE" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k E)) T
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "GK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
private def geometricTorusInclusion (j : T.toGrp ⟶ G) : (TK).toGrp ⟶ GK :=
  (GroupScheme.baseChange (algebraBaseMap k K)).map j

local notation "iK" => geometricTorusInclusion (K := K) i
local notation "WK" => relativeWeylGroup (k := K) (T := TK) (G := GK) iK
local notation "NK" => normalizerPoints (S := Spec (CommRingCat.of K)) (T := TK) (G := GK) iK
local notation "nAut" => normalizingAut (S := Spec (CommRingCat.of K)) (T := TK) (G := GK) iK
local notation "wAction" => relativeWeylCocharacterAction (k := K) (T := TK) (M := GK) iK

private theorem galoisRepresentation_normalizingAut
    [Mono (iK).hom.hom.left] (hT : IsSplitTorus (TK).toGrp) (σ : K ≃ₐ[k] K)
    (n : NK) (ν : cocharacterLattice TK) :
    cocharacterLattice.galoisRepresentation k K T σ
      (cocharacterAut (nAut n) ν) =
    cocharacterAut (nAut (normalizerGaloisAction k K i σ n))
      (cocharacterLattice.galoisRepresentation k K T σ ν) := by
  let _ : Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map i).hom.hom.left :=
    ‹Mono (iK).hom.hom.left›
  apply hT.isPerfPair_latticePairing.bijective_right.injective
  ext χ
  obtain ⟨φ, rfl⟩ : ∃ φ, characterLattice.galoisRepresentation k K T σ φ = χ :=
    ⟨characterLattice.galoisRepresentation k K T σ⁻¹ χ, Representation.self_inv_apply _ _ _⟩
  obtain ⟨ψ, rfl⟩ := (characterAut (nAut n)).surjective φ
  change latticePairing TK
      (characterLattice.galoisRepresentation k K T σ (weylAction (T := TK) iK n ψ))
      (cocharacterLattice.galoisRepresentation k K T σ
        (cocharacterAut (nAut n) ν)) =
    latticePairing TK
      (characterLattice.galoisRepresentation k K T σ (weylAction (T := TK) iK n ψ))
      (cocharacterAut (nAut (normalizerGaloisAction k K i σ n))
        (cocharacterLattice.galoisRepresentation k K T σ ν))
  have hcov :
      weylAction (T := TK) iK (normalizerGaloisAction k K i σ n)
          (characterLattice.galoisRepresentation k K T σ ψ) =
        characterLattice.galoisRepresentation k K T σ (weylAction (T := TK) iK n ψ) :=
    weylAction_normalizerGaloisAction k K i σ n ψ
  rw [latticePairing_galoisRepresentation k K T σ, ← hcov]
  change latticePairing TK (characterAut (nAut n) ψ)
      (cocharacterAut (nAut n) ν) =
    latticePairing TK
      (characterAut (nAut (normalizerGaloisAction k K i σ n))
        (characterLattice.galoisRepresentation k K T σ ψ))
      (cocharacterAut (nAut (normalizerGaloisAction k K i σ n))
        (cocharacterLattice.galoisRepresentation k K T σ ν))
  rw [latticePairing_characterAut_cocharacterAut, latticePairing_characterAut_cocharacterAut,
    latticePairing_galoisRepresentation k K T σ]

private def cocharacterTowerEquiv (hE : IsSplitTorus (TE).toGrp) :
    cocharacterLattice TE ≃ₗ[ℤ] cocharacterLattice TK :=
  (AddEquiv.ofBijective (cocharacterLattice.towerExtension k E K T)
    (cocharacterLattice.towerExtension_bijective k E K T hE)).toIntLinearEquiv

private def finiteGaloisCocharacterAction (hE : IsSplitTorus (TE).toGrp) :
    Representation ℤ (E ≃ₐ[k] E) (cocharacterLattice TK) :=
  (cocharacterTowerEquiv hE).conjRingEquiv.toRingHom.toMonoidHom.comp
    (cocharacterLattice.galoisRepresentation k E T)

private theorem finiteGaloisCocharacterAction_restrictNormal [Normal k E]
    (hE : IsSplitTorus (TE).toGrp) (σ : K ≃ₐ[k] K) (ν : cocharacterLattice TK) :
    finiteGaloisCocharacterAction hE (σ.restrictNormal E) ν =
      cocharacterLattice.galoisRepresentation k K T σ ν := by
  obtain ⟨νE, rfl⟩ := (cocharacterTowerEquiv hE).surjective ν
  change cocharacterTowerEquiv hE
      (cocharacterLattice.galoisRepresentation k E T (σ.restrictNormal E)
        ((cocharacterTowerEquiv hE).symm (cocharacterTowerEquiv hE νE))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact cocharacterLattice.towerExtension_galois k E K T hE _ σ
    (fun x => (AlgEquiv.restrictNormal_commutes σ E x).symm) νE

/-- In cocharacter coordinates of a fixed ground-field maximal torus, choose
rational rows whose norm is invariant under the geometric Weyl quotient and
the coefficient Galois action. -/
theorem exists_weyl_galois_invariant_cocharacterMetric
    [FiniteDimensional k E] [Normal k E] [Normal k K]
    (hE : IsSplitTorus (TE).toGrp) (hT : IsSplitTorus (TK).toGrp)
    (hG : IsConnectedReductive GK) (hi : IsMaximalTorus (T := TK) iK)
    {I : Type u} [Fintype I] [DecidableEq I]
    (coordinates : cocharacterLattice TK ≃ₗ[ℤ] (I → ℤ)) :
    let _ : Mono (iK).hom.hom.left := hi.2.1.mono
    ∃ (J : Type u) (f : Fintype J) (A : J → I → ℚ),
      let _ : Fintype J := f
      let length (ν : cocharacterLattice TK) :=
        ‖weightMetricVector A (realWeightCoordinates fun j => (coordinates ν j : ℚ))‖
      (∀ w : WK, ∀ ν, length (wAction w ν) = length ν) ∧
      ∀ σ : K ≃ₐ[k] K, ∀ ν,
        length (cocharacterLattice.galoisRepresentation k K T σ ν) = length ν := by
  classical
  let _ : Mono (iK).hom.hom.left := hi.2.1.mono
  let _ : Finite WK := hG.finite_relativeWeylGroup_of_isMaximalTorus iK hi hT
  let _ : Fintype WK := Fintype.ofFinite _
  let _ : Fintype (E ≃ₐ[k] E) := Fintype.ofFinite _
  let J := (E ≃ₐ[k] E) × WK
  let wact := wAction
  let gact := finiteGaloisCocharacterAction (K := K) hE
  let maps (p : J) : Module.End ℤ (I → ℤ) :=
    coordinates.conjRingEquiv ((wact p.2).toLinearMap * gact p.1)
  let A := averagedMetricRows maps (1, 1)
  have hmaps : maps (1, 1) = LinearMap.id := by
    change coordinates.conjRingEquiv ((wact 1).toLinearMap * gact 1) = 1
    rw [map_one, map_one]
    change coordinates.conjRingEquiv ((1 : Module.End ℤ (cocharacterLattice TK)) * 1) = 1
    rw [mul_one, map_one]
  let length (ν : cocharacterLattice TK) :=
    ‖weightMetricVector A (realWeightCoordinates fun j => (coordinates ν j : ℚ))‖
  have hlength (ν : cocharacterLattice TK) :
      length ν ^ 2 = ∑ τ : E ≃ₐ[k] E, ∑ w : WK, ∑ j : I,
        (coordinates (wact w (gact τ ν)) j : ℝ) ^ 2 := by
    change ‖weightMetricVector A (realWeightCoordinates fun j => (coordinates ν j : ℚ))‖ ^ 2 = _
    rw [norm_sq_weightMetricVector_averagedMetricRows maps (1, 1) hmaps,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    funext j
    change (coordinates (wact w (gact τ (coordinates.symm (coordinates ν)))) j : ℝ) ^ 2 = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨J × I, inferInstance, A, ?_, ?_⟩
  · intro w₀ ν
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w₀
    change length (wact (QuotientGroup.mk n) ν) = length ν
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hlength, hlength]
    refine Finset.sum_congr rfl fun τ _ => ?_
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := k) (K₁ := E) K τ
    change σ.restrictNormal E = τ at hσ
    let w' : WK := QuotientGroup.mk (normalizerGaloisAction k K i σ n)
    refine Fintype.sum_equiv (Equiv.mulRight w') _ _ fun w => ?_
    change (∑ j : I, (coordinates (wact w (gact τ (wact (QuotientGroup.mk n) ν))) j : ℝ) ^ 2) =
      ∑ j : I, (coordinates (wact (w * w') (gact τ ν)) j : ℝ) ^ 2
    rw [← hσ, map_mul, LinearEquiv.mul_apply]
    simp only [gact, finiteGaloisCocharacterAction_restrictNormal]
    simp only [wact, w', relativeWeylCocharacterAction_mk]
    rw [galoisRepresentation_normalizingAut i hT]
    rfl
  · intro σ ν
    change length (cocharacterLattice.galoisRepresentation k K T σ ν) = length ν
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hlength, hlength, ← finiteGaloisCocharacterAction_restrictNormal hE σ ν]
    refine Fintype.sum_equiv (Equiv.mulRight (σ.restrictNormal E)) _ _ fun τ => ?_
    change (∑ w : WK, ∑ j : I,
      (coordinates (wact w (gact τ (gact (σ.restrictNormal E) ν))) j : ℝ) ^ 2) =
      ∑ w : WK, ∑ j : I,
        (coordinates (wact w (gact (τ * σ.restrictNormal E) ν)) j : ℝ) ^ 2
    rw [map_mul, Module.End.mul_apply]

end Langlands.GroupScheme
