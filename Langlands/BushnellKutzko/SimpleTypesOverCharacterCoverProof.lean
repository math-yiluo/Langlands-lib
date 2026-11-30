import Langlands.BushnellKutzko.BetaExtensionProof
import Langlands.BushnellKutzko.ExtensionCharacter
import Langlands.BushnellKutzko.HeisenbergRepresentationProof
import Langlands.BushnellKutzko.SimpleTypesOverCharacterCoverStatement
import Langlands.BushnellKutzko.SimpleTypesOverCharacterQuotient
import Langlands.BushnellKutzko.SimpleTypesOverCharacterTensor
import Langlands.BushnellKutzko.SplitTypeJacquet.CongruenceTwist
import Langlands.Representation.Clifford.TensorFactor
import Langlands.Representation.EquivalencePullback
import Langlands.Representation.FiniteGeneralLinear.CuspidalFiniteModels
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-! # The cuspidal cover of simple types over a fixed character -/

noncomputable section

open IsLocalRing ValuativeRel
open scoped BigOperators

namespace Langlands.BushnellKutzko

universe uF uV uσ uΛ uρ

open FiniteGeneralLinear

private def cuspidalCoordinate {k : Type uV} [Field k] [Finite k] {f : ℕ}
    (A : CuspidalRep.{uV, uσ} f k) :
    Representation ℂ (GeneralLinear f k) (Fin (Module.finrank ℂ A.obj.V) → ℂ) :=
  letI := FiniteRep.finiteDimensional_of_isIrreducible A.obj.ρ A.isIrreducible
  Clifford.coordinateRep A.obj.ρ

private def cuspidalCoordinateEquiv {k : Type uV} [Field k] [Finite k] {f : ℕ}
    (A : CuspidalRep.{uV, uσ} f k) : A.obj.ρ.Equiv (cuspidalCoordinate A) :=
  letI := FiniteRep.finiteDimensional_of_isIrreducible A.obj.ρ A.isIrreducible
  Clifford.coordinateEquiv A.obj.ρ

private theorem nonempty_equiv_of_pair {F V W X : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {J : Subgroup (Module.End F V)ˣ} {ρ : Representation ℂ J W} {σ : Representation ℂ J X}
    (h : IsPairIsomorphic ρ σ) : Nonempty (ρ.Equiv σ) := by
  obtain ⟨hJ, ⟨e⟩⟩ := h
  obtain rfl : hJ = rfl := Subsingleton.elim _ _
  exact ⟨e⟩

private theorem action_eq_of_mul_of_trivial {J M : Type*} [Group J] [Monoid M]
    (ρ : J →* M) {a b j : J} (h : a * b = j) (hb : ρ b = 1) : ρ j = ρ a := by
  rw [← h, map_mul, hb, mul_one]

set_option maxHeartbeats 10000000 in
/-- The homogeneous cuspidal tensor powers cover the simple types over a fixed
simple character, up to equivalence on the stated carriers. -/
theorem simpleTypesOverCharacterCover :
    SimpleTypesOverCharacterCoverStatement.{uF, uV, uσ, uΛ, uρ} := by
  classical
  intro F _ _ _ _ V _ _ _ ψF hψ _ S q hS hr hP θ hθ
  dsimp only
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let := S.chain.finiteDimensional_subfield E
  let := subfieldIntegers_isDiscreteValuationRing F E
  let L := S.chain.subfieldChain E hS.1.1.snd
  let k := ResidueField (subfieldIntegers F E)
  let : Finite k := S.chain.finite_subfieldResidueField E
  let f := Module.finrank k (L.Layer 0)
  let J := simpleJ S.chain S.n S.b q.tail
  let J₁ := simpleJGroup S.chain S.n S.b q.tail 1
  let U := relativeUnitFiltration S.chain S.b 0
  let ι : U →* J := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
  let C := CuspidalRep.{uV, uσ} f k
  have hHeis := heisenbergRepresentation.{uF, uV, 0, 0, 0} F V ψF hψ S hr hS q θ hθ
  obtain ⟨dη, η, hη⟩ := hHeis.1
  have hBeta := betaExtension.{uF, uV, 0, 0, 0} F V ψF hψ S hr hS q θ hθ _ η hη
  obtain ⟨dκ, κ, hκ⟩ := hBeta.1
  obtain ⟨b⟩ := S.chain.exists_subfieldLayerBases_of_principalOrder hP E hS.1.1.snd
  obtain ⟨red, -, hred, hker⟩ := exists_simpleJ_layerReduction S hr hS q b
  let inflated (A : C) := (tensorPowerRepresentation (cuspidalCoordinate A) L.period).comp red
  have hinflated (A : C) (j : J) (hj : j.val ∈ J₁) : inflated A j = 1 :=
    (congrArg (tensorPowerRepresentation (cuspidalCoordinate A) L.period) ((hker j).mpr hj)).trans
      (map_one _)
  let Λ (A : C) : Rep.{uΛ} ℂ J := Rep.of (universeLiftRepresentation.{uΛ} (κ.tprod (inflated A)))
  refine ⟨Λ, ?_, ?_, ?_⟩
  · intro A
    let σ := Clifford.coordinateRep (inflated A)
    let eσ := Clifford.coordinateEquiv (inflated A)
    have hσ₁ (j : J) (hj : j.val ∈ J₁) : σ j = 1 := Clifford.coordinateRep_eq_one (hinflated A j hj)
    obtain ⟨m, hm⟩ := exists_unitFiltration_le_simpleJGroup S.chain S.n S.b q.tail 1
    let eA := cuspidalCoordinateEquiv A
    refine ⟨L.period, hψ, hr, hP, hS, rfl, hθ, dη, η, hη, dκ, κ, hκ,
      f, _, cuspidalCoordinate A, Clifford.isIrreducible_of_equiv eA A.isIrreducible,
      A.isCuspidal.of_equiv eA, b, red.comp ι, hred, _, σ,
      ⟨S.chain, m, fun j hj => hσ₁ j (hm hj)⟩, hσ₁, ?_, ?_⟩
    · exact ⟨Cohomology.HyperextAbutment.equivComp eσ.symm ι⟩
    · exact ⟨rfl, ⟨(universeLiftEquiv.{uΛ} (κ.tprod (inflated A))).symm.trans
        (tensorRepresentationEquiv (Representation.Equiv.refl κ) eσ)⟩⟩
  · rintro A B ⟨eAB⟩
    let e := (cuspidalCoordinateEquiv A).symm.trans (eAB.trans (cuspidalCoordinateEquiv B))
    let eP : Representation.Equiv (inflated A) (inflated B) :=
      tensorPowerEquivOfFactors (cuspidalCoordinate A) (cuspidalCoordinate B) red red
        (fun _ => e.toLinearEquiv) fun j i v =>
          Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (red j i) v
    exact ⟨(universeLiftEquiv.{uΛ} (κ.tprod (inflated A))).symm.trans
      ((tensorRepresentationEquiv (Representation.Equiv.refl κ) eP).trans
        (universeLiftEquiv.{uΛ} (κ.tprod (inflated B))))⟩
  · intro τ hτ
    obtain ⟨e, -, -, -, hS', he, -, dη', η', hη', dκ', κ', hκ',
      f', d', σ₀', hσ₀'irr, hσ₀'cusp, b', φ', hφ', dσ', σ', -, hσ'₁, ⟨eσ'⟩, hpair⟩ := hτ
    subst e
    have hf : f' = f := by
      let i₀ : Fin L.period := ⟨0, L.period_pos⟩
      exact (Fintype.card_fin f').symm.trans (Module.finrank_eq_card_basis (b' i₀)).symm
    subst f'
    obtain ⟨eτ⟩ := nonempty_equiv_of_pair hpair
    obtain ⟨eη⟩ := hHeis.2.1 _ _ η' η hη' hη
    obtain ⟨eκ'⟩ := hκ'.2.2.1
    have hκ'η : IsBetaExtension S.chain S.n S.b q.tail η κ' :=
      ⟨hκ'.1, hκ'.2.1, ⟨eκ'.trans eη⟩, hκ'.2.2.2⟩
    have hκ'irr := SplitTypeJacquet.isIrreducible_of_betaExtension S q hη κ' hκ'η
    obtain ⟨ξ, hξ₁, hξdet, ⟨eκ⟩⟩ := (hBeta.2 _ κ hκ _ κ' hκ'.2.1 hκ'irr).mp hκ'η
    obtain ⟨χ, hχ⟩ := betaExtensionCharacter_eq_layerDeterminants S hS q ξ hξ₁ hξdet hred hker
    obtain ⟨c, hc⟩ := IsLayerReduction.exists_conjugator L hφ' hred
    let P' := (tensorPowerRepresentation σ₀' L.period).comp red
    let eU : Representation.Equiv (σ'.comp ι) (P'.comp ι) :=
      eσ'.trans (tensorPowerEquivOfConjugation σ₀' φ' (red.comp ι) c hc)
    let eInfl : Representation.Equiv σ' P' := by
      refine Representation.Equiv.mk eU.toLinearEquiv fun j => ?_
      obtain ⟨u, hu, y, hy, huy⟩ := exists_relativeUnit_mul_simpleJGroup_one S hr hS q j.2
      let a : U := ⟨u, hu⟩
      let z : J := ⟨y, simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail hy⟩
      have hj : ι a * z = j := Subtype.ext huy
      have hP' : P' z = 1 :=
        (congrArg (tensorPowerRepresentation σ₀' L.period) ((hker z).mpr hy)).trans (map_one _)
      have hσa : σ' j = σ' (ι a) := action_eq_of_mul_of_trivial σ' hj (hσ'₁ z hy)
      have hPa : P' j = P' (ι a) := action_eq_of_mul_of_trivial P' hj hP'
      rw [hσa, hPa]
      exact eU.isIntertwining' a
    let twisted := Langlands.twist (χ.comp GeneralLinear.determinant) σ₀'
    have htwist : (tensorPowerRepresentation twisted L.period).comp red = Langlands.twist ξ P' :=
      tensorPowerInflation_twist σ₀' red (χ.comp GeneralLinear.determinant) ξ hχ
    let eTwist := eκ.trans (tprodCharacterEquivTwist κ ξ)
    have hmove : (Langlands.twist ξ κ).tprod P' =
        κ.tprod ((tensorPowerRepresentation twisted L.period).comp red) :=
      (tprod_twist_left_eq_right κ P' ξ).trans (congrArg κ.tprod htwist.symm)
    let eTotal := eτ.trans (tensorRepresentationEquiv eTwist eInfl)
    have eTotal' : Representation.Equiv τ.ρ
        (κ.tprod ((tensorPowerRepresentation twisted L.period).comp red)) :=
      Eq.mp (congrArg (Representation.Equiv τ.ρ) hmove) eTotal
    let eLift := universeLiftEquiv.{uσ} twisted
    let A : C := CuspidalRep.of (universeLiftRepresentation.{uσ} twisted)
      (Clifford.isIrreducible_of_equiv eLift ((isIrreducible_twist_iff _ _).mpr hσ₀'irr))
      ((isCuspidal_twist_determinant hσ₀'cusp χ).of_equiv eLift)
    let eA := eLift.trans (cuspidalCoordinateEquiv A)
    let eP : Representation.Equiv ((tensorPowerRepresentation twisted L.period).comp red)
        (inflated A) :=
      tensorPowerEquivOfFactors twisted (cuspidalCoordinate A) red red
        (fun _ => eA.toLinearEquiv) fun j i v =>
          Representation.IntertwiningMap.isIntertwining _ _ eA.toIntertwiningMap (red j i) v
    exact ⟨A, ⟨eTotal'.trans ((tensorRepresentationEquiv (Representation.Equiv.refl κ) eP).trans
      (universeLiftEquiv.{uΛ} (κ.tprod (inflated A))))⟩⟩

end Langlands.BushnellKutzko
