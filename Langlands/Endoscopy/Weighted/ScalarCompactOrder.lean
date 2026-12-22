import Langlands.Endoscopy.Weighted.ScalarTorusFixed
import Langlands.Endoscopy.Weighted.ScalarCentralizer
import Langlands.Endoscopy.Weighted.LocalPrimeFamily
import Langlands.Endoscopy.Weighted.LocalTranslation

/-! # Positive subgroup indices for matching ordinary classes -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Topology ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme Langlands.AlgebraicGeometry.PointTopology CharZeroLocalField PrimeDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LieSumData

private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X

/-- A group scheme isomorphism identifies both subgroups used in the index. -/
theorem compactOrder_iso {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] [IsAffine U.X.left] (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (a : T ≅ U) : compactOrder U hU = compactOrder T hT := by
  let i := CommGroupScheme.groupIso a
  let e : rationalPoints T.toGrp ≃ₜ* rationalPoints U.toGrp :=
    { rationalPoints.mapEquiv i with
      continuous_toFun := continuous_rationalPointMap F i.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F i.inv.hom.hom }
  let B : TorusFixedPoints T U 1 :=
    { i := e.toMulEquiv.toMonoidHom
      closed := e.toHomeomorph.isClosedEmbedding
      σ := MonoidHom.id _
      cont := continuous_id
      period := fun _ => rfl
      fixed := fun y => iff_of_true rfl (e.surjective y) }
  have h : Function.Surjective B.i := e.surjective
  unfold compactOrder
  rw [← B.positive_comap hT hU rfl, ← B.compact_comap hT hU,
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective h]

end LieSumData

private theorem stage_residue_char (P : UnramifiedStage F) :
    ringChar 𝓀[P.K] = ringChar 𝓀[F] := by
  have h : valuation P.K (residueChar F : P.K) < 1 := by
    rw [← map_natCast (algebraMap F P.K), Valuation.HasExtension.val_map_lt_one_iff
      (valuation F) (valuation P.K)]
    exact valuation_residueChar_lt_one F
  have hd : residueChar P.K ∣ residueChar F := by
    by_contra hn
    exact h.ne (valuation_natCast_eq_one P.K hn)
  exact ((residueChar_prime F).eq_one_or_self_of_dvd _ hd).resolve_left
    (residueChar_prime P.K).ne_one

namespace LocalLieFamily
open Nonstandard GeometricLie
open scoped RationalLie GeometricLie

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  {U : LocalLieFamily C e} {b : RegularParameter π ρ S} {c : LeviClasses (U.y b)}

namespace StabilizerTorus
variable (R : U.StabilizerTorus b c)

theorem affine : IsAffine R.T.X.left :=
  letI : IsAffineHom R.T.X.hom := R.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  isAffine_of_isAffineHom R.T.X.hom

/-- The order of the maximal compact subgroup modulo the positive subgroup
of the torus representing the centralizer of the given rational class. -/
def compactOrder : ℕ :=
  letI := R.affine
  LieSumData.compactOrder R.T R.maximal.1

theorem compactOrder_pos : 0 < R.compactOrder :=
  letI := R.affine
  LieSumData.compactOrder_pos R.maximal.1

end StabilizerTorus

variable {P : UnramifiedStage F} {π' : UnramifiedQuotient P.K Γ}
  {C' : LocalLevi π' ρ S} {U' : LocalLieFamily C' e} {b' : RegularParameter π' ρ S}

/-- A scalar comparison transports the index modulo the prime defining the degree.
The representatives may differ by rational conjugation in the upper Levi. -/
theorem ScalarComparison.compactOrder_modEq (A : U.ScalarComparison b P U' b')
    (c : (U.family.data b).C) {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : Module.finrank F P.K = ℓ ^ r) :
    (U'.stabilizerTorus b' (A.classes c)).compactOrder ≡
      (U.stabilizerTorus b c).compactOrder [MOD ℓ] := by
  let R := U.stabilizerTorus b c
  let R' := U'.stabilizerTorus b' (A.classes c)
  let T := TorusPointsTensorGalois.baseChanged F P.K R.T
  have : IsAffineHom R.T.X.hom := R.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := R.affine
  have := R'.affine
  have hT : IsTorus T.toGrp := IsTorus.baseChange_of_isAlgebraic F P.K R.T.toGrp R.maximal.1
  have : IsAffineHom T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  obtain ⟨n, hn⟩ := A.conjugate c
  have hy : scalarLie (conjugated A.extension.levi n) (U.leviPoint b c) =
      U'.leviPoint b' (A.classes c) := (scalarLie_conjugated _ _ _).trans hn.symm
  let j : T ≅ R'.T := scalarCentralizer (conjugated A.extension.levi n)
    R.j R.centralizes R'.j R'.centralizes hy
  have B := TorusFixedPoints.ofStage P R.T
  rw [hr] at B
  change LieSumData.compactOrder R'.T R'.maximal.1 ≡ LieSumData.compactOrder R.T R.maximal.1 [MOD ℓ]
  rw [LieSumData.compactOrder_iso hT R'.maximal.1 j]
  exact B.compactOrder_modEq R.maximal.1 hT hℓ (stage_residue_char P)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
