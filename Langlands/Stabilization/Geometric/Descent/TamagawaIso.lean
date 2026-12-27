import Langlands.Stabilization.Geometric.Descent.StableQuotientWeight
import Langlands.Stabilization.Geometric.Descent.CentralOrigin
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.Stabilization.Singular.CentreTransportProof
import Langlands.Stabilization.Elliptic.RegularOrbitalDataProof

/-! # Isomorphism invariance of the arithmetic Tamagawa factor -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global

variable {F : Type} [Field F] [NumberField F]

section Group

variable {H G : GroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1000000 in
/-- An isomorphism gives a Galois equivalence on the character modules of
the two dual centres, for independent maximal tori and derived covers. -/
def centreActionIso (hH : IsConnectedReductive H) (hG : IsConnectedReductive G)
    (a : Choice F H) (b : Choice F G) (e : H ≅ G) :
    (Elliptic.centreAction a).Equiv (Elliptic.centreAction b) := by
  let E := AlgebraicClosure F
  have functor := algebraicFundamentalGroupFunctor F E
  have comp (J : GroupScheme (Spec (CommRingCat.of F))) (hJ : IsConnectedReductive J)
      (c : Choice F J) : c.mapTo E c (𝟙 J) = LinearMap.id :=
    (functor.1 J hJ c c).trans ((algebraicFundamentalGroupComparison F E J hJ).2.1 c)
  have h₁ := functor.2 H G H hH hG hH a b a e.hom e.inv
  have h₂ := functor.2 G H G hG hH hG b a b e.inv e.hom
  rw [e.hom_inv_id, comp H hH a] at h₁
  rw [e.inv_hom_id, comp G hG b] at h₂
  let L : a.atChoice E ≃ₗ[ℤ] b.atChoice E :=
    { a.mapTo E b e.hom with
      invFun := b.mapTo E a e.inv
      left_inv := fun x => DFunLike.congr_fun h₁ x
      right_inv := fun x => DFunLike.congr_fun h₂ x }
  exact Representation.Equiv.mk L (fun σ => LinearMap.ext
    ((algebraicFundamentalGroupMap F E H G hH hG a b e.hom).2.2.1 σ))

theorem tamagawaFactor_iso (hH : IsConnectedReductive H) (hG : IsConnectedReductive G)
    (a : Choice F H) (b : Choice F G) (e : H ≅ G) : tamagawaFactor a = tamagawaFactor b :=
  (Singular.centreTransport F _ _ _ _ (Elliptic.centreAction_open a) (Elliptic.centreAction_open b)
    (centreActionIso hH hG a b e)).2.2.symm

theorem tamagawaFactor_ne_zero (a : Choice F G) : (tamagawaFactor a : ℂ) ≠ 0 := by
  have hp : 0 < tamagawaFactor a := Elliptic.tauOne_centreAction_pos a
  exact_mod_cast hp.ne'

end Group

namespace QuotientChoices

variable {Q : GlobalKGroup F} (R R' : QuotientChoices Q)

theorem ratio_eq : R.ratio = R'.ratio := by
  funext z
  unfold ratio
  split_ifs with hs
  · have h := (Q.component z.1).reductive
    have hn := (semisimpleCentralizer F _ h z.2 (((Q.component z.1).semisimple_iff _).mp hs)).1
    rw [tamagawaFactor_iso h h (R.ambient z.1) (R'.ambient z.1) (Iso.refl _),
      tamagawaFactor_iso hn hn (R.neutral z.1 z.2 hs) (R'.neutral z.1 z.2 hs) (Iso.refl _)]
  · rfl

theorem ratio_central (i : Q.Index) (x : (Q.component i).points)
    (hs : (Q.component i).Semisimple x) (hc : CentralSection x) : R.ratio ⟨i, x⟩ = 1 := by
  have h := (Q.component i).reductive
  have he := hc.neutralEquiv h
  have hn := IsConnectedReductive.of_iso he h
  have ht := tamagawaFactor_iso hn h (R.neutral i x hs) (R.ambient i) he
  simp only [ratio, dite_eq_left hs, ht, mul_inv_cancel₀ (tamagawaFactor_ne_zero (R.ambient i))]

end QuotientChoices

namespace StableSum

variable {G Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {S : Finset (Place F)}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S}
    {A : DistributionBasis χ S T} {e : A.ΔE} {B : StableBase A e}
    {C : CoefficientFamilies.{0,0,0,0} A} (Y : StableSum W C B) (R R' : QuotientChoices Q)

theorem quotientSummand_independent : Y.quotientSummand R = Y.quotientSummand R' := by
  funext d
  unfold quotientSummand
  rw [R.ratio_eq R']

theorem quotientFormula_independent : Y.QuotientFormula R ↔ Y.QuotientFormula R' := by
  unfold QuotientFormula
  rw [Y.quotientSummand_independent R R']

end StableSum
end Langlands.Stabilization.Geometric.Descent
