import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Global.EisensteinConstantTerm.Height
import Langlands.Global.IntertwiningDifference.IdentityDatum

/-! # Rational coset evaluation on a covering

Rational Levi decomposition and the compatibility of the lifts give left
invariance of the twisted inducing function under the lifted rational
parabolic. Thus the terms descend to rational cosets and the total sum
is invariant under the lifted ambient rational subgroup. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {iU : U ⟶ P} {l : M ⟶ P}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {φ : E → ℂ}

/-- The lift of a rational point of the parabolic lies in the covering inducing subgroup. -/
theorem rationalLift_mem_parabolicCoverSubgroup
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (delta : rationalSubgroup F G) (hdelta : delta.val ∈ rationalImage F p) :
    σ delta ∈ parabolicCoverSubgroup σ iU l jU := by
  obtain ⟨m, hm, n, hn, h⟩ :=
    exists_rationalImage_levi_mul_radical_of_isRationalLeviSubgroup hl hU hdelta
  let mF : rationalSubgroup F G := ⟨m, rationalImage_le_rationalSubgroup (l ≫ p) hm⟩
  let nF : rationalSubgroup F G := ⟨n, rationalImage_le_rationalSubgroup (iU ≫ p) hn⟩
  have hnA : n ∈ parabolicUnipotentImage F p iU := by
    obtain ⟨y, hy⟩ := hn
    exact ⟨rational F U y, hy⟩
  have hm' : σ mF ∈ parabolicCoverSubgroup σ iU l jU :=
    Subgroup.mem_sup_right ⟨mF, hm, rfl⟩
  have hn' : σ nF ∈ parabolicCoverSubgroup σ iU l jU :=
    Subgroup.mem_sup_left ⟨⟨n, hnA⟩, hjU.rational _ nF.property⟩
  rw [show delta = mF * nF from Subtype.ext h, map_mul]
  exact Subgroup.mul_mem _ hm' hn'

variable [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- Left translation by the lift of a rational parabolic point fixes the twisted function. -/
theorem parameterTwist_rational_mul (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (lam : ComplexCharacterParameter F P)
    (delta : rationalSubgroup F G) (hdelta : delta.val ∈ rationalImage F p) (e : E) :
    parameterTwist hK π φ lam (σ delta * e) = parameterTwist hK π φ lam e := by
  simp only [parameterTwist, map_mul, hσ delta,
    hφ _ (rationalLift_mem_parabolicCoverSubgroup hjU hl hU delta hdelta) e]
  obtain ⟨y, hy⟩ := hdelta
  change map F P G p (rational F P y) = delta.val at hy
  rw [← hy, hK.heightPower_rational_mul]

/-- Left translation by the lift of an adelic radical point fixes the twisted function. -/
theorem parameterTwist_unipotent_mul
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hU : IsUnipotent U) (lam : ComplexCharacterParameter F P)
    (n : parabolicUnipotentImage F p iU) (e : E) :
    parameterTwist hK π φ lam (jU n * e) = parameterTwist hK π φ lam e := by
  simp only [parameterTwist, map_mul, hjU.lift n, hφ _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e]
  obtain ⟨y, hy⟩ := n.property
  change map F U G (iU ≫ p) y = n.val at hy
  rw [← hy, hK.heightPower_unipotent_mul hU]

/-- A twisted inducing function evaluated at a lifted rational representative descends
to the coset in `P(F) \ G(F)`. -/
def parameterTwistOnCosets (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (lam : ComplexCharacterParameter F P) (e : E) : ParabolicRationalCosets F p → ℂ :=
  Quotient.lift (fun x : rationalSubgroup F G => parameterTwist hK π φ lam (σ x * e)) (by
    intro x y heq
    let delta := y * x⁻¹
    have hrel : delta ∈ parabolicRationalSubgroup F p := QuotientGroup.rightRel_apply.mp heq
    have hdelta : delta.val ∈ rationalImage F p := by
      rw [rationalImage_eq_map]
      exact hrel
    have hy : y = delta * x := by simp [delta]
    rw [hy, map_mul, mul_assoc, parameterTwist_rational_mul hK hσ hjU hφ hl hU lam delta hdelta])

theorem parameterTwist_eq_of_representative (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (lam : ComplexCharacterParameter F P) (e : E)
    (c : ParabolicRationalCosets F p) (x : rationalSubgroup F G) (hx : Quotient.mk _ x = c) :
    parameterTwist hK π φ lam (σ (Quotient.out c) * e) =
      parameterTwist hK π φ lam (σ x * e) := by
  calc
    _ = parameterTwistOnCosets hK hσ hjU hφ hl hU lam e (Quotient.mk _ (Quotient.out c)) := rfl
    _ = parameterTwistOnCosets hK hσ hjU hφ hl hU lam e (Quotient.mk _ x) := by
      rw [Quotient.out_eq, hx]
    _ = _ := rfl

/-- The actual series is left invariant under the lifted ambient rational subgroup. -/
theorem eisensteinSeries_leftRationalInvariant (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
    (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (lam : ComplexCharacterParameter F P) :
    IsLeftInvariantUnder σ.range (eisensteinSeries hK π σ φ lam) := by
  rintro _ ⟨delta, rfl⟩ e
  let H := parabolicRationalSubgroup F p
  let equiv : ParabolicRationalCosets F p ≃ ParabolicRationalCosets F p :=
    (LeftCosetSpace.rightTranslateHomeomorph H delta).toEquiv
  unfold eisensteinSeries
  calc
    _ = ∑' c : ParabolicRationalCosets F p,
        parameterTwist hK π φ lam (σ (Quotient.out (equiv c)) * e) := by
      apply tsum_congr
      intro c
      have hc : Quotient.mk (QuotientGroup.rightRel H) (c.out * delta) = equiv c := by
        change LeftCosetSpace.rightTranslate H delta (LeftCosetSpace.mk H c.out) =
          LeftCosetSpace.rightTranslate H delta c
        exact congrArg (LeftCosetSpace.rightTranslate H delta) (Quotient.out_eq c)
      rw [parameterTwist_eq_of_representative hK hσ hjU hφ hl hU lam e (equiv c) _ hc,
        map_mul, mul_assoc]
    _ = _ := equiv.tsum_eq (fun c => parameterTwist hK π φ lam (σ (Quotient.out c) * e))

end Langlands.Covering.CentralCover
