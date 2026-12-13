import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalPolarizationLawsStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimeToPPolarizationPullback
import Langlands.AlgebraicGeometry.Picard.AmpleTensorProof
import Langlands.AlgebraicGeometry.Picard.DualIntegralInverse
import Langlands.AbelianScheme.FieldSurjectiveEndomorphismIsogenyProof
import Langlands.CategoryTheory.RationalizationEquivariantDenominators

/-! # The rational polarization cone over an algebraically closed field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open private parameterMap_eq_of_pointClasses familyPointClass_lineBundleMumford from
  Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.MumfordLaws
open private isIsogeny_nsmul_id from
  Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof

variable (P : Prerequisites.{u})

section Addition

variable {S : Scheme.{u}} [QuasiSeparatedSpace S] (A : AbelianScheme S) (W : DualWitness A)

theorem lineBundleMumford_tensor (L M : LineBundle A.X.left) :
    lineBundleMumford P A W (LineBundle.tensor P.preservation L M) =
      lineBundleMumford P A W L + lineBundleMumford P A W M := by
  apply Grp.hom_ext
  let f : A.X ⟶ (W.dual P).X := W.parameterMap P (lineBundleMumford P A W L)
  let g : A.X ⟶ (W.dual P).X := W.parameterMap P (lineBundleMumford P A W M)
  change W.parameterMap P (lineBundleMumford P A W (LineBundle.tensor P.preservation L M)) = f * g
  apply parameterMap_eq_of_pointClasses P A W
  intro Z x y
  have h : x ≫ (f * g) = (x ≫ f) * (x ≫ g) := MonObj.comp_mul x f g
  rw [h, familyPointClass_poincareFamily_mul_left P.preservation A W.hasDual
    W.geometry W.inverseBundle W.evaluation P.stability P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry]
  dsimp only [f, g]
  simp only [familyPointClass_lineBundleMumford, LineBundle.isoClass_tensor,
    normalizedBundleClass, div_eq_mul_inv, map_mul, map_inv, mul_inv]
  ac_rfl



omit [QuasiSeparatedSpace S] in
private theorem cubic_geometricallyAmple (mu : A ⟶ W.dual P) (hmu : W.IsPolarization P mu) :
    GeometricallyAmpleBundle A (cubicDiagonalBundle P W mu) := by
  intro K _ _ t
  let A' := (baseChange t).obj A
  let W' := W.pullback P t
  let f := W.pullbackMap P t W' mu
  let D' := poincareDiagonalBundle A' W'.hasDual (W'.parameterMap P f)
  have hD' : D'.IsAmple := by
    apply poincareDiagonal_isAmple_of_fieldPresentation P K A' W'
    change HasFieldAmpleMumfordPresentation P.preservation P.square P.universality K A'
      W'.hasDual (W'.parameterMap P (W.pullbackMap P t W' mu))
    rw [DualWitness.parameterMap_pullbackMap]
    exact hmu.2 K t
  exact positiveTensorPowerAmple _ D' _ 3 (by decide) hD'
    ⟨((LineBundle.forget _).mapIso (cubicDiagonalBundlePullbackIso P W mu t W')).symm⟩

variable [IsLocallyNoetherian S]

theorem DualWitness.isPolarization_add {mu nu : A ⟶ W.dual P}
    (hmu : W.IsPolarization P mu) (hnu : W.IsPolarization P nu) : W.IsPolarization P (mu + nu) := by
  let L := cubicDiagonalBundle P W mu
  let M := cubicDiagonalBundle P W nu
  apply isPolarization_of_nsmul_mumford P A algebraicallyClosedFieldPolarizationDivision
    W (mu + nu) 6 (by decide) (LineBundle.tensor P.preservation L M)
  · intro K _ _ t
    let g := pullback.fst A.X.hom t
    exact ampleTensor _ ((LineBundle.pullback g).obj L) ((LineBundle.pullback g).obj M) _
      ⟨((LineBundle.forget _).mapIso (LineBundle.pullbackTensorObjIso P.preservation g L M)).symm⟩
      (cubic_geometricallyAmple P A W mu hmu K t) (cubic_geometricallyAmple P A W nu hnu K t)
  · rw [lineBundleMumford_tensor, smul_add, lineBundleMumford_cubicDiagonal P W mu hmu,
      lineBundleMumford_cubicDiagonal P W nu hnu]

private theorem rational_add {f g : Hom0 A (W.dual P)}
    (hf : W.IsRationalPolarization P f) (hg : W.IsRationalPolarization P g) :
    W.IsRationalPolarization P (f + g) := by
  obtain ⟨d, mu, hd, hmu, emu⟩ := hf
  obtain ⟨c, nu, hc, hnu, enu⟩ := hg
  have hmul {φ : A ⟶ W.dual P} (hφ : W.IsPolarization P φ) (n : ℕ) (hn : 0 < n) :
      W.IsPolarization P (n • φ) :=
    W.isPolarization_of_positive_rational_multiple P hφ (Nat.cast_pos.mpr hn)
      (by rw [map_nsmul, Nat.cast_smul_eq_nsmul])
  refine ⟨c*d, c • mu + d • nu, Nat.mul_pos hc hd,
    DualWitness.isPolarization_add P A W (hmul hmu c hc) (hmul hnu d hd), ?_⟩
  simp only [map_add, map_nsmul, emu, enu, Nat.cast_mul, smul_add, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, mul_comm (d : ℚ) (c : ℚ)]

end Addition

section Pullback

variable {k : Type u} [Field k] [IsAlgClosed k]
  (A : AbelianScheme (Spec (CommRingCat.of k))) (W : DualWitness A)

private theorem isogeny_right_factor (f g : A ⟶ A) {m : ℤ} (hm : 0 < m)
    (h : f ≫ g = m • 𝟙 A) : IsIsogeny g := by
  have hfg : IsIsogeny (f ≫ g) := by
    rw [h, ← Int.toNat_of_nonneg hm.le, natCast_zsmul]
    exact isIsogeny_nsmul_id A (by omega)
  have hs : Surjective (hom f ≫ hom g) := by rw [← hom_comp]; exact hfg.2.2
  exact fieldSurjectiveEndomorphismIsogeny k A g (Surjective.of_comp (hom f) (hom g))

private theorem rational_pullback {f : Hom0 A (W.dual P)} (hf : W.IsRationalPolarization P f)
    (e : Rationalization.of A ≅ Rationalization.of A) :
    W.IsRationalPolarization P (W.rationalPullback P W e.hom f) := by
  obtain ⟨n, lam, hn, hlam, heq⟩ := hf
  let c := Rationalization.integralIsoData e
  let d := c.rescale c.homDenom c.invDenom c.homDenom_ne_zero c.invDenom_ne_zero
  let a : Rationalization.IntegralInverseData A A :=
    ⟨d.homDenom * d.invDenom, mul_ne_zero d.homDenom_ne_zero d.invDenom_ne_zero,
      d.hom, d.inv, d.hom_inv, d.inv_hom⟩
  have hd : 0 < d.homDenom := mul_self_pos.mpr c.homDenom_ne_zero
  have ha : 0 < a.multiple := mul_pos hd (mul_self_pos.mpr c.invDenom_ne_zero)
  have hadd := relativeDualSchemeMapAdditivity P.preservation P.stability _ A A W.hasDual W.hasDual
  let b := dualIntegralInverseData P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.hasDual W.geometry W.geometry
    W.inverseBundle W.evaluation W.inverseBundle W.evaluation hadd hadd a
  let r := d.homDenom.toNat
  have hr : 0 < r := by unfold r; omega
  have he : homToHom0 d.hom = (r : ℚ) • e.hom := by
    rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg hd.le]
    exact d.ofHom_hom
  refine ⟨r * n * r, d.hom ≫ lam ≫ W.map P W d.hom, Nat.mul_pos (Nat.mul_pos hr hn) hr, ?_, ?_⟩
  · exact isPolarization_integralDualPullbackHom P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      W.hasDual W.hasDual W.geometry W.geometry W.inverseBundle W.evaluation W.inverseBundle
      W.evaluation d.hom (isogeny_right_factor A d.inv d.hom ha a.inv_hom)
      (isogeny_right_factor (W.dual P) b.hom b.inv ha b.hom_inv) lam hlam
  · rw [← comp0_homToHom0, ← comp0_homToHom0, ← DualWitness.rationalMap_ofHom P W W d.hom,
      ← comp0_assoc, he, heq]
    simp only [DualWitness.rationalPullback, map_smul, LinearMap.smul_apply, smul_smul,
      Nat.cast_mul, mul_assoc]

end Pullback

theorem rationalPolarizationLaws : RationalPolarizationLawsStatement.{u} := by
  intro P k _ _ A W f hf
  exact ⟨fun _ hg => rational_add P A W hf hg, rational_pullback P A W hf⟩

end Langlands.AbelianScheme.PolarizedFiniteLevel
