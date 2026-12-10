import Langlands.AbelianVariety.FiniteField.TatePrimeLatticeRealization
import Langlands.AbelianVariety.FiniteField.TateWeilForm
import Langlands.AbelianScheme.IntegralInverseIsogeny
import Langlands.AbelianScheme.PolarizedFiniteLevel.AlgebraicallyClosedFieldPolarizationDivisionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion
import Langlands.AbelianScheme.Tate.ConnectedTorsionDetection
import Langlands.AbelianScheme.Tate.PrimitiveHom
import Langlands.AbelianScheme.Tate.WeilFiniteGeometricNondegeneracyProof
import Langlands.AbelianScheme.Tate.WeilRationalFunctorialityProof
import Langlands.AlgebraicGeometry.Picard.AffineMumfordTransport

/-! # Dividing a pullback along a quotient by isotropic torsion -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

set_option maxHeartbeats 800000 in
/-- Pulling back a line bundle along a homomorphism gives the contravariant
dual pullback of its Mumford homomorphism. -/
theorem lineBundleMumford_homPullback (P : Prerequisites.{u})
    {S : Scheme.{u}} [QuasiSeparatedSpace S] {A B : AbelianScheme S}
    (WA : DualWitness A) (WB : DualWitness B) (r : B ⟶ A) (L : LineBundle A.X.left) :
    lineBundleMumford P B WB ((LineBundle.pullback (hom r)).obj L) =
      r ≫ lineBundleMumford P A WA L ≫ WB.map P WA r := by
  symm
  apply Grp.hom_ext
  let U := (LineBundle.pullback (unitSection A)).obj L
  let V := (RigidifiedLineBundle.forget _).obj (normalizedBundle P A L)
  let L' := (LineBundle.pullback (hom r)).obj L
  let M' := (LineBundle.pullback (hom r)).obj V.inverse
  let eu := pullbackUnitEvaluation r L U.inverse U.tensorInverseIso
  let ev := pullbackNormalizedEvaluation r P.preservation L U.inverse U.tensorInverseIso
    V.inverse V.tensorInverseIso eu
  change (groupHom r).hom.hom ≫ WA.parameterMap P (lineBundleMumford P A WA L) ≫
    dualSchemeMap homPicardZeroPullback r WB.hasDual WA.hasDual =
      WB.parameterMap P (lineBundleMumford P B WB L')
  rw [lineBundleMumford_parameterMap_eq P B WB L' U.inverse eu M' ev,
    eq_mumfordSchemeMapOfLineBundle_iff]
  refine RigidifiedLineBundle.nonempty_iso_of_forget_iso P.preservation
    ((relativeProjection B.X.hom).app B.X)
    (relativeSection_projection B.X.hom (unitSection B) (unitSection_comp B) B.X) ?_
  exact dualPullbackMumfordPoincareIso r WA.hasDual WB.hasDual
      (WA.parameterMap P (lineBundleMumford P A WA L)) ≪≫
    (LineBundle.pullback (mumfordProductMap r)).mapIso
      ((RigidifiedLineBundle.forget _).mapIso
        (mumfordSchemeMapOfLineBundlePullbackIso P.preservation A L U.inverse
          U.tensorInverseIso V.inverse V.tensorInverseIso P.square WA.hasDual) ≪≫
        eqToIso (mumfordFamilyOfLineBundle_forget P.preservation A L U.inverse
          U.tensorInverseIso V.inverse V.tensorInverseIso)) ≪≫
    mumfordBundlePullbackIso r P.preservation L U.inverse V.inverse ≪≫
    eqToIso (mumfordFamilyOfLineBundle_forget P.preservation B L' U.inverse eu M' ev).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a field an ample bundle stays ample at every geometric point of the base. -/
theorem geometricallyAmpleBundle_of_field {k : Type u} [Field k]
    (A : AbelianScheme (Spec (CommRingCat.of k))) (L : LineBundle A.X.left)
    (hL : L.IsAmple) : GeometricallyAmpleBundle A L := by
  intro K _ _ s
  have : IsAffineHom s := isAffineHom_of_isAffine s
  have : IsAffineHom (pullback.fst A.X.hom s) :=
    MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom s)
  exact affinePullbackAmple (pullback.fst A.X.hom s) L hL

/-- The Mumford map of an ample line bundle over a field is a polarization. -/
theorem lineBundleMumford_isPolarization_overField {k : Type u} [Field k]
    (P : Prerequisites.{u}) {A : AbelianScheme (Spec (CommRingCat.of k))}
    (W : DualWitness A) (L : LineBundle A.X.left) (hL : L.IsAmple) :
    W.IsPolarization P (lineBundleMumford P A W L) :=
  isPolarization_of_nsmul_mumford P A algebraicallyClosedFieldPolarizationDivision
    W _ 1 one_pos L (geometricallyAmpleBundle_of_field A L hL) (one_smul ℕ _)

end Langlands.AbelianScheme.PolarizedFiniteLevel

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard

variable {k : Type u} [Field k]
  {A : AbelianScheme (Spec (CommRingCat.of k))}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "sₖ" => Spec.algebraMap k (AlgebraicClosure k)
local notation "Tₖ" => Over.mk (Spec.algebraMap k (AlgebraicClosure k))

set_option maxHeartbeats 800000 in
/-- If the geometric kernel of the quotient is isotropic at its torsion level,
the pullback along the reverse map is divisible by that level. -/
theorem TatePrimeQuotient.exists_nsmul_eq_pullback (P : Prerequisites.{u})
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    (W : DualWitness A) (lam : A ⟶ W.dual P)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (n : ℕ)
    {M : Submodule ℤ_[ℓ] (Tate.PrimeAdic.Level A Tₖ ℓ n)}
    (Q : TatePrimeQuotient A ℓ n M) (WB : DualWitness Q.D.B)
    (hM : ∀ x ∈ M, ∀ y ∈ M, tateFiniteWeilForm P W lam (ℓ ^ n) x y = 0) :
    ∃ mu : Q.D.B ⟶ WB.dual P, ℓ ^ n • mu = Q.reverse ≫ lam ≫ WB.map P W Q.reverse := by
  let N := ℓ ^ n
  have hN : 0 < N := pow_pos (Fact.out : ℓ.Prime).pos n
  have hk : (N : k) ≠ 0 := by
    simpa only [N, Nat.cast_pow] using pow_ne_zero n hℓ
  have hk' : (N : AlgebraicClosure k) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr hk
  have hu : IsUnit (N : Γ(Sₖ, ⊤)) := by
    simpa using hk.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let B := Q.D.B
  let r := Q.reverse
  let f : B ⟶ WB.dual P := r ≫ lam ≫ WB.map P W r
  have hr (x : Tate.Level B Tₖ N) : Tate.levelMap Tₖ r N x ∈ M := by
    apply (Q.level_map_eq_zero_iff _).mp
    change Tate.levelMap Tₖ Q.D.q N (Tate.levelMap Tₖ r N x) = 0
    rw [← Tate.levelMap_comp, Q.reverse_q]
    exact Tate.levelMap_nsmul_self Tₖ (𝟙 B) N x
  have hz (y : Tate.Level B Tₖ N) : Tate.levelMap Tₖ f N y = 0 := by
    apply (geometricFiniteWeilNondegeneracy P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      compatibility Sₖ B WB.hasDual WB.geometry WB.inverseBundle WB.evaluation
      (AlgebraicClosure k) sₖ N hk').2
    intro x
    have h := finiteWeilLevelBilinearMap_levelMap P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability WB.hasDual
      W.hasDual WB.inverseBundle WB.evaluation W.inverseBundle W.evaluation r N Tₖ x
      (Tate.levelMap Tₖ lam N (Tate.levelMap Tₖ r N y))
    have he : Tate.levelMap Tₖ f N y =
        Tate.levelMap Tₖ (WB.map P W r) N (Tate.levelMap Tₖ lam N (Tate.levelMap Tₖ r N y)) := by
      dsimp only [f]
      rw [Tate.levelMap_comp, Tate.levelMap_comp]
    rw [he]
    exact h.symm.trans (hM _ (hr x) _ (hr y))
  have hker := Tate.kernel_comp_eq_one_of_levelMap_eq_zero
    torsionFiniteEtale sₖ f N hN hu hz
  let hisog := multiplication_isIsogeny_of_isUnit B N hu
  let mu : B ⟶ WB.dual P :=
    Additive.ofMul (GroupScheme.IsogenyFactorization.lift hisog (groupHom f) hker)
  refine ⟨mu, ?_⟩
  have hfac : (N • 𝟙 B) ≫ mu = f := by
    apply Additive.toMul.injective
    change groupHom (N • 𝟙 B) ≫ groupHom mu = groupHom f
    rw [Tate.groupHom_nsmul_id]
    exact GroupScheme.IsogenyFactorization.fac hisog (groupHom f) hker
  simpa only [Preadditive.nsmul_comp, Category.id_comp] using hfac

/-- The reverse map of the quotient at an invertible level is a finite
étale isogeny. -/
theorem TatePrimeQuotient.reverse_isogeny_etale (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) (n : ℕ)
    {M : Submodule ℤ_[ℓ] (Tate.PrimeAdic.Level A Tₖ ℓ n)}
    (Q : TatePrimeQuotient A ℓ n M) :
    IsIsogeny Q.reverse ∧ Etale (hom Q.reverse) := by
  have hN : 0 < ℓ ^ n := pow_pos (Fact.out : ℓ.Prime).pos n
  have hℓu : IsUnit (ℓ : Γ(Sₖ, ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let d := Q.D.inverseData (ℓ ^ n) Q.annihilated hN
  have hpos : 0 < d.multiple := Int.natCast_pos.mpr hN
  have hu : IsUnit (d.multiple : Γ(Sₖ, ⊤)) := by
    change IsUnit (((ℓ ^ n : ℕ) : ℤ) : Γ(Sₖ, ⊤))
    rw [Int.cast_natCast, Nat.cast_pow]
    exact hℓu.pow n
  exact (integralInverseData_finiteEtaleIsogenies d hpos hu).2.2

/-- Isotropy of the prescribed level subgroup allows the pullback of the
Mumford polarization to be divided into a polarization of the quotient. -/
theorem TatePrimeQuotient.exists_polarization_of_isotropic (P : Prerequisites.{u})
    (compatibility : RelativeFiniteWeilTransitionStatement.{u})
    (W : DualWitness A) (L : LineBundle A.X.left) (hL : L.IsAmple)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (n : ℕ)
    {M : Submodule ℤ_[ℓ] (Tate.PrimeAdic.Level A Tₖ ℓ n)}
    (Q : TatePrimeQuotient A ℓ n M) (WB : DualWitness Q.D.B)
    (hM : ∀ x ∈ M, ∀ y ∈ M, tateFiniteWeilForm P W
      (lineBundleMumford P A W L) (ℓ ^ n) x y = 0) :
    ∃ mu : Q.D.B ⟶ WB.dual P, WB.IsPolarization P mu ∧
      ℓ ^ n • mu = Q.reverse ≫ lineBundleMumford P A W L ≫ WB.map P W Q.reverse := by
  obtain ⟨mu, hmu⟩ := Q.exists_nsmul_eq_pullback P compatibility W
    (lineBundleMumford P A W L) ℓ hℓ n WB hM
  have : IsFinite (hom Q.reverse) := (Q.reverse_isogeny_etale ℓ hℓ n).1.1
  let LB := (LineBundle.pullback (hom Q.reverse)).obj L
  have hLB : LB.IsAmple := affinePullbackAmple (hom Q.reverse) L hL
  refine ⟨mu, ?_, hmu⟩
  apply isPolarization_of_nsmul_mumford P Q.D.B algebraicallyClosedFieldPolarizationDivision
    WB mu (ℓ ^ n) (pow_pos (Fact.out : ℓ.Prime).pos n) LB
    (geometricallyAmpleBundle_of_field Q.D.B LB hLB)
  exact hmu.trans (lineBundleMumford_homPullback P W WB Q.reverse L).symm

end Langlands.AbelianVariety

#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.lineBundleMumford_homPullback
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.geometricallyAmpleBundle_of_field
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.lineBundleMumford_isPolarization_overField
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.exists_nsmul_eq_pullback
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.reverse_isogeny_etale
#print axioms Langlands.AbelianVariety.TatePrimeQuotient.exists_polarization_of_isotropic
