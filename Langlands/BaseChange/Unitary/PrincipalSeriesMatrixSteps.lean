import Langlands.BaseChange.Unitary.PrincipalSeriesElementaryFactors
import Langlands.BaseChange.Unitary.PrincipalSeriesElementaryProducts
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup

/-! # Spherical induction in a matrix chart

See `PrincipalSeriesMatrixSteps.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open PrincipalSeries PrincipalSeries.BorelData

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n} [LinearOrder C.unitary.W]
  {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {B : BorelData G} (M : C.MatrixChart B) {T : TorusCoordinates B} {R : RootData T}
  {P : Option (StandardLeviShape C.unitary)}

namespace MatrixChart

/-- The permutation representatives, product of radicals and integral needed for
an elementary left factor in a matrix chart. -/
def HasElementarySteps (P : Option (StandardLeviShape C.unitary)) (R : RootData T)
    (hB : B.IsIwasawa) : Prop :=
  ∀ (e : C.MatrixEntry), C.IsElementaryEntry e → C.IsPositiveEntry P e →
  ∀ j : Fin R.count, R.root j = M.entryWeightHom T e →
  ∀ τ ρ : C.unitary.W → Equiv.Perm (Fin n), C.IsMirrorFamily τ → C.IsMirrorFamily ρ →
    τ = C.entryReflectionFamily e → C.Reverses (τ * ρ)⁻¹ e →
    (∀ Q ∈ P, ∀ w i, (Q.blocks w).coordinateBlock (ρ w i) = (Q.blocks w).coordinateBlock i) →
    ∃ x y s : B.WeylRepresentative,
      M.model.weylPerm x.classOf = τ * ρ ∧ M.model.weylPerm s.classOf = τ ∧
      x.element = s.element * y.element ∧ HasRadicalProduct x y s ∧
      ∀ χ : B.UnramifiedCharacter, ‖R.z χ j‖ < 1 →
        hB.HasSphericalIntegral s χ (R.rankOneC j (R.z χ j))

theorem exists_sphericalStep (hR : C.HasMatrixRootData T R M.incl P)
    (hb : M.PreservesBlocks P) (D : C.EntryDegrees T.q) {hB : B.IsIwasawa}
    (H : M.HasElementarySteps P R hB) (x : B.W) (hx : x ≠ 1) :
    ∃ (a b s : B.WeylRepresentative) (i j : Fin R.count),
      a.classOf = x ∧ hB.SphericalStep R a b s i j := by
  obtain ⟨e, he, hp, hd⟩ := M.exists_left_descent hb hx
  obtain ⟨j, hj⟩ := (M.exists_root_iff_of_positive R hR hp.1).mpr hp.2
  let τ := C.entryReflectionFamily e
  let ρ := τ⁻¹ * M.model.weylPerm x
  have hτ : C.IsMirrorFamily τ := C.isMirrorFamily_entryReflectionFamily e he.lt.ne hp.2
  have hρ : C.IsMirrorFamily ρ := IsMirrorFamily.mul C (IsMirrorFamily.inv C hτ)
    (M.isMirrorFamily_weylPerm x)
  have heq : τ * ρ = M.model.weylPerm x := mul_inv_cancel_left _ _
  have hrev : C.Reverses (τ * ρ)⁻¹ e := by
    rw [heq, Reverses, Pi.inv_apply, ← M.weylPerm_inv]
    exact hd
  have hbl (Q) (hQ : Q ∈ P) (w i) :
      (Q.blocks w).coordinateBlock (ρ w i) = (Q.blocks w).coordinateBlock i := by
    have h := C.entryReflectionFamily_preserves_blocks hp.1 Q hQ w (ρ w i)
    change (Q.blocks w).coordinateBlock ((τ * ρ) w i) = _ at h
    rw [heq, hb x Q hQ] at h
    exact h.symm
  obtain ⟨a, b, s, ha, hs, hab, hprod, hint⟩ := H e he hp.1 j hj τ ρ hτ hρ rfl hrev hbl
  have ha' := M.model.weylPerm_injective (ha.trans heq)
  have hx' : s.classOf * b.classOf = x := by
    rw [← ha']
    simp only [WeylRepresentative.classOf, hab, QuotientGroup.mk_mul]
  obtain ⟨i, hi, hk⟩ := M.mapsRoot_elementary hR hb D he hj hs
    (x := b.classOf) (by rw [hx']; exact hd)
  exact ⟨a, b, s, i, j, ha', hab, M.inversions_elementary hR he hj hs, hi, hk, hint, hprod⟩

theorem sphericalCFunctionStatement [SecondCountableTopology G]
    (hR : C.HasMatrixRootData T R M.incl P) (hb : M.PreservesBlocks P) (D : C.EntryDegrees T.q)
    (hB : B.IsIwasawa) (hM : B.borel.M ≤ Subgroup.normalizer B.opposite)
    (hbot : B.borel.U ⊓ B.opposite = ⊥)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (H : M.HasElementarySteps P R hB) : B.SphericalCFunctionStatement R := by
  obtain ⟨t, ht⟩ := M.exists_regularPositive hR
  refine hB.sphericalCFunctionStatement_of_steps M.model R hM hbot ht ?_
    (M.exists_sphericalStep hR hb D H)
  intro m
  apply Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups
  exact Aubert.General.IntegralIdentification.isLimitOfCompactSubgroups_of_le
    (fun _ hu => hu.1) (B.isClosed_intertwiningRadical m) hlim

end MatrixChart

variable (C)

theorem full_hasElementarySteps (h2 : IsUnit (2 : S))
    {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}
    (D : C.EntryDegrees T.q) (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none) :
    (C.fullMatrixChart h2).HasElementarySteps none R (C.principalSeriesBorel_isIwasawa h2) := by
  intro e he hp j hj τ ρ hτ hρ hs hx _
  have hτ' := (C.weylPerm_permRepresentative h2 hτ).trans hs
  refine ⟨C.permRepresentative (IsMirrorFamily.mul C hτ hρ), C.permRepresentative hρ,
    C.permRepresentative hτ, C.weylPerm_permRepresentative h2 _,
    C.weylPerm_permRepresentative h2 _, Subtype.ext (C.permElement_mul hτ hρ),
    he.radicalProduct hτ hρ hs hx (he.factorsRadical hτ hs), ?_⟩
  intro χ hχ
  exact (C.fullMatrixChart h2).hasSphericalIntegral_elementary hR D h2 he hp hj hτ hs χ _
    (hasCorootParameter_full h2 R he hτ' hj χ) hχ

omit [LinearOrder C.unitary.W] in
theorem full_sphericalCFunction (h2 : IsUnit (2 : S)) {q : ℕ} (hq : 1 < q) (D : C.EntryDegrees q) :
    C.ForMatrixRootData C.principalSeriesBorel (MonoidHom.id C.T) none q
      (fun _ R => C.principalSeriesBorel.SphericalCFunctionStatement R) := by
  let _ := LinearOrder.lift' (Finite.exists_equiv_fin C.unitary.W).choose_spec.some
    (Finite.exists_equiv_fin C.unitary.W).choose_spec.some.injective
  refine ⟨C.exists_full_matrixRootData h2 hq D, ?_⟩
  intro T R hq' hR
  subst q
  exact (C.fullMatrixChart h2).sphericalCFunctionStatement hR (fun _ Q hQ => by cases hQ) D
    (C.principalSeriesBorel_isIwasawa h2) (C.principalSeriesBorel_le_normalizer_opposite h2)
    C.N_inf_oppositeRadical (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
    (C.full_hasElementarySteps h2 D hR)

end Langlands.BaseChange.Unitary.SimilitudeModel
