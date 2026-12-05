import Langlands.Covering.BrylinskiDeligne.SplitCoverTorusBaseChange
import Langlands.Covering.BrylinskiDeligne.FundamentalExtension
import Langlands.GroupTheory.ExtensionFunctoriality

/-! # Base change of a Brylinski–Deligne lattice datum

Let `K / k` be a field extension, `p` a split pinning of a group `G` over `k` and
`pK : p.BaseChange K` a base change of `p`, with the identification `Y ≃ Y'` of cocharacter
lattices of `SplitPinning.BaseChange.cocharacterEquiv`. A lattice datum `(Q, 𝓔, f)` for `p` is
carried to the lattice datum `(Q_K, 𝓔_K, f_K)` for the base-changed pinning:

* `𝓔_K` is the push-out of `kˣ → 𝓔 → Y` along `kˣ → Kˣ`, pulled back along `Y' ≃ Y`;
* its commutator is the sign of the polarization of `Q_K = Q ∘ (Y' ≃ Y)`;
* the comparison `f_K` sends the distinguished lift of each simple coroot of the base-changed
  pinning to the image of the value of `f` at the distinguished lift of the corresponding simple
  coroot of `p`.

`LatticeDatum.baseChangeHom` is the homomorphism `𝓔 → 𝓔_K`, equal to `kˣ → Kˣ` on the kernels and
lying over `Y ≃ Y'`; `simplyConnectedBaseChange` is the homomorphism `E_{Q_sc} → E_{Q_K,sc}` of
the rigidified extensions of the coroot lattices, and the comparisons commute with them.

For a positive integer `n` the identification `Y ≃ Y'` restricts to `Y_{Q,n} ≃ Y_{Q_K,n}` and to
the sublattices of modified coroots, and the induced homomorphism of the abelian lattice
extensions `Fˣ/Fˣⁿ → E_{Q,n}/s_f(Y^sc_{Q,n}) → Y_{Q,n}/Y^sc_{Q,n}` of Gan–Gao (5.1) is
`kˣ/kˣⁿ → Kˣ/Kˣⁿ` on the kernels and the identification of the lattice quotients on the bases.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology
open scoped commutatorElement

set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

section Units

variable (k K : Type*) [Field k] [Field K] [Algebra k K]

/-- The homomorphism `kˣ → Kˣ` of a field extension, with values in the centre of `Kˣ`. -/
def unitsAlgebraMapCenter : kˣ →* Subgroup.center Kˣ :=
  (Units.map (algebraMap k K).toMonoidHom).codRestrict _ fun _ =>
    Subgroup.mem_center_iff.mpr fun g => mul_comm g _

@[simp] theorem coe_unitsAlgebraMapCenter (a : kˣ) :
    (unitsAlgebraMapCenter k K a : Kˣ) = Units.map (algebraMap k K).toMonoidHom a :=
  rfl

theorem units_map_algebraMap_negOne_zpow (m : ℤ) :
    Units.map (algebraMap k K).toMonoidHom ((-1 : kˣ) ^ m) = (-1 : Kˣ) ^ m := by
  rw [map_zpow]
  congr 1
  exact Units.ext (by simp)

variable (n : ℕ)

/-- The homomorphism `kˣ/kˣⁿ → Kˣ/Kˣⁿ` induced by `kˣ → Kˣ`. -/
def unitsModPowMap : UnitsModPow k n →* UnitsModPow K n :=
  QuotientGroup.map (unitsPow k n) (unitsPow K n) (Units.map (algebraMap k K).toMonoidHom)
    (unitsPow_le_unitsPowIn k n K)

@[simp] theorem unitsModPowMap_mk (a : kˣ) :
    unitsModPowMap k K n (QuotientGroup.mk' (unitsPow k n) a) =
      QuotientGroup.mk' (unitsPow K n) (Units.map (algebraMap k K).toMonoidHom a) :=
  rfl

end Units

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {p : SplitPinning G}
  (pK : p.BaseChange K)

section LatticeHoms

/-- The identification `Y → Y'` of cocharacter lattices, as a homomorphism of multiplicative
groups. -/
def baseChangeCocharacterHom :
    Multiplicative (cocharacterLattice p.torus) →*
      Multiplicative (cocharacterLattice pK.pinning.torus) :=
  AddMonoidHom.toMultiplicative pK.cocharacterEquiv.toLinearMap.toAddMonoidHom

/-- The inverse identification `Y' → Y` of cocharacter lattices, as a homomorphism of
multiplicative groups. -/
def baseChangeCocharacterInvHom :
    Multiplicative (cocharacterLattice pK.pinning.torus) →*
      Multiplicative (cocharacterLattice p.torus) :=
  AddMonoidHom.toMultiplicative pK.cocharacterEquiv.symm.toLinearMap.toAddMonoidHom

/-- The identification `Y_sc → Y'_sc` of coroot lattices, as a homomorphism of multiplicative
groups. -/
def baseChangeCorootHom :
    Multiplicative (CorootLattice p) →* Multiplicative (CorootLattice pK.pinning) :=
  AddMonoidHom.toMultiplicative pK.corootLatticeEquiv.toLinearMap.toAddMonoidHom

@[simp] theorem baseChangeCocharacterHom_apply (y : Multiplicative (cocharacterLattice p.torus)) :
    baseChangeCocharacterHom pK y = Multiplicative.ofAdd (pK.cocharacterEquiv y.toAdd) :=
  rfl

@[simp] theorem baseChangeCocharacterInvHom_apply
    (y : Multiplicative (cocharacterLattice pK.pinning.torus)) :
    baseChangeCocharacterInvHom pK y = Multiplicative.ofAdd (pK.cocharacterEquiv.symm y.toAdd) :=
  rfl

@[simp] theorem baseChangeCorootHom_apply (y : Multiplicative (CorootLattice p)) :
    baseChangeCorootHom pK y = Multiplicative.ofAdd (pK.corootLatticeEquiv y.toAdd) :=
  rfl

theorem corootLatticeHom_baseChangeCorootHom (y : Multiplicative (CorootLattice p)) :
    corootLatticeHom pK.pinning (baseChangeCorootHom pK y) =
      baseChangeCocharacterHom pK (corootLatticeHom p y) :=
  rfl

end LatticeHoms

section SimplyConnected

variable (Q : WeylInvariantQuadraticForm p)

/-- The restricted polarization of the base-changed form corresponds to that of `Q` under the
identification of coroot lattices. -/
@[simp] theorem corootPolarization_baseChange (x y : CorootLattice p) :
    corootPolarization pK.pinning (Q.baseChange pK).form (pK.corootLatticeEquiv x)
        (pK.corootLatticeEquiv y) = corootPolarization p Q.form x y := by
  rw [corootPolarization_apply, corootPolarization_apply,
    SplitPinning.BaseChange.corootLatticeInclusion_corootLatticeEquiv,
    SplitPinning.BaseChange.corootLatticeInclusion_corootLatticeEquiv,
    WeylInvariantQuadraticForm.polarization_baseChange_cocharacterEquiv]

theorem simplyConnectedBaseChange_commutator (i j : p.base.support) :
    ⁅simpleCorootLift pK.pinning (corootPolarization pK.pinning (Q.baseChange pK).form)
        (pK.simpleEquiv.symm i),
      simpleCorootLift pK.pinning (corootPolarization pK.pinning (Q.baseChange pK).form)
        (pK.simpleEquiv.symm j)⁆ =
      ((simplyConnectedGroupExtension pK.pinning (Q.baseChange pK).form).inl.comp
        (Units.map (algebraMap k K).toMonoidHom))
        ((-1 : kˣ) ^ corootPolarization p Q.form (simpleCorootBasis p i) (simpleCorootBasis p j)) := by
  rw [simpleCorootLift_commutator pK.pinning _
      (corootPolarization_isSymm pK.pinning (Q.baseChange pK).form)
      (corootPolarization_even pK.pinning (Q.baseChange pK).form),
    MonoidHom.comp_apply, units_map_algebraMap_negOne_zpow,
    ← pK.corootLatticeEquiv_simpleCorootBasis, ← pK.corootLatticeEquiv_simpleCorootBasis,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, corootPolarization_baseChange]

/-- The homomorphism `E_{Q_sc} → E_{Q_K,sc}` of the rigidified extensions of the coroot lattices:
`kˣ → Kˣ` on the coefficients, sending the distinguished lift of each simple coroot of `p` to
the distinguished lift of the corresponding simple coroot of the base-changed pinning. -/
def simplyConnectedBaseChange :
    SimplyConnectedLatticeExtension p Q.form →*
      SimplyConnectedLatticeExtension pK.pinning (Q.baseChange pK).form :=
  rigidifiedCorootLift p (corootPolarization p Q.form)
    ((simplyConnectedGroupExtension pK.pinning (Q.baseChange pK).form).inl.comp
      (Units.map (algebraMap k K).toMonoidHom))
    (by
      rintro _ ⟨a, rfl⟩
      exact rigidifiedCoroot_central pK.pinning _ ⟨_, rfl⟩)
    (fun i => simpleCorootLift pK.pinning (corootPolarization pK.pinning (Q.baseChange pK).form)
      (pK.simpleEquiv.symm i))
    (simplyConnectedBaseChange_commutator pK Q)

@[simp] theorem simplyConnectedBaseChange_inl (a : kˣ) :
    simplyConnectedBaseChange pK Q ((simplyConnectedGroupExtension p Q.form).inl a) =
      (simplyConnectedGroupExtension pK.pinning (Q.baseChange pK).form).inl
        (Units.map (algebraMap k K).toMonoidHom a) :=
  rigidifiedCorootLift_inl _ _ _ _ _ _ a

@[simp] theorem simplyConnectedBaseChange_simpleCorootLift (i : pK.pinning.base.support) :
    simplyConnectedBaseChange pK Q
        (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i)) =
      simpleCorootLift pK.pinning (corootPolarization pK.pinning (Q.baseChange pK).form) i := by
  rw [simplyConnectedBaseChange, rigidifiedCorootLift_simpleCorootLift, Equiv.symm_apply_apply]

/-- The homomorphism of rigidified extensions lies over the identification of coroot
lattices. -/
theorem rightHom_simplyConnectedBaseChange (x : SimplyConnectedLatticeExtension p Q.form) :
    (simplyConnectedGroupExtension pK.pinning (Q.baseChange pK).form).rightHom
        (simplyConnectedBaseChange pK Q x) =
      baseChangeCorootHom pK ((simplyConnectedGroupExtension p Q.form).rightHom x) := by
  have h : (simplyConnectedGroupExtension pK.pinning (Q.baseChange pK).form).rightHom.comp
        (simplyConnectedBaseChange pK Q) =
      (baseChangeCorootHom pK).comp (simplyConnectedGroupExtension p Q.form).rightHom := by
    apply rigidifiedCoroot_hom_ext
    · ext a
      simp only [MonoidHom.comp_apply, simplyConnectedBaseChange_inl, GroupExtension.rightHom_inl,
        map_one]
    · intro i
      obtain ⟨i', rfl⟩ := pK.simpleEquiv.surjective i
      simp only [MonoidHom.comp_apply, simplyConnectedBaseChange_simpleCorootLift,
        simpleCorootLift_projection, baseChangeCorootHom_apply, toAdd_ofAdd,
        SplitPinning.BaseChange.corootLatticeEquiv_simpleCorootBasis]
  exact DFunLike.congr_fun h x

end SimplyConnected

section CongruenceLattices

variable (Q : WeylInvariantQuadraticForm p) (n : ℕ)

theorem cocharacterEquiv_mem_congruenceLattice_iff (y : cocharacterLattice p.torus) :
    pK.cocharacterEquiv y ∈ congruenceLattice (polarization (Q.baseChange pK).form) n ↔
      y ∈ congruenceLattice (polarization Q.form) n := by
  simp only [mem_congruenceLattice]
  constructor
  · intro h z
    simpa only [WeylInvariantQuadraticForm.polarization_baseChange_cocharacterEquiv] using
      h (pK.cocharacterEquiv z)
  · intro h z
    obtain ⟨z, rfl⟩ := pK.cocharacterEquiv.surjective z
    simpa only [WeylInvariantQuadraticForm.polarization_baseChange_cocharacterEquiv] using h z

/-- The identification `Y ≃ Y'` carries `Y_{Q,n}` onto `Y'_{Q_K,n}`. -/
theorem map_congruenceLattice :
    (congruenceLattice (polarization Q.form) n).map pK.cocharacterEquiv.toLinearMap =
      congruenceLattice (polarization (Q.baseChange pK).form) n := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (cocharacterEquiv_mem_congruenceLattice_iff pK Q n y).2 hy
  · intro hz
    obtain ⟨y, rfl⟩ := pK.cocharacterEquiv.surjective z
    exact ⟨y, (cocharacterEquiv_mem_congruenceLattice_iff pK Q n y).1 hz, rfl⟩

/-- The identification `Y_{Q,n} ≃ Y'_{Q_K,n}` of congruence lattices. -/
def congruenceLatticeBaseChange :
    congruenceLattice (polarization Q.form) n ≃ₗ[ℤ]
      congruenceLattice (polarization (Q.baseChange pK).form) n :=
  pK.cocharacterEquiv.ofSubmodules _ _ (map_congruenceLattice pK Q n)

@[simp] theorem coe_congruenceLatticeBaseChange (y : congruenceLattice (polarization Q.form) n) :
    (congruenceLatticeBaseChange pK Q n y : cocharacterLattice pK.pinning.torus) =
      pK.cocharacterEquiv y :=
  rfl

/-- The scale `n / gcd(n, Q(α^∨))` of a coroot of the base-changed pinning is that of the
corresponding coroot of `p`. -/
theorem corootScale_baseChange (m : ℤ) (i : pK.pinning.rootIndex) :
    Dual.corootScale pK.pinning.rootDatum (Q.baseChange pK).form m i =
      Dual.corootScale p.rootDatum Q.form m (pK.indexEquiv i) := by
  unfold Dual.corootScale
  rw [WeylInvariantQuadraticForm.baseChange_form_apply,
    SplitPinning.BaseChange.cocharacterEquiv_symm_coroot]

theorem modifiedCorootScale_baseChange (i : pK.pinning.rootIndex) :
    modifiedCorootScale (Q.baseChange pK) n i = modifiedCorootScale Q n (pK.indexEquiv i) := by
  rw [modifiedCorootScale, modifiedCorootScale, corootScale_baseChange]

variable [NeZero n]

/-- The identification of congruence lattices carries modified coroots to modified coroots. -/
theorem congruenceLatticeBaseChange_modifiedCoroot (i : pK.pinning.rootIndex) :
    congruenceLatticeBaseChange pK Q n (modifiedCoroot Q n (pK.indexEquiv i)) =
      modifiedCoroot (Q.baseChange pK) n i := by
  apply Subtype.ext
  rw [coe_congruenceLatticeBaseChange, coe_modifiedCoroot, coe_modifiedCoroot, map_nsmul,
    SplitPinning.BaseChange.cocharacterEquiv_coroot, modifiedCorootScale_baseChange]

/-- The identification of congruence lattices carries `Y^sc_{Q,n}` onto `Y'^sc_{Q_K,n}`. -/
theorem map_modifiedCorootLattice :
    (modifiedCorootLattice Q n).map (congruenceLatticeBaseChange pK Q n).toLinearMap =
      modifiedCorootLattice (Q.baseChange pK) n := by
  rw [modifiedCorootLattice, modifiedCorootLattice, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨pK.indexEquiv.symm i, ?_⟩
    rw [← congruenceLatticeBaseChange_modifiedCoroot, Equiv.apply_symm_apply]
    rfl
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨pK.indexEquiv i, rfl⟩, congruenceLatticeBaseChange_modifiedCoroot pK Q n i⟩

/-- The identification `Y^sc_{Q,n} ≃ Y'^sc_{Q_K,n}` of the modified coroot lattices. -/
def modifiedCorootLatticeBaseChange :
    modifiedCorootLattice Q n ≃ₗ[ℤ] modifiedCorootLattice (Q.baseChange pK) n :=
  (congruenceLatticeBaseChange pK Q n).ofSubmodules _ _ (map_modifiedCorootLattice pK Q n)

@[simp] theorem coe_modifiedCorootLatticeBaseChange (y : modifiedCorootLattice Q n) :
    (modifiedCorootLatticeBaseChange pK Q n y : congruenceLattice
      (polarization (Q.baseChange pK).form) n) = congruenceLatticeBaseChange pK Q n y :=
  rfl

theorem modifiedCorootLatticeBaseChange_modifiedSimpleCorootBasis
    (i : pK.pinning.base.support) :
    modifiedCorootLatticeBaseChange pK Q n (modifiedSimpleCorootBasis Q n (pK.simpleEquiv i)) =
      modifiedSimpleCorootBasis (Q.baseChange pK) n i := by
  apply Subtype.ext
  rw [coe_modifiedCorootLatticeBaseChange, coe_modifiedSimpleCorootBasis,
    coe_modifiedSimpleCorootBasis, SplitPinning.BaseChange.coe_simpleEquiv,
    congruenceLatticeBaseChange_modifiedCoroot]

/-- The identification `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}` of the lattice
quotients. -/
def latticeQuotientBaseChange :
    (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n) ≃ₗ[ℤ]
      (congruenceLattice (polarization (Q.baseChange pK).form) n ⧸
        modifiedCorootLattice (Q.baseChange pK) n) :=
  Submodule.Quotient.equiv _ _ (congruenceLatticeBaseChange pK Q n)
    (map_modifiedCorootLattice pK Q n)

@[simp] theorem latticeQuotientBaseChange_mk (y : congruenceLattice (polarization Q.form) n) :
    latticeQuotientBaseChange pK Q n (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (congruenceLatticeBaseChange pK Q n y) :=
  rfl

/-- The identification of congruence lattices, as a homomorphism of multiplicative groups. -/
def congruenceLatticeBaseChangeHom :
    Multiplicative (congruenceLattice (polarization Q.form) n) →*
      Multiplicative (congruenceLattice (polarization (Q.baseChange pK).form) n) :=
  AddMonoidHom.toMultiplicative (congruenceLatticeBaseChange pK Q n).toLinearMap.toAddMonoidHom

/-- The identification of modified coroot lattices, as a homomorphism of multiplicative
groups. -/
def modifiedCorootLatticeBaseChangeHom :
    Multiplicative (modifiedCorootLattice Q n) →*
      Multiplicative (modifiedCorootLattice (Q.baseChange pK) n) :=
  AddMonoidHom.toMultiplicative (modifiedCorootLatticeBaseChange pK Q n).toLinearMap.toAddMonoidHom

/-- The identification of the lattice quotients, as a homomorphism of multiplicative groups. -/
def latticeQuotientBaseChangeHom :
    Multiplicative (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n) →*
      Multiplicative (congruenceLattice (polarization (Q.baseChange pK).form) n ⧸
        modifiedCorootLattice (Q.baseChange pK) n) :=
  AddMonoidHom.toMultiplicative (latticeQuotientBaseChange pK Q n).toLinearMap.toAddMonoidHom

omit [NeZero n] in
@[simp] theorem congruenceLatticeBaseChangeHom_apply
    (y : Multiplicative (congruenceLattice (polarization Q.form) n)) :
    congruenceLatticeBaseChangeHom pK Q n y =
      Multiplicative.ofAdd (congruenceLatticeBaseChange pK Q n y.toAdd) :=
  rfl

@[simp] theorem modifiedCorootLatticeBaseChangeHom_apply
    (y : Multiplicative (modifiedCorootLattice Q n)) :
    modifiedCorootLatticeBaseChangeHom pK Q n y =
      Multiplicative.ofAdd (modifiedCorootLatticeBaseChange pK Q n y.toAdd) :=
  rfl

@[simp] theorem latticeQuotientBaseChangeHom_apply
    (y : Multiplicative (congruenceLattice (polarization Q.form) n ⧸ modifiedCorootLattice Q n)) :
    latticeQuotientBaseChangeHom pK Q n y =
      Multiplicative.ofAdd (latticeQuotientBaseChange pK Q n y.toAdd) :=
  rfl

omit [NeZero n] in
theorem congruenceLatticeHom_congruenceLatticeBaseChangeHom
    (y : Multiplicative (congruenceLattice (polarization Q.form) n)) :
    congruenceLatticeHom (Q.baseChange pK) n (congruenceLatticeBaseChangeHom pK Q n y) =
      baseChangeCocharacterHom pK (congruenceLatticeHom Q n y) :=
  rfl

theorem modifiedCorootQuotientHom_congruenceLatticeBaseChangeHom
    (y : Multiplicative (congruenceLattice (polarization Q.form) n)) :
    modifiedCorootQuotientHom (Q.baseChange pK) n (congruenceLatticeBaseChangeHom pK Q n y) =
      latticeQuotientBaseChangeHom pK Q n (modifiedCorootQuotientHom Q n y) :=
  rfl

omit [NeZero n] in
/-- The image of the lift `s_{Q_sc}(α_{Q,n}^∨)` of a modified simple coroot of `p` is the
corresponding lift for the base-changed pinning and form. -/
theorem simplyConnectedBaseChange_modifiedSimpleCorootLift (i : pK.pinning.base.support) :
    simplyConnectedBaseChange pK Q (modifiedSimpleCorootLift Q n (pK.simpleEquiv i)) =
      modifiedSimpleCorootLift (Q.baseChange pK) n i := by
  rw [modifiedSimpleCorootLift, modifiedSimpleCorootLift, map_mul, map_pow,
    simplyConnectedBaseChange_simpleCorootLift, simplyConnectedBaseChange_inl,
    units_map_algebraMap_negOne_zpow, modifiedCorootScale_baseChange,
    WeylInvariantQuadraticForm.baseChange_form_apply,
    SplitPinning.BaseChange.cocharacterEquiv_symm_coroot]
  rfl

end CongruenceLattices

namespace LatticeDatum

variable {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E] (𝔈 : LatticeDatum p Q E)

section Pushout

variable (K) in
/-- The push-out `Kˣ → 𝓔 ⊔_{kˣ} Kˣ → Y` of the extension of a lattice datum along `kˣ → Kˣ`. -/
abbrev unitsPushout :
    GroupExtension Kˣ (CentralPushout 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K))
      (Multiplicative (cocharacterLattice p.torus)) :=
  centralPushoutExtension 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)

variable (K) in
/-- The commutator in the push-out is the sign of the polarization of `Q`, now in `Kˣ`. -/
theorem unitsPushout_commutator
    (z z' : CentralPushout 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)) :
    ⁅z, z'⁆ = (𝔈.unitsPushout K).inl ((-1 : Kˣ) ^ polarization Q.form
      ((𝔈.unitsPushout K).rightHom z).toAdd ((𝔈.unitsPushout K).rightHom z').toAdd) := by
  obtain ⟨⟨c, e⟩, rfl⟩ := QuotientGroup.mk'_surjective
    (centralPushoutRelation 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)) z
  obtain ⟨⟨c', e'⟩, rfl⟩ := QuotientGroup.mk'_surjective
    (centralPushoutRelation 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)) z'
  have hprod : ⁅((c, e) : Kˣ × E), (c', e')⁆ = ((1 : Kˣ), ⁅e, e'⁆) :=
    Prod.ext (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm c c')) rfl
  rw [← map_commutatorElement, hprod, 𝔈.commutator]
  have h : centralPushoutFromOld 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)
        (𝔈.extension.inl ((-1 : kˣ) ^ polarization Q.form (𝔈.extension.rightHom e).toAdd
          (𝔈.extension.rightHom e').toAdd)) =
      centralPushoutInl 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)
        (Units.map (algebraMap k K).toMonoidHom ((-1 : kˣ) ^ polarization Q.form
          (𝔈.extension.rightHom e).toAdd (𝔈.extension.rightHom e').toAdd)) :=
    (DFunLike.congr_fun
      (centralPushout_agree 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)) _).symm
  change centralPushoutFromOld 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)
      (𝔈.extension.inl _) =
    centralPushoutInl 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)
      ((-1 : Kˣ) ^ polarization Q.form (𝔈.extension.rightHom e).toAdd
        (𝔈.extension.rightHom e').toAdd)
  rw [h, units_map_algebraMap_negOne_zpow]

end Pushout

section BaseChange

/-- The group of the base-changed lattice datum: the push-out along `kˣ → Kˣ`, pulled back along
`Y' ≃ Y`. -/
abbrev BaseChangeCarrier : Type _ :=
  Pullback (𝔈.unitsPushout K).rightHom (baseChangeCocharacterInvHom pK)

/-- The extension `Kˣ → 𝓔_K → Y'` of the base-changed lattice datum. -/
def baseChangeExtension :
    GroupExtension Kˣ (𝔈.BaseChangeCarrier pK)
      (Multiplicative (cocharacterLattice pK.pinning.torus)) :=
  pullbackExtension (𝔈.unitsPushout K) (baseChangeCocharacterInvHom pK)

theorem baseChangeExtension_central :
    (𝔈.baseChangeExtension pK).inl.range ≤ Subgroup.center (𝔈.BaseChangeCarrier pK) :=
  pullbackExtension_central _ _
    (centralPushoutExtension_central _ _ _ fun a b => mul_comm a b)

/-- The commutator of the base-changed extension is the sign of the polarization of the
base-changed form. -/
theorem baseChangeExtension_commutator (x y : 𝔈.BaseChangeCarrier pK) :
    ⁅x, y⁆ = (𝔈.baseChangeExtension pK).inl ((-1 : Kˣ) ^ polarization (Q.baseChange pK).form
      ((𝔈.baseChangeExtension pK).rightHom x).toAdd
      ((𝔈.baseChangeExtension pK).rightHom y).toAdd) := by
  have hx : (𝔈.unitsPushout K).rightHom x.1.1 = baseChangeCocharacterInvHom pK x.1.2 :=
    x.property
  have hy : (𝔈.unitsPushout K).rightHom y.1.1 = baseChangeCocharacterInvHom pK y.1.2 :=
    y.property
  apply Subtype.ext
  apply Prod.ext
  · change ⁅x.1.1, y.1.1⁆ = (𝔈.unitsPushout K).inl ((-1 : Kˣ) ^
      polarization (Q.baseChange pK).form x.1.2.toAdd y.1.2.toAdd)
    rw [unitsPushout_commutator, hx, hy, baseChangeCocharacterInvHom_apply,
      baseChangeCocharacterInvHom_apply, toAdd_ofAdd, toAdd_ofAdd,
      ← WeylInvariantQuadraticForm.polarization_baseChange_cocharacterEquiv pK Q,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · change ⁅x.1.2, y.1.2⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- The homomorphism `𝓔 → 𝓔_K`: the class of `e` in the push-out, over the image of its
projection under `Y ≃ Y'`. -/
def baseChangeHom : E →* 𝔈.BaseChangeCarrier pK :=
  pullbackLift (𝔈.unitsPushout K).rightHom (baseChangeCocharacterInvHom pK)
    (centralPushoutFromOld 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K))
    ((baseChangeCocharacterHom pK).comp 𝔈.extension.rightHom)
    (MonoidHom.ext fun e => by
      change 𝔈.extension.rightHom e = Multiplicative.ofAdd
        (pK.cocharacterEquiv.symm (pK.cocharacterEquiv (𝔈.extension.rightHom e).toAdd))
      rw [LinearEquiv.symm_apply_apply]
      rfl)

@[simp] theorem baseChangeExtension_rightHom_baseChangeHom (e : E) :
    (𝔈.baseChangeExtension pK).rightHom (𝔈.baseChangeHom pK e) =
      baseChangeCocharacterHom pK (𝔈.extension.rightHom e) :=
  rfl

/-- On the kernels the homomorphism `𝓔 → 𝓔_K` is `kˣ → Kˣ`. -/
@[simp] theorem baseChangeHom_inl (a : kˣ) :
    𝔈.baseChangeHom pK (𝔈.extension.inl a) =
      (𝔈.baseChangeExtension pK).inl (Units.map (algebraMap k K).toMonoidHom a) := by
  apply Subtype.ext
  apply Prod.ext
  · change centralPushoutFromOld 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)
        (𝔈.extension.inl a) =
      centralPushoutInl 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)
        (Units.map (algebraMap k K).toMonoidHom a)
    exact (DFunLike.congr_fun
      (centralPushout_agree 𝔈.extension 𝔈.central (unitsAlgebraMapCenter k K)) a).symm
  · change baseChangeCocharacterHom pK (𝔈.extension.rightHom (𝔈.extension.inl a)) = 1
    rw [GroupExtension.rightHom_inl, map_one]

/-- The homomorphism of the pullbacks to the coroot lattices induced by `𝓔 → 𝓔_K` and the
identification of coroot lattices. -/
def corootPullbackBaseChange :
    Pullback 𝔈.extension.rightHom (corootLatticeHom p) →*
      Pullback (𝔈.baseChangeExtension pK).rightHom (corootLatticeHom pK.pinning) :=
  pullbackMap 𝔈.extension.rightHom (corootLatticeHom p) (𝔈.baseChangeExtension pK).rightHom
    (corootLatticeHom pK.pinning) (𝔈.baseChangeHom pK) (baseChangeCorootHom pK)
    (baseChangeCocharacterHom pK) (fun _ => rfl) (corootLatticeHom_baseChangeCorootHom pK)

@[simp] theorem corootPullbackBaseChange_val
    (z : Pullback 𝔈.extension.rightHom (corootLatticeHom p)) :
    (𝔈.corootPullbackBaseChange pK z).val = (𝔈.baseChangeHom pK z.1.1, baseChangeCorootHom pK z.1.2) :=
  rfl

theorem corootPullbackBaseChange_inl (a : kˣ) :
    𝔈.corootPullbackBaseChange pK ((pullbackExtension 𝔈.extension (corootLatticeHom p)).inl a) =
      (pullbackExtension (𝔈.baseChangeExtension pK) (corootLatticeHom pK.pinning)).inl
        (Units.map (algebraMap k K).toMonoidHom a) :=
  pullbackMap_inl (S := 𝔈.extension) (S' := 𝔈.baseChangeExtension pK)
    (f := corootLatticeHom p) (f' := corootLatticeHom pK.pinning) (u := 𝔈.baseChangeHom pK)
    (v := baseChangeCorootHom pK) (β := baseChangeCocharacterHom pK)
    (hf := corootLatticeHom_baseChangeCorootHom pK)
    (Units.map (algebraMap k K).toMonoidHom) (fun _ => rfl) (𝔈.baseChangeHom_inl pK) a

/-- The point of the pullback of `𝓔_K` to the coroot lattice over the simple coroot `i` of the
base-changed pinning: the image of the value of the comparison of `𝓔` at the distinguished lift
of the corresponding simple coroot of `p`. -/
def baseChangeCorootPoint (i : pK.pinning.base.support) :
    Pullback (𝔈.baseChangeExtension pK).rightHom (corootLatticeHom pK.pinning) :=
  𝔈.corootPullbackBaseChange pK
    (𝔈.comparison (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i)))

theorem baseChangeCorootPoint_commutator (i j : pK.pinning.base.support) :
    ⁅𝔈.baseChangeCorootPoint pK i, 𝔈.baseChangeCorootPoint pK j⁆ =
      (pullbackExtension (𝔈.baseChangeExtension pK) (corootLatticeHom pK.pinning)).inl
        ((-1 : Kˣ) ^ corootPolarization pK.pinning (Q.baseChange pK).form
          (simpleCorootBasis pK.pinning i) (simpleCorootBasis pK.pinning j)) := by
  rw [baseChangeCorootPoint, baseChangeCorootPoint, ← map_commutatorElement,
    ← map_commutatorElement,
    simpleCorootLift_commutator p _ (corootPolarization_isSymm p Q.form)
      (corootPolarization_even p Q.form), 𝔈.comparison.map_inl, corootPullbackBaseChange_inl,
    units_map_algebraMap_negOne_zpow, ← pK.corootLatticeEquiv_simpleCorootBasis,
    ← pK.corootLatticeEquiv_simpleCorootBasis, corootPolarization_baseChange]

/-- The comparison homomorphism of the base-changed lattice datum. -/
def baseChangeComparisonHom :
    SimplyConnectedLatticeExtension pK.pinning (Q.baseChange pK).form →*
      Pullback (𝔈.baseChangeExtension pK).rightHom (corootLatticeHom pK.pinning) :=
  rigidifiedCorootLift pK.pinning (corootPolarization pK.pinning (Q.baseChange pK).form)
    (pullbackExtension (𝔈.baseChangeExtension pK) (corootLatticeHom pK.pinning)).inl
    (pullbackExtension_central _ _ (𝔈.baseChangeExtension_central pK))
    (𝔈.baseChangeCorootPoint pK) (𝔈.baseChangeCorootPoint_commutator pK)

theorem rightHom_comp_baseChangeComparisonHom :
    (pullbackExtension (𝔈.baseChangeExtension pK) (corootLatticeHom pK.pinning)).rightHom.comp
        (𝔈.baseChangeComparisonHom pK) =
      (simplyConnectedGroupExtension pK.pinning (Q.baseChange pK).form).rightHom := by
  apply rigidifiedCoroot_hom_ext
  · rw [MonoidHom.comp_assoc, baseChangeComparisonHom, rigidifiedCorootLift_comp_inl,
      GroupExtension.rightHom_comp_inl, GroupExtension.rightHom_comp_inl]
  · intro i
    rw [MonoidHom.comp_apply, baseChangeComparisonHom, rigidifiedCorootLift_simpleCorootLift,
      simpleCorootLift_projection]
    change baseChangeCorootHom pK (𝔈.comparison
      (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i)) : Pullback _ _).1.2 = _
    have h := 𝔈.comparison.rightHom_map
      (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i))
    change (𝔈.comparison
      (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i)) : Pullback _ _).1.2 =
        _ at h
    rw [h, simpleCorootLift_projection, baseChangeCorootHom_apply, toAdd_ofAdd,
      SplitPinning.BaseChange.corootLatticeEquiv_simpleCorootBasis]

/-- The base change `(Q_K, 𝓔_K, f_K)` of a lattice datum along a base change of the pinning. -/
def baseChange : LatticeDatum pK.pinning (Q.baseChange pK) (𝔈.BaseChangeCarrier pK) where
  extension := 𝔈.baseChangeExtension pK
  commutator := 𝔈.baseChangeExtension_commutator pK
  comparison := GroupExtension.Equiv.ofMonoidHom (𝔈.baseChangeComparisonHom pK)
    (rigidifiedCorootLift_comp_inl _ _ _ _ _ _) (𝔈.rightHom_comp_baseChangeComparisonHom pK)

@[simp] theorem baseChange_extension : (𝔈.baseChange pK).extension = 𝔈.baseChangeExtension pK :=
  rfl

/-- The comparison of the base change at the distinguished lift of a simple coroot. -/
theorem baseChange_comparison_simpleCorootLift (i : pK.pinning.base.support) :
    (𝔈.baseChange pK).comparison
        (simpleCorootLift pK.pinning (corootPolarization pK.pinning (Q.baseChange pK).form) i) =
      𝔈.corootPullbackBaseChange pK
        (𝔈.comparison (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i))) :=
  rigidifiedCorootLift_simpleCorootLift pK.pinning
    (corootPolarization pK.pinning (Q.baseChange pK).form)
    (pullbackExtension (𝔈.baseChangeExtension pK) (corootLatticeHom pK.pinning)).inl
    (pullbackExtension_central _ _ (𝔈.baseChangeExtension_central pK))
    (𝔈.baseChangeCorootPoint pK) (𝔈.baseChangeCorootPoint_commutator pK) i

/-- The comparisons commute with the base-change homomorphisms:
`f_K ∘ (E_{Q_sc} → E_{Q_K,sc}) = (q^* 𝓔 → q^* 𝓔_K) ∘ f`. -/
theorem baseChange_comparison_simplyConnectedBaseChange
    (x : SimplyConnectedLatticeExtension p Q.form) :
    (𝔈.baseChange pK).comparison (simplyConnectedBaseChange pK Q x) =
      𝔈.corootPullbackBaseChange pK (𝔈.comparison x) := by
  have h : (𝔈.baseChangeComparisonHom pK).comp (simplyConnectedBaseChange pK Q) =
      (𝔈.corootPullbackBaseChange pK).comp
        (𝔈.comparison.toMulEquiv.toMonoidHom :
          SimplyConnectedLatticeExtension p Q.form →*
            Pullback 𝔈.extension.rightHom (corootLatticeHom p)) := by
    apply rigidifiedCoroot_hom_ext
    · refine MonoidHom.ext fun a => ?_
      change 𝔈.baseChangeComparisonHom pK (simplyConnectedBaseChange pK Q
          ((simplyConnectedGroupExtension p Q.form).inl a)) =
        𝔈.corootPullbackBaseChange pK
          (𝔈.comparison ((simplyConnectedGroupExtension p Q.form).inl a))
      rw [simplyConnectedBaseChange_inl, 𝔈.comparison.map_inl, corootPullbackBaseChange_inl,
        baseChangeComparisonHom, rigidifiedCorootLift_inl]
    · intro i
      obtain ⟨i', rfl⟩ := pK.simpleEquiv.surjective i
      change 𝔈.baseChangeComparisonHom pK (simplyConnectedBaseChange pK Q
          (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i'))) =
        𝔈.corootPullbackBaseChange pK
          (𝔈.comparison (simpleCorootLift p (corootPolarization p Q.form) (pK.simpleEquiv i')))
      rw [simplyConnectedBaseChange_simpleCorootLift]
      exact 𝔈.baseChange_comparison_simpleCorootLift pK i'
  exact DFunLike.congr_fun h x

end BaseChange

section SecondTwist

variable (n : ℕ) [NeZero n]

/-- The homomorphism of the pullbacks to the congruence lattices induced by `𝓔 → 𝓔_K` and the
identification `Y_{Q,n} ≃ Y'_{Q_K,n}`. -/
def congruencePullbackBaseChange :
    Pullback 𝔈.extension.rightHom (congruenceLatticeHom Q n) →*
      Pullback (𝔈.baseChange pK).extension.rightHom (congruenceLatticeHom (Q.baseChange pK) n) :=
  pullbackMap 𝔈.extension.rightHom (congruenceLatticeHom Q n) (𝔈.baseChange pK).extension.rightHom
    (congruenceLatticeHom (Q.baseChange pK) n) (𝔈.baseChangeHom pK)
    (congruenceLatticeBaseChangeHom pK Q n) (baseChangeCocharacterHom pK) (fun _ => rfl)
    (congruenceLatticeHom_congruenceLatticeBaseChangeHom pK Q n)

omit [NeZero n] in
@[simp] theorem congruencePullbackBaseChange_val
    (z : Pullback 𝔈.extension.rightHom (congruenceLatticeHom Q n)) :
    (𝔈.congruencePullbackBaseChange pK n z).val =
      (𝔈.baseChangeHom pK z.1.1, congruenceLatticeBaseChangeHom pK Q n z.1.2) :=
  rfl

omit [NeZero n] in
theorem congruencePullbackBaseChange_inl (a : kˣ) :
    𝔈.congruencePullbackBaseChange pK n ((congruencePullback 𝔈 n).inl a) =
      (congruencePullback (𝔈.baseChange pK) n).inl (Units.map (algebraMap k K).toMonoidHom a) :=
  pullbackMap_inl (S := 𝔈.extension) (S' := (𝔈.baseChange pK).extension)
    (f := congruenceLatticeHom Q n) (f' := congruenceLatticeHom (Q.baseChange pK) n)
    (u := 𝔈.baseChangeHom pK) (v := congruenceLatticeBaseChangeHom pK Q n)
    (β := baseChangeCocharacterHom pK)
    (hf := congruenceLatticeHom_congruenceLatticeBaseChangeHom pK Q n)
    (Units.map (algebraMap k K).toMonoidHom) (fun _ => rfl) (𝔈.baseChangeHom_inl pK) a

/-- The homomorphism carries the point over each modified simple coroot of `p` to the point over
the corresponding modified simple coroot of the base-changed pinning. -/
theorem congruencePullbackBaseChange_modifiedSimpleCorootPoint (i : pK.pinning.base.support) :
    𝔈.congruencePullbackBaseChange pK n (modifiedSimpleCorootPoint 𝔈 n (pK.simpleEquiv i)) =
      modifiedSimpleCorootPoint (𝔈.baseChange pK) n i := by
  apply Subtype.ext
  apply Prod.ext
  · change 𝔈.baseChangeHom pK (𝔈.comparison
        (modifiedSimpleCorootLift Q n (pK.simpleEquiv i)) : Pullback _ _).1.1 =
      ((𝔈.baseChange pK).comparison (modifiedSimpleCorootLift (Q.baseChange pK) n i) :
        Pullback _ _).1.1
    rw [← simplyConnectedBaseChange_modifiedSimpleCorootLift,
      baseChange_comparison_simplyConnectedBaseChange]
    rfl
  · change Multiplicative.ofAdd (congruenceLatticeBaseChange pK Q n
        (modifiedCoroot Q n (pK.indexEquiv i))) =
      Multiplicative.ofAdd (modifiedCoroot (Q.baseChange pK) n i)
    rw [congruenceLatticeBaseChange_modifiedCoroot]

/-- The homomorphism `E_{Q,n} → E_{Q_K,n}` of the abelian groups of Gan–Gao §5.1:
`kˣ/kˣⁿ → Kˣ/Kˣⁿ` on the kernels, over `Y_{Q,n} ≃ Y'_{Q_K,n}`. -/
def congruenceExtensionBaseChange :
    CongruenceExtension 𝔈 n →* CongruenceExtension (𝔈.baseChange pK) n :=
  centralPushoutMap (congruencePullback 𝔈 n) (congruencePullback_central 𝔈 n)
    (unitsModPowCenter k n) (congruencePullback (𝔈.baseChange pK) n)
    (congruencePullback_central (𝔈.baseChange pK) n) (unitsModPowCenter K n)
    (𝔈.congruencePullbackBaseChange pK n) (Units.map (algebraMap k K).toMonoidHom)
    (unitsModPowMap k K n) (𝔈.congruencePullbackBaseChange_inl pK n) (fun _ => rfl)

omit [NeZero n] in
theorem congruenceExtensionBaseChange_toCongruenceExtension
    (z : Pullback 𝔈.extension.rightHom (congruenceLatticeHom Q n)) :
    𝔈.congruenceExtensionBaseChange pK n (toCongruenceExtension 𝔈 n z) =
      toCongruenceExtension (𝔈.baseChange pK) n (𝔈.congruencePullbackBaseChange pK n z) :=
  centralPushoutMap_fromOld _ _ _ _ _ _ _ _ _ _ _ z

omit [NeZero n] in
@[simp] theorem congruenceExtensionBaseChange_inl (a : UnitsModPow k n) :
    𝔈.congruenceExtensionBaseChange pK n ((congruenceExtension 𝔈 n).inl a) =
      (congruenceExtension (𝔈.baseChange pK) n).inl (unitsModPowMap k K n a) :=
  centralPushoutMap_inl _ _ _ _ _ _ _ _ _ _ _ a

omit [NeZero n] in
theorem rightHom_congruenceExtensionBaseChange (x : CongruenceExtension 𝔈 n) :
    (congruenceExtension (𝔈.baseChange pK) n).rightHom (𝔈.congruenceExtensionBaseChange pK n x) =
      congruenceLatticeBaseChangeHom pK Q n ((congruenceExtension 𝔈 n).rightHom x) :=
  centralPushoutMap_rightHom (congruencePullback 𝔈 n) (congruencePullback_central 𝔈 n)
    (unitsModPowCenter k n) (congruencePullback (𝔈.baseChange pK) n)
    (congruencePullback_central (𝔈.baseChange pK) n) (unitsModPowCenter K n)
    (𝔈.congruencePullbackBaseChange pK n) (Units.map (algebraMap k K).toMonoidHom)
    (unitsModPowMap k K n) (𝔈.congruencePullbackBaseChange_inl pK n) (fun _ => rfl)
    (congruenceLatticeBaseChangeHom pK Q n) (fun _ => rfl) x

/-- The homomorphism `E_{Q,n} → E_{Q_K,n}` carries the splitting `s_f` over `Y^sc_{Q,n}` to the
splitting `s_{f_K}` over `Y'^sc_{Q_K,n}`. -/
theorem congruenceExtensionBaseChange_comp_congruenceSplitting :
    (𝔈.congruenceExtensionBaseChange pK n).comp (congruenceSplitting 𝔈 n) =
      (congruenceSplitting (𝔈.baseChange pK) n).comp (modifiedCorootLatticeBaseChangeHom pK Q n) := by
  apply multiplicative_hom_ext_basis (modifiedSimpleCorootBasis Q n)
  intro i
  obtain ⟨i', rfl⟩ := pK.simpleEquiv.surjective i
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, congruenceSplitting_basis,
    congruenceExtensionBaseChange_toCongruenceExtension,
    congruencePullbackBaseChange_modifiedSimpleCorootPoint, modifiedCorootLatticeBaseChangeHom_apply,
    toAdd_ofAdd, modifiedCorootLatticeBaseChange_modifiedSimpleCorootBasis, congruenceSplitting_basis]

/-- The homomorphism `E_{Q,n}/s_f(Y^sc_{Q,n}) → E_{Q_K,n}/s_{f_K}(Y'^sc_{Q_K,n})` of the groups
of the lattice extensions (5.1) of Gan–Gao. -/
def secondTwistLatticeBaseChange :
    SecondTwistLattice 𝔈 n →* SecondTwistLattice (𝔈.baseChange pK) n :=
  QuotientGroup.map _ _ (𝔈.congruenceExtensionBaseChange pK n) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨modifiedCorootLatticeBaseChangeHom pK Q n y,
      (DFunLike.congr_fun (𝔈.congruenceExtensionBaseChange_comp_congruenceSplitting pK n) y).symm⟩)

@[simp] theorem secondTwistLatticeBaseChange_mk (x : CongruenceExtension 𝔈 n) :
    𝔈.secondTwistLatticeBaseChange pK n (QuotientGroup.mk' (congruenceSplitting 𝔈 n).range x) =
      QuotientGroup.mk' (congruenceSplitting (𝔈.baseChange pK) n).range
        (𝔈.congruenceExtensionBaseChange pK n x) :=
  rfl

/-- On the kernels the homomorphism of lattice extensions is `kˣ/kˣⁿ → Kˣ/Kˣⁿ`. -/
@[simp] theorem secondTwistLatticeBaseChange_inl (a : UnitsModPow k n) :
    𝔈.secondTwistLatticeBaseChange pK n ((secondTwistLatticeExtension 𝔈 n).inl a) =
      (secondTwistLatticeExtension (𝔈.baseChange pK) n).inl (unitsModPowMap k K n a) := by
  change QuotientGroup.mk' (congruenceSplitting (𝔈.baseChange pK) n).range
      (𝔈.congruenceExtensionBaseChange pK n ((congruenceExtension 𝔈 n).inl a)) =
    QuotientGroup.mk' (congruenceSplitting (𝔈.baseChange pK) n).range
      ((congruenceExtension (𝔈.baseChange pK) n).inl (unitsModPowMap k K n a))
  rw [congruenceExtensionBaseChange_inl]

/-- The homomorphism of lattice extensions lies over the identification of the lattice
quotients `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`. -/
theorem rightHom_secondTwistLatticeBaseChange (z : SecondTwistLattice 𝔈 n) :
    (secondTwistLatticeExtension (𝔈.baseChange pK) n).rightHom
        (𝔈.secondTwistLatticeBaseChange pK n z) =
      latticeQuotientBaseChangeHom pK Q n ((secondTwistLatticeExtension 𝔈 n).rightHom z) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (congruenceSplitting 𝔈 n).range z
  change modifiedCorootQuotientHom (Q.baseChange pK) n
      ((congruenceExtension (𝔈.baseChange pK) n).rightHom
        (𝔈.congruenceExtensionBaseChange pK n x)) =
    latticeQuotientBaseChangeHom pK Q n
      (modifiedCorootQuotientHom Q n ((congruenceExtension 𝔈 n).rightHom x))
  rw [rightHom_congruenceExtensionBaseChange,
    modifiedCorootQuotientHom_congruenceLatticeBaseChangeHom]

end SecondTwist

end LatticeDatum

end Langlands.Covering.BrylinskiDeligne
