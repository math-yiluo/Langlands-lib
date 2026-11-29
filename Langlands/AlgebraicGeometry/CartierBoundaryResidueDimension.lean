import Langlands.AlgebraicGeometry.FiniteTypePrincipalDivisor
import WeilConjectures.AlgebraicGeometry.Sites.ArtinVanishing.Infinity
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Invertible

/-! # Residue transcendence degree on a Cartier boundary -/

universe u

open AlgebraicGeometry CategoryTheory Algebra TopologicalSpace

noncomputable section

namespace Langlands.AlgebraicGeometry

open SchemeFiberGeometry

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))

theorem residueFieldHomOfOver_comp (f : X ⟶ Y) (h : f ≫ q = p) (x : X) :
    (f.residueFieldMap x).hom.comp (Scheme.residueFieldHomOfOver q (f x)) =
      Scheme.residueFieldHomOfOver p x := by
  have he :
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        q.appTop ≫ Y.Γevaluation (f x) ≫ f.residueFieldMap x =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ X.Γevaluation x := by
    rw [Scheme.Γevaluation_naturality f x, ← Category.assoc q.appTop, ← Scheme.Hom.comp_appTop, h]
  exact congrArg CommRingCat.Hom.hom he

/-- A morphism over the field cannot increase residue transcendence degree from
source to image. -/
theorem residueFieldTrdeg_le_of_fieldHom (f : X ⟶ Y) (h : f ≫ q = p) (x : X) :
    Scheme.residueFieldTrdeg q (f x) ≤ Scheme.residueFieldTrdeg p x := by
  let : Algebra k (Y.residueField (f x)) := (Scheme.residueFieldHomOfOver q (f x)).toAlgebra
  let : Algebra k (X.residueField x) := (Scheme.residueFieldHomOfOver p x).toAlgebra
  let φ : Y.residueField (f x) →ₐ[k] X.residueField x :=
    { (f.residueFieldMap x).hom with
      commutes' r := congrFun (congrArg DFunLike.coe (residueFieldHomOfOver_comp p q f h x)) r }
  exact trdeg_le_of_injective φ φ.injective

/-- Open immersions preserve residue transcendence degree. -/
theorem residueFieldTrdeg_eq_of_fieldOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    (h : f ≫ q = p) (x : X) :
    Scheme.residueFieldTrdeg q (f x) = Scheme.residueFieldTrdeg p x := by
  let : Algebra k (Y.residueField (f x)) := (Scheme.residueFieldHomOfOver q (f x)).toAlgebra
  let : Algebra k (X.residueField x) := (Scheme.residueFieldHomOfOver p x).toAlgebra
  let e : Y.residueField (f x) ≃ₐ[k] X.residueField x :=
    { (asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv with
      commutes' r := congrFun (congrArg DFunLike.coe (residueFieldHomOfOver_comp p q f h x)) r }
  exact e.trdeg_eq

variable {p}

/-- The ground field algebra on sections of an affine chart. -/
abbrev fieldAffineSectionsAlgebra (p : X ⟶ Spec (CommRingCat.of k)) (U : X.affineOpens) :
    Algebra k Γ(X, U.1) :=
  (Spec.preimage (U.2.fromSpec ≫ p)).hom.toAlgebra

theorem fieldAffineSections_finiteType [LocallyOfFiniteType p] (U : X.affineOpens) :
    let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
    Algebra.FiniteType k Γ(X, U.1) := by
  let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
  apply RingHom.finiteType_algebraMap.mp
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  change LocallyOfFiniteType (Spec.map (Spec.preimage (U.2.fromSpec ≫ p)))
  rw [Spec.map_preimage]
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  infer_instance

theorem residueFieldTrdeg_affineChart (U : X.affineOpens) (v : PrimeSpectrum Γ(X, U.1)) :
    let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
    Scheme.residueFieldTrdeg p (U.2.fromSpec v) = Algebra.trdeg k (Γ(X, U.1) ⧸ v.asIdeal) := by
  let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
  let s := Spec.map (Spec.preimage (U.2.fromSpec ≫ p))
  have hs : U.2.fromSpec ≫ p = s := (Spec.map_preimage _).symm
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have : FaithfulSMul (Γ(X, U.1) ⧸ v.asIdeal) v.asIdeal.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 v.asIdeal.injective_algebraMap_quotient_residueField
  have : Algebra.IsAlgebraic (Γ(X, U.1) ⧸ v.asIdeal) v.asIdeal.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Γ(X, U.1) ⧸ v.asIdeal))
  calc
    _ = Scheme.residueFieldTrdeg s v := residueFieldTrdeg_eq_of_fieldOpenImmersion s p _ hs v
    _ = Algebra.trdeg k v.asIdeal.ResidueField := Scheme.residueFieldTrdeg_Spec v
    _ = _ := by
      rw [← trdeg_add_eq k (Γ(X, U.1) ⧸ v.asIdeal),
        trdeg_eq_zero (R := Γ(X, U.1) ⧸ v.asIdeal) (A := v.asIdeal.ResidueField), add_zero]

theorem genericResidueTrdeg_affineChart [IsIntegral X] (U : X.affineOpens) [Nonempty U.1] :
    let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
    Scheme.residueFieldTrdeg p (genericPoint X) = Algebra.trdeg k Γ(X, U.1) := by
  let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
  let v := genericPoint (Spec Γ(X, U.1))
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have hv : U.2.fromSpec v = genericPoint X := genericPoint_eq_of_isOpenImmersion U.2.fromSpec
  have hbot : v.asIdeal = ⊥ := by
    change (genericPoint (Spec Γ(X, U.1))).asIdeal = ⊥
    rw [genericPoint_eq_bot_of_affine]
    rfl
  rw [← hv, residueFieldTrdeg_affineChart U v, hbot]
  exact (AlgEquiv.quotientBot k Γ(X, U.1)).trdeg_eq

theorem stalkDim_affineChart {U : X.affineOpens} (v : PrimeSpectrum Γ(X, U.1)) :
    ringKrullDim (X.presheaf.stalk (U.2.fromSpec v)) = ↑v.asIdeal.height := by
  have hmem : U.2.fromSpec v ∈ U.1 := by
    have h : U.2.fromSpec v ∈ Set.range U.2.fromSpec := ⟨v, rfl⟩
    rwa [IsAffineOpen.range_fromSpec U.2] at h
  let : Algebra Γ(X, U.1) (X.presheaf.stalk (U.2.fromSpec v)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hmem⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (U.2.fromSpec v)) v.asIdeal :=
    U.2.isLocalization_stalk' v hmem
  exact IsLocalization.AtPrime.ringKrullDim_eq_height v.asIdeal _

/-- The residue transcendence degree is finite at every point of a scheme
locally of finite type over a field. -/
theorem residueFieldTrdeg_lt_aleph0 [LocallyOfFiniteType p] (x : X) :
    Scheme.residueFieldTrdeg p x < Cardinal.aleph0 := by
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let U : X.affineOpens := ⟨V, hV⟩
  let v := hV.primeIdealOf ⟨x, hx⟩
  have hv : U.2.fromSpec v = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  let : Algebra k Γ(X, U.1) := fieldAffineSectionsAlgebra p U
  have : Algebra.FiniteType k Γ(X, U.1) := fieldAffineSections_finiteType U
  rw [← hv, residueFieldTrdeg_affineChart U v]
  exact trdeg_lt_aleph0_of_finiteType

/-- A nongeneric point with residue transcendence degree at most one below
the generic transcendence degree has height one. -/
theorem stalkDim_eq_one_of_residueFieldTrdeg [IsIntegral X] [LocallyOfFiniteType p]
    (x : X) (hx : x ≠ genericPoint X)
    (hdeg : Scheme.residueFieldTrdeg p (genericPoint X) ≤ Scheme.residueFieldTrdeg p x + 1) :
    ringKrullDim (X.presheaf.stalk x) = 1 := by
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let U : X.affineOpens := ⟨V, hV⟩
  let R := Γ(X, U.1)
  let v := U.2.primeIdealOf ⟨x, hxV⟩
  have hv : U.2.fromSpec v = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
  have : Nonempty U.1 := ⟨⟨x, hxV⟩⟩
  have : IsDomain R := inferInstance
  let : Algebra k R := fieldAffineSectionsAlgebra p U
  have : Algebra.FiniteType k R := fieldAffineSections_finiteType U
  let n := finiteTypeDomainDimension k R
  let d := finiteTypeDomainDimension k (R ⧸ v.asIdeal)
  have hn : (n : Cardinal) = trdeg k R :=
    Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType
  have hd : (d : Cardinal) = trdeg k (R ⧸ v.asIdeal) :=
    Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType
  have hnd : n ≤ d + 1 := by
    rw [genericResidueTrdeg_affineChart U, ← hv, residueFieldTrdeg_affineChart U v,
      ← hn, ← hd] at hdeg
    exact_mod_cast hdeg
  have hc : Order.coheight v = d := WithBot.coe_inj.mp
    ((ringKrullDim_quotient_eq_coheight v).symm.trans
      (ringKrullDim_eq_finiteTypeDomainDimension k _))
  have hsum : v.asIdeal.height + (d : ℕ∞) ≤ n := by
    rw [PrimeSpectrum.height_eq_orderHeight, ← hc]
    have hh : ((Order.height v + Order.coheight v : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R := by
      change _ ≤ Order.krullDim (PrimeSpectrum R)
      rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
      exact WithBot.coe_le_coe.mpr (le_iSup (fun w : PrimeSpectrum R ↦
        Order.height w + Order.coheight w) v)
    rw [ringKrullDim_eq_finiteTypeDomainDimension k R] at hh
    exact WithBot.coe_le_coe.mp hh
  have hle : v.asIdeal.height ≤ 1 := (ENat.add_le_add_iff_right (by simp : (d : ℕ∞) ≠ ⊤)).mp
    (hsum.trans (by exact_mod_cast (hnd.trans_eq (Nat.add_comm d 1))))
  have hne : v.asIdeal.height ≠ 0 := by
    intro h0
    have he : v = (⊥ : PrimeSpectrum R) :=
      PrimeSpectrum.ext (Ideal.height_eq_zero_iff_eq_bot.mp h0)
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    apply hx
    rw [← hv, he, ← genericPoint_eq_bot_of_affine]
    exact genericPoint_eq_of_isOpenImmersion U.2.fromSpec
  have hheight : v.asIdeal.height = 1 := le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
  rw [← hv, stalkDim_affineChart v, hheight]
  rfl

/-- A nonempty Cartier support on an integral finite-type scheme has a
height-one point of residue transcendence degree at least the generic
transcendence degree minus one. -/
def CartierBoundaryResidueDimensionStatement : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData), I.IsInvertible → (I.support : Set X).Nonempty →
      ∃ x : X, x ∈ I.support ∧ ringKrullDim (X.presheaf.stalk x) = 1 ∧
        Scheme.residueFieldTrdeg p (genericPoint X) ≤ Scheme.residueFieldTrdeg p x + 1

theorem cartierBoundaryResidueDimension : CartierBoundaryResidueDimensionStatement.{u} := by
  intro k _ X _ p _ I hI hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨U, hzU, a, ha, hgen⟩ := hI z
  let R := Γ(X, U.1)
  let : Algebra k R := fieldAffineSectionsAlgebra p U
  have : Nonempty U.1 := ⟨⟨z, hzU⟩⟩
  have : IsDomain R := inferInstance
  have : Algebra.FiniteType k R := fieldAffineSections_finiteType U
  let v := U.2.primeIdealOf ⟨z, hzU⟩
  have hv : U.2.fromSpec v = z := U.2.fromSpec_primeIdealOf ⟨z, hzU⟩
  have hau : ¬IsUnit a := by
    intro hu
    have hm := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hzU).mp hz
    have h : v ∈ PrimeSpectrum.zeroLocus (Ideal.span {a} : Set R) := by
      rw [← U.2.fromSpec_preimage_zeroLocus]
      change U.2.fromSpec v ∈ X.zeroLocus (Ideal.span {a} : Set R)
      rwa [hv, ← hgen]
    have ht : Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    have hp : Ideal.span {a} ≤ v.asIdeal := h
    exact v.isPrime.ne_top (top_unique (ht ▸ hp))
  obtain ⟨w, hw, hheight, hdeg⟩ := finiteTypePrincipalDivisor k R a
    (mem_nonZeroDivisors_iff_ne_zero.mp ha) hau
  let x := U.2.fromSpec w
  have hxU : x ∈ U.1 := by
    have hh : x ∈ Set.range U.2.fromSpec := ⟨w, rfl⟩
    rwa [IsAffineOpen.range_fromSpec U.2] at hh
  refine ⟨x, ?_, ?_, ?_⟩
  · apply (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hxU).mpr
    rw [hgen]
    change w ∈ U.2.fromSpec ⁻¹' X.zeroLocus (Ideal.span {a} : Set R)
    rw [U.2.fromSpec_preimage_zeroLocus]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hw
  · change ringKrullDim (X.presheaf.stalk (U.2.fromSpec w)) = 1
    rw [stalkDim_affineChart w, hheight]
    rfl
  · change Scheme.residueFieldTrdeg p (genericPoint X) ≤
      Scheme.residueFieldTrdeg p (U.2.fromSpec w) + 1
    rw [genericResidueTrdeg_affineChart U, residueFieldTrdeg_affineChart U w]
    exact hdeg

end Langlands.AlgebraicGeometry
