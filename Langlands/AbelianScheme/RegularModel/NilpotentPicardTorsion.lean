import Langlands.AbelianScheme.RegularModel.NilpotentUnitPowers
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import Langlands.AlgebraicGeometry.Picard.UnitH1AddEquiv
import Langlands.AlgebraicGeometry.Picard.UnitCechPullback
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # Torsion in the kernel of Picard pullback across a nilpotent thickening -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Langlands.Cohomology Cech AbelianSheafCechH1
open Langlands.AlgebraicGeometry.Picard UnitCechH1Comparison
open UnitCechLineBundle (unitP)

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.RegularModel

private def additivePicardComparison (X : Scheme.{u}) : Additive X.Pic →+ Langlands.AlgebraicGeometry.Picard.Group X where
  toFun L := picToGroup X L.toMul
  map_zero' := by
    change picToGroup X 1 = 0
    rw [← Langlands.AlgebraicGeometry.Picard.classOf_trivial X]
    exact (Langlands.AlgebraicGeometry.Picard.classOf_eq_iff X _ _).mpr ⟨Scheme.Pic.oneIso⟩
  map_add' L M := by
    change picToGroup X (L.toMul * M.toMul) = picToGroup X L.toMul + picToGroup X M.toMul
    unfold picToGroup
    rw [← Langlands.AlgebraicGeometry.Picard.classOf_tensor]
    exact (Langlands.AlgebraicGeometry.Picard.classOf_eq_iff X _ _).mpr ⟨Scheme.Pic.mulIso _ _⟩

variable {X Y : Scheme.{u}} (i : Y ⟶ X)

private abbrev pushedUnits : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).obj (unitSheaf Y)

variable {ι : Type u} (U : ι → X.Opens)

private abbrev reduceCochain (p : ℕ) := Cech.map U (UnitCechPullback.unitsMap i) p

private lemma isAffineOpen_inter_zero (hU : ∀ a, IsAffineOpen (U a)) (σ : Fin 1 → ι) :
    IsAffineOpen (inter U σ) := by
  have hσ : σ = fun _ => σ 0 := by
    funext j
    rw [Fin.fin_one_eq_zero j]
  rw [hσ, inter_const_one]
  exact hU _

private lemma isAffineOpen_inter_one [X.IsSeparated] (hU : ∀ a, IsAffineOpen (U a))
    (σ : Fin 2 → ι) : IsAffineOpen (inter U σ) := by
  have hσ : σ = ![σ 0, σ 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hσ, inter_two]
  exact (hU _).inf (hU _)

private lemma d_reduceCochain (p : ℕ) (z : C (unitP (X := X)) U p) :
    d (pushedUnits i).1 U p (reduceCochain i U p z) =
      reduceCochain i U (p + 1) (d (unitP (X := X)) U p z) :=
  d_map U (UnitCechPullback.unitsMap i) p z

private lemma reduceCochain_global (v : (unitP (X := X)).obj (op ⊤)) :
    reduceCochain i U 0 (globalCochain (unitP (X := X)) U v) =
      globalCochain (pushedUnits i).1 U ((UnitCechPullback.unitsMap i).app (op ⊤) v) :=
  map_globalCochain U (UnitCechPullback.unitsMap i) v

variable [IsClosedImmersion i] (hi : IsNilpotent i.ker)

include hi

private lemma reduceCochain_zero_surjective (hU : ∀ a, IsAffineOpen (U a)) :
    Function.Surjective (reduceCochain i U 0) := by
  classical
  intro z
  have h (σ : Fin 1 → ι) := NilpotentUnitReduction.unitsReduction_app_surjective i hi
    (inter U σ) (isAffineOpen_inter_zero U hU σ) (z σ)
  choose a ha using h
  exact ⟨a, funext ha⟩

private lemma reduceCochain_exists_nsmul {h : ℕ} (hh : h ≠ 0)
    (hunit : IsUnit (h : Γ(X, ⊤))) (hU : ∀ a, IsAffineOpen (U a))
    (b : C (unitP (X := X)) U 0) (hb : reduceCochain i U 0 b = 0) :
    ∃ c : C (unitP (X := X)) U 0, reduceCochain i U 0 c = 0 ∧ h • c = b := by
  classical
  have H (σ : Fin 1 → ι) := by
    let V := inter U σ
    let f := (i.app V).hom
    have hV := isAffineOpen_inter_zero U hU σ
    have hunitV : IsUnit (h : Γ(X, V)) := by
      simpa only [map_natCast] using hunit.map (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
    have hbσ : Units.map f.toMonoidHom (b σ).toMul = 1 := congrFun hb σ
    exact (existsUnique_unitPowLift f (i.app_surjective V hV)
      (NilpotentUnitReduction.nilpotentKernel_app i hi V hV) hh hunitV (b σ).toMul hbσ).exists
  choose c hc using H
  exact ⟨fun σ => Additive.ofMul (c σ), funext fun σ => (hc σ).1,
    funext fun σ => (hc σ).2⟩

private lemma reduceCochain_nsmul_one_injective [X.IsSeparated] {h : ℕ} (hh : h ≠ 0)
    (hunit : IsUnit (h : Γ(X, ⊤))) (hU : ∀ a, IsAffineOpen (U a))
    (z : C (unitP (X := X)) U 1) (hz : reduceCochain i U 1 z = 0) (hzero : h • z = 0) :
    z = 0 := by
  funext σ
  let V := inter U σ
  let f := (i.app V).hom
  have hV := isAffineOpen_inter_one U hU σ
  have hunitV : IsUnit (h : Γ(X, V)) := by
    simpa only [map_natCast] using hunit.map (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
  obtain ⟨w, _, hw⟩ := existsUnique_unitPowLift f (i.app_surjective V hV)
    (NilpotentUnitReduction.nilpotentKernel_app i hi V hV) hh hunitV 1 (map_one _)
  apply Additive.toMul.injective
  exact (hw (z σ).toMul ⟨congrFun hz σ, congrFun hzero σ⟩).trans
    (hw 1 ⟨map_one _, one_pow _⟩).symm

private lemma reduceCochain_primePow_nsmul_eq_zero [X.IsSeparated] {p : ℕ}
    (hp : (p : Γ(Y, ⊤)) = 0) (hU : ∀ a, IsAffineOpen (U a))
    (z : C (unitP (X := X)) U 1) (hz : reduceCochain i U 1 z = 0) :
    ∃ n : ℕ, p ^ n • z = 0 := by
  obtain ⟨n, hn⟩ := hi
  have hker : i.ker ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul]; rfl
  refine ⟨n, funext fun σ => ?_⟩
  let V := inter U σ
  let f := (i.app V).hom
  have hV := isAffineOpen_inter_one U hU σ
  have hpV : (p : Γ(Y, i ⁻¹ᵁ V)) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (Y.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ V ≤ ⊤)).op).hom hp
  have hnV : RingHom.ker f ^ (n + 1) = ⊥ := by
    rw [show RingHom.ker f = i.ker.ideal ⟨V, hV⟩ from (i.ker_apply ⟨V, hV⟩).symm]
    change (i.ker ^ (n + 1)).ideal ⟨V, hV⟩ = _
    rw [hker]
    rfl
  exact unit_pow_primePow_eq_one f hpV hnV (z σ).toMul (congrFun hz σ)

private lemma isCoboundary_of_nsmul_isCoboundary [X.IsSeparated] {h : ℕ} (hh : h ≠ 0)
    (hunit : IsUnit (h : Γ(X, ⊤))) (hU : ∀ a, IsAffineOpen (U a))
    (hcov : ⊤ ≤ iSup U)
    (hs : Function.Surjective (Units.map i.appTop.hom.toMonoidHom))
    (z : C (unitP (X := X)) U 1) (hz : reduceCochain i U 1 z = 0)
    (b : C (unitP (X := X)) U 0) (hb : d (unitP (X := X)) U 0 b = h • z) :
    ∃ c : C (unitP (X := X)) U 0, d (unitP (X := X)) U 0 c = z := by
  let q := pushedUnits i
  have hb' : d q.1 U 0 (reduceCochain i U 0 b) = 0 := by
    rw [d_reduceCochain, hb, map_nsmul, hz, nsmul_zero]
  obtain ⟨v, hv⟩ := exists_globalCochain_eq U q hcov _ hb'
  obtain ⟨w, hw⟩ := hs v.toMul
  let b' := b - globalCochain (unitP (X := X)) U (Additive.ofMul w)
  have hb'₀ : reduceCochain i U 0 b' = 0 := by
    rw [show b' = b - _ from rfl, map_sub, reduceCochain_global]
    have he : (UnitCechPullback.unitsMap i).app (op ⊤) (Additive.ofMul w) = v := hw
    rw [he, hv, sub_self]
  obtain ⟨c, hc, hcb⟩ := reduceCochain_exists_nsmul i U hi hh hunit hU b' hb'₀
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply reduceCochain_nsmul_one_injective i U hi hh hunit hU
  · rw [map_sub, ← d_reduceCochain, hc, map_zero, hz, sub_zero]
  · rw [nsmul_sub, ← map_nsmul, hcb, show b' = b - _ from rfl, map_sub,
      d_globalCochain, sub_zero, hb, sub_self]

/-- A torsion Picard class trivial on a nilpotent closed subscheme is trivial if the
unit-kernel exponent is prime to its order, or if global units on the subscheme lift
and its order is invertible on the ambient scheme. -/
lemma pic_eq_one_of_nilpotent_pullback [CompactSpace X] [CompactSpace Y] [X.IsSeparated]
    {h : ℕ} (hh : h ≠ 0) (hunit : IsUnit (h : Γ(X, ⊤)))
    (hcase : (∃ p : ℕ, h.Coprime p ∧ (p : Γ(Y, ⊤)) = 0) ∨
      Function.Surjective (Units.map i.appTop.hom.toMonoidHom))
    (L : X.Pic) (hL : L ^ h = 1) (hY : Scheme.Pic.map i L = 1) : L = 1 := by
  classical
  let M := Group.lineBundleRepresentative X (picToGroup X L)
  let D := M.finiteUnitPresentation
  let U := D.cover.U
  let z : cocycles (unitP (X := X)) U := ⟨D.cochain, D.closed⟩
  have hcov : (⨆ a, U a) = ⊤ := D.cover.iSup_eq_top
  let χ : cocycles (unitP (X := X)) U →+ Sheaf.H.{u} (unitSheaf X) 1 :=
    (comparisonHom (unitSheaf X) U hcov.ge).comp (QuotientAddGroup.mk' _)
  have hχ (w : cocycles (unitP (X := X)) U) : χ w = classOfCocycle U hcov w := rfl
  have hclass : (UnitCechLineBundle.lineBundle U hcov z.1 z.2).classOf = picToGroup X L := by
    rw [← Group.classOf_lineBundleRepresentative X (picToGroup X L)]
    exact (LineBundle.classOf_eq_iff _ _).2 ⟨D.cochainIso.symm⟩
  have hχz : χ z = Group.unitCohomologyAddEquiv X (picToGroup X L) := by
    rw [hχ, ← hclass, Group.unitCohomologyAddEquiv_classOf, LineBundle.unitCohomologyClass_glued]
  have htors : χ (h • z) = 0 := by
    have hL' := congrArg (additivePicardComparison X) (congrArg Additive.ofMul hL)
    change additivePicardComparison X (h • Additive.ofMul L) = additivePicardComparison X 0 at hL'
    rw [map_nsmul, map_zero] at hL'
    rw [map_nsmul, hχz]
    let E := Group.unitCohomologyAddEquiv X
    change h • E.toAddMonoidHom (additivePicardComparison X (Additive.ofMul L)) = 0
    rw [← map_nsmul, hL', map_zero]
  let V := fun a => i ⁻¹ᵁ U a
  have hV : (⨆ a, V a) = ⊤ := i.iSup_preimage_eq_top hcov
  let y := UnitCechPullback.mapCocycles i U z
  have hy : (UnitCechLineBundle.lineBundle V hV y.1 y.2).classOf = 0 := by
    change (UnitCechLineBundle.lineBundle V hV (UnitCechPullback.cochains i U 1 z.1) _).classOf = 0
    rw [← UnitCechPullback.pullback_classOf i U hcov _ z.2, hclass, ← picToGroup_map, hY]
    exact (additivePicardComparison Y).map_zero
  have hred : classOfCocycle V hV y = classOfCocycle V hV 0 := by
    rw [← LineBundle.unitCohomologyClass_glued, ← Group.unitCohomologyClass_classOf,
      hy, Group.unitCohomologyClass_zero]
    exact ((comparisonHom (unitSheaf Y) V hV.ge).comp (QuotientAddGroup.mk' _)).map_zero.symm
  obtain ⟨b, hb⟩ := (classOfCocycle_eq_iff V hV 0 y).mp hred.symm
  have hb' : d (pushedUnits i).1 U 0 ((CechPullback.cochains i.base (unitP (X := Y)) U 0).symm b) =
      reduceCochain i U 1 z.1 := by
    change d ((Opens.map i.base).op ⋙ unitP (X := Y)) U 0 _ = _
    rw [CechPullback.d_cochains_symm]
    have hb'' : d (unitP (X := Y)) V 0 b = UnitCechPullback.cochains i U 1 z.1 := by
      change d _ V 0 b = y.1 - (0 : C (unitP (X := Y)) V 1) at hb
      exact hb.trans (sub_zero _)
    rw [hb'']
    exact (CechPullback.cochains i.base (unitP (X := Y)) U 1).symm_apply_apply _
  have hU (a : D.cover.ι) : IsAffineOpen (U a) := D.cover.isAffineOpen a
  obtain ⟨a, ha⟩ := reduceCochain_zero_surjective i U hi hU
    ((CechPullback.cochains i.base (unitP (X := Y)) U 0).symm b)
  let z' : cocycles (unitP (X := X)) U := z - coboundaryHom (unitP (X := X)) U a
  have he : z'.1 = z.1 - d (unitP (X := X)) U 0 a := rfl
  have hr : reduceCochain i U 1 z'.1 = 0 := by
    rw [he, map_sub, ← d_reduceCochain, ha, hb', sub_self]
  have hχ' : χ z' = χ z := by
    rw [hχ, hχ, eq_comm]
    apply (classOfCocycle_eq_iff U hcov z z').2 ⟨-a, ?_⟩
    rw [he, map_neg]
    let e : C (unitP (X := X)) U 1 := d (unitP (X := X)) U 0 a
    change -e = z.1 - e - z.1
    symm
    calc
      z.1 - e - z.1 = z.1 - z.1 - e := sub_right_comm _ _ _
      _ = -e := by rw [sub_self, zero_sub]
  apply (picToGroup_injective (X := X))
  have h0 : picToGroup X (1 : X.Pic) = 0 := (additivePicardComparison X).map_zero
  rw [h0, ← (Group.unitCohomologyAddEquiv X).injective.eq_iff,
    (Group.unitCohomologyAddEquiv X).map_zero, ← hχz, ← hχ']
  rcases hcase with ⟨p, hp, hp₀⟩ | hs
  · obtain ⟨n, hn⟩ := reduceCochain_primePow_nsmul_eq_zero i U hi hp₀ hU z'.1 hr
    apply (nsmul_eq_zero_iff_of_coprime (hp.pow_right n)).1
    refine ⟨?_, ?_⟩
    · rw [hχ', ← map_nsmul, htors]
    · have h' : (p ^ n) • z' = 0 := Subtype.ext hn
      rw [← map_nsmul, h', map_zero]
  · have htors' : χ (h • z') = χ 0 := by
      rw [map_nsmul, hχ', ← map_nsmul, htors, map_zero]
    obtain ⟨a', ha'⟩ := (classOfCocycle_eq_iff U hcov 0 (h • z')).1
      (by simpa only [← hχ] using htors'.symm)
    have ha'' : d (unitP (X := X)) U 0 a' = h • z'.1 := ha'.trans (sub_zero _)
    obtain ⟨c, hc⟩ := isCoboundary_of_nsmul_isCoboundary i U hi hh hunit hU hcov.ge hs
      z'.1 hr a' ha''
    have hzero : classOfCocycle U hcov 0 = classOfCocycle U hcov z' :=
      (classOfCocycle_eq_iff U hcov _ _).2 ⟨c, hc.trans (sub_zero _).symm⟩
    simpa only [← hχ, map_zero] using hzero.symm

end Langlands.AbelianScheme.RegularModel
