import Langlands.Endoscopy.Global.AuxiliaryInduction

/-! # The principal endoscopic datum and the proper terms -/

noncomputable section

open CategoryTheory
open Langlands.Stabilization.Geometric
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Pointwise

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F}

/-- The datum is principal: its subgroup `𝒢'` is the whole L-group `ᴸG`. These are the data
equivalent to the datum `Setting.principal` = `(G*, ᴸG, 1)` of the quasi-split inner form
(`Setting.Datum.isPrincipal_iff_equivalent`). -/
def Setting.Datum.IsPrincipal (D : S.Datum) : Prop :=
  D.datum.group = S.L.untwisted.group

namespace Setting.Datum

variable {D D₁ D₂ : S.Datum}

/-- A datum is principal exactly when its dual group `Ĝ'` is all of `Ĝ`. -/
theorem isPrincipal_iff_dual : D.IsPrincipal ↔ D.datum.dual = S.dual := by
  constructor
  · intro h
    change D.datum.group.comap _ = S.L.group.comap _
    rw [h]
    rfl
  · intro h
    refine le_antisymm D.datum.le fun x hx => ?_
    obtain ⟨c, -, hc⟩ := D.datum.split
    have hcx : c x.2 ∈ S.L.untwisted.group := D.datum.le (hc x.2).1
    set y := x * (c x.2)⁻¹ with hy
    have hyL : y ∈ S.L.untwisted.group := S.L.untwisted.group.mul_mem hx
      (S.L.untwisted.group.inv_mem hcx)
    have hy2 : y.2 = 1 := by
      simp [hy, (hc x.2).2]
    have hyinl : y = MonoidHom.inl (ComplexGL S.L.n) S.W y.1 := Prod.ext rfl hy2
    have hy1 : y.1 ∈ S.dual := by
      change MonoidHom.inl (ComplexGL S.L.n) S.W y.1 ∈ S.L.group
      rw [← hyinl]
      exact hyL
    have hyD : y ∈ D.datum.group := by
      rw [← h] at hy1
      rw [hyinl]
      exact hy1
    have : x = y * c x.2 := by simp [hy]
    rw [this]
    exact D.datum.group.mul_mem hyD (hc x.2).1

/-- For a principal datum the element `s` is central in `Ĝ`. -/
theorem IsPrincipal.s_mem_center (h : D.IsPrincipal) :
    D.datum.s ∈ Data.center S.L.untwisted.toMatrixLGroup := by
  have hs : D.datum.s ∈ S.L.untwisted.dual := by
    have h := D.datum.s_mem
    change D.datum.s * (1 : ComplexGL S.L.untwisted.n)⁻¹ ∈ S.L.untwisted.dual at h
    rwa [inv_one, mul_one] at h
  refine ⟨hs, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
  have hgD : g ∈ D.datum.dual := by
    rw [isPrincipal_iff_dual.mp h]
    exact hg
  have hmem : g ∈ {g | MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g ∈ D.datum.group} := hgD
  rw [D.datum.dual_eq] at hmem
  exact ((connectedComponentIn_subset _ _ hmem).2).symm

/-- Two principal data are equivalent. -/
theorem IsPrincipal.equivalent (h₁ : D₁.IsPrincipal) (h₂ : D₂.IsPrincipal) :
    D₁.Equivalent D₂ := by
  refine ⟨1, S.L.untwisted.dual.one_mem, ?_, D₁.datum.s * D₂.datum.s⁻¹,
    (Data.center _).mul_mem h₁.s_mem_center ((Data.center _).inv_mem h₂.s_mem_center), by group⟩
  rw [map_one, map_one, one_smul, h₁, h₂]

/-- A datum equivalent to a principal datum is principal. -/
theorem IsPrincipal.of_equivalent (h : D₁.Equivalent D₂) (h₂ : D₂.IsPrincipal) :
    D₁.IsPrincipal := by
  obtain ⟨x, hx, hconj, -⟩ := h
  have hxL : MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x ∈ S.L.untwisted.group := hx
  refine le_antisymm D₁.datum.le fun y hy => ?_
  have hy' : ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x) • y ∈
      ConjAct.toConjAct (MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W x) • D₁.datum.group := by
    rw [hconj, h₂, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    exact S.L.untwisted.group.mul_mem (S.L.untwisted.group.mul_mem hxL hy)
      (S.L.untwisted.group.inv_mem hxL)
  exact (Subgroup.smul_mem_pointwise_smul_iff).mp hy'

/-- A datum that is not equivalent to a principal datum is not principal. -/
theorem not_isPrincipal_of_not_equivalent {D₀ : S.Datum} (h₀ : D₀.IsPrincipal)
    (h : ¬ D.Equivalent D₀) : ¬ D.IsPrincipal :=
  fun hD => h (hD.equivalent h₀)

end Setting.Datum

namespace Setting

private theorem isCocycle_one' {V : Type} [Group V] [TopologicalSpace V] (L : MatrixLGroup V) :
    IsCocycle L 1 :=
  ⟨continuous_const, fun _ => (Data.center L).one_mem, fun _ _ _ => by simp⟩

private theorem cohomologous_one' {V : Type} [Group V] (L : MatrixLGroup V) :
    Cohomologous L 1 1 :=
  ⟨1, (Data.center L).one_mem, fun _ _ => by simp⟩

variable (S)

/-- The principal endoscopic datum `(G*, ᴸG, 1)`: the subgroup is the whole L-group, `s = 1`
and all cocycles are trivial. The section of `ᴸG → W` is the section of the Galois form given
by the dual model of `G*`, inflated along `W → Gal(F̄/F)`. -/
def principal : S.Datum where
  isCocycle := isCocycle_one' _
  cocycle := 1
  datum :=
    { group := S.L.untwisted.group
      le := le_rfl
      isClosed := by
        convert isClosed_univ
        ext x
        simp
      s := 1
      s_mem := by
        change (1 : ComplexGL S.L.untwisted.n) * (1 : ComplexGL S.L.untwisted.n)⁻¹ ∈
          S.L.untwisted.dual
        rw [inv_one, mul_one]
        exact S.L.untwisted.dual.one_mem
      semisimple := by
        rw [Units.val_one, Matrix.toLin'_one]
        exact Module.End.isSemisimple_id
      dual_eq := by
        have hset : {g : ComplexGL S.L.untwisted.n | g ∈ S.L.untwisted.dual ∧ 1 * g = g * 1} =
            {g | MonoidHom.inl (ComplexGL S.L.untwisted.n) S.W g ∈ S.L.untwisted.group} := by
          ext g
          simp only [one_mul, mul_one, and_true]
          rfl
        rw [hset]
        exact (IsPreconnected.connectedComponentIn S.L.untwisted.connected.isPreconnected
          S.L.untwisted.group.one_mem).symm
      split := by
        obtain ⟨c, hc, hmem⟩ := S.dualModel.section_exists
        refine ⟨(c.comp S.projection.toMonoidHom).prod (MonoidHom.id S.W),
          (hc.comp S.projection.continuous).prodMk continuous_id, fun w => ⟨?_, rfl⟩⟩
        exact hmem (S.projection w)
      cocycle := 1
      isCocycle := isCocycle_one' _
      cohomologous := cohomologous_one' _
      conj := fun _ _ => by simp }
  cocycle_eq := rfl
  locallyCohomologous _ := cohomologous_one' _

theorem principal_isPrincipal : S.principal.IsPrincipal := rfl

variable {S}

/-- A datum is principal exactly when it is equivalent to the principal datum. -/
theorem Datum.isPrincipal_iff_equivalent {D : S.Datum} :
    D.IsPrincipal ↔ D.Equivalent S.principal :=
  ⟨fun h => h.equivalent S.principal_isPrincipal,
    fun h => Datum.IsPrincipal.of_equivalent h S.principal_isPrincipal⟩

end Setting

namespace Realization

/-- A datum realized by a group isomorphic to the quasi-split inner form `G*` is principal. -/
def PrincipalStatement : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D),
    Nonempty (S.twist.star.G ≅ R.group.G) → D.IsPrincipal

variable {D : S.Datum}

/-- The group realizing a datum that is not principal is not isomorphic to `G*`. -/
theorem isEmpty_iso_of_not_isPrincipal (hP : PrincipalStatement (F := F)) (R : Realization D)
    (hD : ¬ D.IsPrincipal) : IsEmpty (S.twist.star.G ≅ R.group.G) :=
  ⟨fun e => hD (hP S D R ⟨e⟩)⟩

namespace QuasiSplitAuxiliary

variable {R : Realization D} (A : R.QuasiSplitAuxiliary)

/-- For a datum that is not principal, `G̃'` precedes `G` in the induction order. -/
theorem smaller_of_not_isPrincipal (hR : Realization.DerivedDimensionStatement (F := F))
    (hA : DerivedDimensionStatement (F := F)) (hP : PrincipalStatement (F := F))
    (hD : ¬ D.IsPrincipal) : A.H.Smaller S.G :=
  A.smaller hR hA fun _ => R.isEmpty_iso_of_not_isPrincipal hP hD

/-- For a datum not equivalent to the principal datum, `G̃'` precedes `G` in the induction
order. -/
theorem smaller_of_not_equivalent (hR : Realization.DerivedDimensionStatement (F := F))
    (hA : DerivedDimensionStatement (F := F)) (hP : PrincipalStatement (F := F))
    (hD : ¬ D.Equivalent S.principal) : A.H.Smaller S.G :=
  A.smaller_of_not_isPrincipal hR hA hP fun h => hD (Setting.Datum.isPrincipal_iff_equivalent.mp h)

end QuasiSplitAuxiliary

end Realization

end Langlands.Endoscopy.Global
