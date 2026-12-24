import Langlands.Stabilization.Geometric.UnipotentOrbitSupport

/-! # Restriction columns on the original set of places -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

namespace AuxiliaryTransfer

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (E : AuxiliaryTransfer D) (p : ζ.Part V) {q : E.character.Part V}

/-- A stable auxiliary index reaching the given target basis index. -/
def Reaches (d : E.basis.ΔE) (j : D.delta p) : Prop :=
  ∃ hd : d ∈ E.basis.Δ, E.image ⟨d,hd⟩ = some ⟨p,j⟩

theorem imageVector_entry (d : E.basis.ΔE) (j : D.delta p) :
    (D.B p).repr (E.imageVector p d) j = if E.Reaches p d j then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨hd,he⟩ := h
    rw [E.imageVector_of_image ⟨d,hd⟩ j he]
    simp
  · rename_i h
    by_cases hz : E.imageVector p d = 0
    · simp [hz]
    obtain ⟨hd,i,hi⟩ := E.image_of_imageVector_ne_zero hz
    have hji : j ≠ i := fun e => h ⟨hd,e.symm ▸ hi⟩
    rw [E.imageVector_of_image ⟨d,hd⟩ i hi]
    simp [hji]

/-- Push forward along the possibly many-to-one partial transfer image. -/
def pushColumn (c : E.basis.delta q →₀ ℂ) (j : D.delta p) : ℂ :=
  ∑ i ∈ c.support with E.Reaches p ⟨q,i⟩ j, c i

theorem project_entry (x : E.basis.U q) (j : D.delta p) :
    (D.B p).repr (E.project p q x) j = E.pushColumn p ((E.basis.B q).repr x) j := by
  rw [project, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, Finsupp.finsetSum_apply, pushColumn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Finsupp.smul_apply, E.imageVector_entry]
  split <;> simp

end AuxiliaryTransfer

namespace CoefficientCase

variable [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}

namespace Enlargement

variable (Y : A.Enlargement S) {q : A.ζ.Part S}

def indexFactors : Y.SourceIndex q → A.D.ΔE × Y.I.Stable
  | .inl a => a.property.2.2.choose
  | .inr j => j.property.2.2.2.choose

theorem factors_realize (L : Y.atLevel.LowerFamilies) (a : Y.SourceIndex q) (hn) :
    Y.factors (Y.realizeIndex L a hn) = Y.indexFactors a := by
  cases a <;> rfl

end Enlargement

def fullColumn (p : A.ζ.Part A.V) (d : A.D.ΔE) : A.D.delta p →₀ ℂ :=
  if h : d.1 = p then Finsupp.single (h ▸ d.2) 1 else 0

omit [DecidableEq (Place F)] in
theorem fullColumn_eq (p : A.ζ.Part A.V) (d : A.D.ΔE) :
    (A.D.B p).repr (A.transferImage (A.projectΓ p) d) = fullColumn (A := A) p d := by
  obtain ⟨a,j⟩ := d
  by_cases h : a = p
  · subst a
    rw [A.transferImage_projectΓ]
    simp [fullColumn]
  · rw [A.transferImage_projectΓ_of_ne _ _ h]
    simp [fullColumn,h]

namespace StableLevel

variable (R : StableLevel A p S)

/-- The full column is a restricted basis vector. In a proper Levi the
column consists of the adjoint restriction entries `resΔ`. -/
def column : R.SourceIndex → A.D.delta p →₀ ℂ
  | .inl x => fullColumn (A := A) p (R.X.full.indexFactors x).1
  | .inr ⟨i,x⟩ =>
    (A.D.B p).repr ((R.L.levi i).indΔ ((R.X.sub i).indexFactors x).1 p)

theorem column_sub (i : R.L.Index) (x : (R.X.sub i).SourceIndex (R.Q.sub i)) (j : A.D.delta p) :
    R.column (.inr ⟨i,x⟩) j = (R.L.levi i).resΔ ⟨p,j⟩ ((R.X.sub i).indexFactors x).1 :=
  rfl

variable {R}

theorem Sources.image_column (L : R.Sources) (a : R.SourceIndex) (hn) :
    (A.D.B p).repr (R.Q.image (L.realize a hn)) = R.column a := by
  rcases a with x | ⟨i,x⟩
  · refine (fullColumn_eq (A := A) p
      (R.X.full.factors (R.X.full.realizeIndex L.full x hn)).1).trans ?_
    exact congrArg (fun d : A.D.ΔE × R.X.full.I.Stable => fullColumn (A := A) p d.1)
      (R.X.full.factors_realize L.full x hn)
  · exact congrArg (fun d : (R.L.levi i).M.D.ΔE × (R.X.sub i).I.Stable =>
      (A.D.B p).repr ((R.L.levi i).indΔ d.1 p))
      ((R.X.sub i).factors_realize (L.sub i) x hn)

end StableLevel

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p) (R : StableLevel A p S)
    (K : ∀ e, StableLevel (H.aux e) (H.q e) S)

/-- Group together all entries sent to the same ambient coordinate.
The original group already uses the ambient coordinates. -/
def flagColumn : H.FlagIndex R K → A.D.delta p → ℂ
  | .inl ⟨e,a⟩ => (A.C.proper.aux e).pushColumn p ((K e).column a.val)
  | .inr a => R.column a.val.val

variable {H R K}

theorem Sources.image_flagColumn (L : H.Sources R K) (a : H.FlagIndex R K) (hn)
    (j : A.D.delta p) :
    (A.D.B p).repr (H.flagImage R K (L.realizeFlag a hn)) j = H.flagColumn R K a j := by
  rcases a with ⟨e,a⟩ | a
  · refine ((A.C.proper.aux e).project_entry p (q := H.q e)
      ((K e).Q.image ((L.aux e).realize a.val hn)) j).trans ?_
    exact congrArg (fun c => (A.C.proper.aux e).pushColumn p (q := H.q e) c j)
      ((L.aux e).image_column a.val hn)
  · exact DFunLike.congr_fun (L.base.image_column a.val.val hn) j

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
