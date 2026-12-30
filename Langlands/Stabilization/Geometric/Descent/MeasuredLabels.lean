import Langlands.Stabilization.Geometric.Descent.MeasuredSupport

/-! # Measured rational descent on the full invariant basis -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {C : CoefficientFamilies.{u,v,w,r} A}
    {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    {e : A.Γ} {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple e)}
    {t : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K t}

/-- Retain the original lift and conjugator when the same rational class
is presented over a second label. -/
def RationalFibre.BoundedRep.reindex {c c' : χ.SS S} {d : RationalFibre q c}
    {d' : RationalFibre q c'} (p : RationalFibre.BoundedRep K d) (h : d.val = d'.val) :
    RationalFibre.BoundedRep K d' :=
  ⟨p.i, p.s, p.semisimple, h.symm.trans p.represents, p.bounded, p.elliptic, p.g, p.conjugates⟩

namespace MeasuredOrbit

private theorem same_part {e' : A.Γ} (h : A.semisimple e = A.semisimple e') : e.1 = e'.1 :=
  GlobalCentralTorus.Character.part_eq_of_mem (A.liesOver e) (h.symm ▸ A.liesOver e')

def relabel (X : MeasuredOrbit.{u,v,w,r} p) {b : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital b))}
    (hs : A.semisimple (A.orbital a) = A.semisimple (A.orbital b)) (hd : t.val = d.val) :
    MeasuredOrbit.{u,v,w,r} (A := A) (a := b) (p.reindex hd) where
  H := X.H
  l := X.l
  E := X.E
  U := X.U
  D := X.D
  C := X.C
  R := X.R
  measured := (congrArg₂ (MeasuredBlock X.R) (same_part hs) hs).mp X.measured

variable (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)

/-- An orbital label specifies the semisimple block for constructing the
rows. The index at which we evaluate the sum can be any label of that block. -/
structure Presentation (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    {e : A.Γ} (d : RationalFibre q (A.semisimple e)) where
  a : χ.OrbitalClass S
  same : A.semisimple (A.orbital a) = A.semisimple e
  t : RationalFibre q (A.semisimple (A.orbital a))
  index : t.val = d.val
  p : RationalFibre.BoundedRep (B.K h) t
  X : MeasuredOrbit.{u,v,w,r} p
  input : X.SystemInput B (B.a h)

structure LabelData (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (e : A.Γ) : Prop where
  admissible : A.admissibleΓ e
  projection : ∀ i ∈ A.Γell, A.semisimple i = A.semisimple e → i ∉ A.Γunip →
    (B.a h).Projection (q := q) C i (B.K h)
  cover : ∀ d : RationalFibre q (A.semisimple e), Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    Nonempty (Presentation B h d)

def LabelSelection (e : A.Γ) (g : RationalFibre q (A.semisimple e) → ℂ) : Prop :=
  ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) →
    ∃ Y : Presentation B h d, Y.X.atLabel e Y.X.C.aEndEll = g d

namespace LabelData

variable {B h} (O : LabelData B h e)
    (hl : DescendantLevelsStatement.{u}) (hp : UnipotentRawProjectionStatement.{u,v,w,r,u})
    (hdim : DescendantDimensionStatement.{u}) (hn : ¬ CentralΓ q A e)
    (ih : SmallerUnipotentComparison W G)

include O in
theorem projectsOver : (B.a h).ProjectsOver (q := q) C e (B.K h) := by
  intro i hi he
  by_cases hu : i ∈ A.Γunip
  · apply (B.source h).projection_of_unipotent hi hu
    rw [DistributionBasis.admissibleΓ, he]
    exact O.admissible
  exact O.projection i hi he hu

include O in
theorem ambient (hs : A.semisimple (A.orbital a) = A.semisimple e) :
    ProjectionData (q := q) C a (B.K h) (B.a h) := by
  refine ⟨(B.source h).unramified, ?_, (B.source h).good, (B.source h).adelic,
    W.elliptic h, fun i hi he => O.projectsOver i hi (he.trans hs)⟩
  rw [DistributionBasis.admissibleΓ, hs]
  exact O.admissible

def values : RationalFibre q (A.semisimple e) → ℂ :=
  RawInvariant.fibreValue (fun he => O.projectsOver _ he rfl)

include hl hp in
theorem eq_value (Y : Presentation B h d) : O.values d = Y.X.atLabel e Y.X.C.aEll := by
  by_cases he : e ∈ A.Γorb
  · obtain ⟨b, rfl⟩ := he
    let X := Y.X.relabel (b := b) (d := d) Y.same Y.index
    have J : X.SystemInput B (B.a h) :=
      ⟨Y.input.mem, Y.input.finite, Y.input.descent⟩
    exact (O.ambient (a := b) rfl).eq_value hl hp X J.inputs
  · have hne : e ∉ A.Γell := fun ⟨b, _, hb⟩ => he ⟨b, hb⟩
    rw [Y.X.atLabel_zero hl hp (O.ambient Y.same) Y.input.inputs (same_part Y.same).symm he,
      values, RawInvariant.fibreValue_zero _ hne, Pi.zero_apply]

include hl hp hdim hn ih in
theorem eq_endoscopic (Y : Presentation B h d) : O.values d = Y.X.atLabel e Y.X.C.aEndEll := by
  have hnc : ¬ CentralΓ q A (A.orbital Y.a) := by rw [CentralΓ, Y.same]; exact hn
  have hs := hdim rationalComponentRatio F G Q Y.X.H q Y.p.i Y.p.s Y.X.l Y.X.E
    (fun hc => hnc (Y.p.central_iff.mpr fun _ => hc))
  have he := Y.X.C.eqOn_unipotent coefficientRecursion (W.elliptic Y.input.mem)
    (ih _ Y.input.mem hs)
  rw [O.eq_value hl hp Y]
  unfold atLabel JordanSlice.GermTransport.lineOrbitSum
  congr 1
  apply congrArg finsum
  funext b
  exact congrArg (_ * ·) (he (Y.X.D.ΓunipAt_subset _ b.property)).symm

include hl hp hdim hn ih in
theorem selection_iff (g : RationalFibre q (A.semisimple e) → ℂ) :
    LabelSelection B h e g ↔
      ∀ d, Nonempty (RationalFibre.BoundedRep (B.K h) d) → O.values d = g d := by
  constructor
  · intro hg d hd
    obtain ⟨Y, he⟩ := hg d hd
    exact (O.eq_endoscopic hl hp hdim hn ih Y).trans he
  · intro hg d hd
    obtain ⟨Y⟩ := O.cover d hd
    exact ⟨Y, (O.eq_endoscopic hl hp hdim hn ih Y).symm.trans (hg d hd)⟩

include O hl hp hdim hn ih in
theorem unique : ∃! g, LabelSelection B h e g ∧
    ∀ d, IsEmpty (RationalFibre.BoundedRep (B.K h) d) → g d = 0 := by
  have hz (d) (hd : IsEmpty (RationalFibre.BoundedRep (B.K h) d)) : O.values d = 0 := by
    by_contra hn
    obtain ⟨p⟩ := RawInvariant.boundedRep_of_fibreValue_ne_zero _ hn
    exact hd.false p
  refine ⟨O.values, ⟨(O.selection_iff hl hp hdim hn ih _).mpr (fun _ _ => rfl), hz⟩, ?_⟩
  rintro g ⟨hg, hg0⟩
  funext d
  cases isEmpty_or_nonempty (RationalFibre.BoundedRep (B.K h) d) with
  | inl hd => exact (hg0 d hd).trans (hz d hd).symm
  | inr hd => exact ((O.selection_iff hl hp hdim hn ih _).mp hg d hd).symm

include O hl hp hdim hn ih in
theorem descent
    (hr : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun u => u.val.2.rep) d ≠ 0 →
        Nonempty (RationalFibre.BoundedRep (B.K h) d))
    {g : RationalFibre q (A.semisimple e) → ℂ} (hg : LabelSelection B h e g) :
    HasRationalSum (B.K h) (A.semisimple e) g (C.aEll e) := by
  intro b hb
  have hw : (fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d * g d) =
      fun d => fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d * O.values d := by
    funext d
    by_cases h0 : fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) b d = 0
    · rw [h0, zero_mul, zero_mul]
    rw [RationalFibre.fibreWeight_eq b hb] at h0
    rw [(O.selection_iff hl hp hdim hn ih _).mp hg d (hr d h0)]
  have ha := fun he => O.projectsOver _ he rfl
  exact ⟨(hw.trans (RawInvariant.weight_mul_fibreValue ha b hb)).symm ▸
    RawInvariant.support_fibreValue ha,
    (RawInvariant.sum_fibreValue ha (W.elliptic h) b hb).trans (congrArg finsum hw.symm)⟩

end LabelData
end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent
