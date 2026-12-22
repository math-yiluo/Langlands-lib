import Langlands.Stabilization.Geometric.UnipotentResidual
import Langlands.Stabilization.Geometric.OrbitalGeneration

/-! # The proper elliptic sum as a sum of projected auxiliary residuals -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

namespace AuxiliaryTransfer

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {V : Finset (Place F)} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (E : AuxiliaryTransfer D)

theorem imageVector_of_image {p : ζ.Part V} (d : ↥E.basis.Δ) (j : D.delta p)
    (h : E.image d = some ⟨p, j⟩) : E.imageVector p d.val = D.B p j := by
  have he : ∃ i : D.delta p, E.image ⟨d.val, d.property⟩ = some ⟨p, i⟩ := ⟨j, h⟩
  rw [imageVector, dite_eq_left d.property, dite_eq_left he]
  exact congrArg (D.B p) (eq_of_heq (Sigma.mk.inj (Option.some.inj
    (he.choose_spec.symm.trans h))).2)

theorem image_of_imageVector_ne_zero {p : ζ.Part V} {d : E.basis.ΔE}
    (h : E.imageVector p d ≠ 0) : ∃ hd : d ∈ E.basis.Δ,
      ∃ j : D.delta p, E.image ⟨d, hd⟩ = some ⟨p, j⟩ := by
  unfold imageVector at h
  split at h
  · rename_i hd
    exact ⟨hd, by split at h <;> first | assumption | contradiction⟩
  · contradiction

end AuxiliaryTransfer

namespace CoefficientCase

variable {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}

/-- The proper auxiliary families and their relevant identity parts at the
old level. The image condition concerns all stable pairs mapping into `p`. -/
structure IdentityAuxiliaries (A : CoefficientCase.{u,v,w,r} F) (p : A.ζ.Part A.V) where
  C : ∀ e, CoefficientFamilies.{u,v,w,r} (A.C.proper.aux e).basis
  uses : ∀ e, A.Uses e (C e)
  q : ∀ e, (A.C.proper.aux e).character.Part A.V
  unipotent : ∀ e, (A.C.proper.aux e).character.IsUnipotentPart A.V (q e)
  reflects : ∀ e (d : ↥(A.C.proper.aux e).basis.Δ) (j : A.D.delta p),
    (A.C.proper.aux e).image d = some ⟨p, j⟩ → d.val.1 = q e
  admissible : ∀ e j, (A.C.proper.aux e).basis.admissibleΔE ⟨q e, j⟩

namespace IdentityAuxiliaries

variable (H : A.IdentityAuxiliaries p)

/-- The smaller case at a proper representative. -/
abbrev aux (e : A.C.proper.reps.Index) := A.auxiliary e (H.C e)

/-- The old residual for a single auxiliary. -/
def residual (e : A.C.proper.reps.Index) : (A.C.proper.aux e).basis.U (H.q e) :=
  (H.C e).ellipticVector (H.q e) - (H.C e).properSum elliptic (H.q e)

private abbrev Label (A : CoefficientCase.{u,v,w,r} F) :=
  Σ e, (A.C.proper.aux e).basis.ΔE

private def label (x : A.C.proper.Fibre p) : Label A := ⟨x.val.1.1, x.val.1.2.val⟩

private theorem label_injective : Function.Injective (label (A := A) (p := p)) := by
  rintro ⟨⟨⟨e, ⟨d, hd⟩⟩, j⟩, hj⟩ ⟨⟨⟨e', ⟨d', hd'⟩⟩, j'⟩, hj'⟩ he
  change (⟨e, d⟩ : Label A) = ⟨e', d'⟩ at he
  cases he
  have h : j = j' := eq_of_heq (Sigma.mk.inj (Option.some.inj (hj.symm.trans hj'))).2
  subst j'
  rfl

private def value (a : Label A) : A.D.U p :=
  ((A.C.proper.aux a.1).weight : ℂ) •
    ((H.C a.1).residualCoordinates elliptic a.2.1 a.2.2 •
      (A.C.proper.aux a.1).imageVector p a.2)

private theorem lower_eq (e : A.C.proper.reps.Index) (d : ↥(A.C.proper.aux e).basis.Δ)
    (hd : d.val.1 = H.q e) : A.C.lower elliptic ⟨e, d⟩ =
      (H.C e).residualCoordinates elliptic d.val.1 d.val.2 := by
  have ha : (A.C.proper.aux e).basis.admissibleΔE d.val := by
    obtain ⟨⟨q, j⟩, _⟩ := d
    change q = H.q e at hd
    subst q
    exact H.admissible e j
  rw [(H.uses e d).2.2, ite_eq_left ha]
  rfl

private theorem value_label (x : A.C.proper.Fibre p) :
    H.value (label x) = (A.C.lowerFibre elliptic p x) • A.C.weight x • A.C.pullback x := by
  obtain ⟨⟨⟨e, d⟩, j⟩, h⟩ := x
  change ((A.C.proper.aux e).weight : ℂ) • ((H.C e).residualCoordinates elliptic d.val.1 d.val.2 •
    (A.C.proper.aux e).imageVector p d.val) =
    A.C.lower elliptic ⟨e, d⟩ • ((A.C.proper.aux e).weight : ℂ) • A.D.B p j
  rw [H.lower_eq e d (H.reflects e d j h), (A.C.proper.aux e).imageVector_of_image d j h,
    smul_comm]

private def labels [Fintype A.C.proper.reps.Index] : Finset (Label A) :=
  Finset.univ.sigma fun e => ((H.C e).residualCoordinates elliptic (H.q e)).support.map
    (Function.Embedding.sigmaMk (H.q e))

variable [Fintype A.C.proper.reps.Index]

private theorem mapsTo : Set.MapsTo (label (A := A) (p := p))
    (↑(A.C.lowerFibre elliptic p).support) ↑H.labels := by
  rintro ⟨⟨⟨e, ⟨⟨q, j⟩, hd⟩⟩, i⟩, h⟩ hx
  have he : q = H.q e := H.reflects e _ i h
  subst q
  have hn : A.C.lower elliptic ⟨e, ⟨⟨H.q e, j⟩, hd⟩⟩ ≠ 0 := Finsupp.mem_support_iff.mp hx
  rw [H.lower_eq _ _ rfl] at hn
  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
    Finset.mem_map.mpr ⟨j, Finsupp.mem_support_iff.mpr hn, rfl⟩⟩

private theorem value_zero (a : Label A) (ha : a ∈ H.labels)
    (h : a ∉ (label (A := A) (p := p)) '' (↑(A.C.lowerFibre elliptic p).support : Set _)) :
    H.value a = 0 := by
  rcases a with ⟨e, d⟩
  have hm : d ∈ ((H.C e).residualCoordinates elliptic (H.q e)).support.map
      (Function.Embedding.sigmaMk (H.q e)) := (Finset.mem_sigma.mp ha).2
  obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hm
  change (⟨H.q e, j⟩ : (A.C.proper.aux e).basis.ΔE) = d at he
  subst d
  have hz : (A.C.proper.aux e).imageVector p ⟨H.q e, j⟩ = 0 := by
    by_contra hn
    obtain ⟨hd, i, hi⟩ := (A.C.proper.aux e).image_of_imageVector_ne_zero hn
    apply h
    refine ⟨⟨⟨⟨e, ⟨⟨H.q e, j⟩, hd⟩⟩, i⟩, hi⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    change A.C.lower elliptic ⟨e, ⟨⟨H.q e, j⟩, hd⟩⟩ ≠ 0
    rw [H.lower_eq _ _ rfl]
    exact Finsupp.mem_support_iff.mp hj
  simp [value, hz]

/-- Project each auxiliary residual, retaining the representative weight
and taking all preimages of a target basis index. -/
theorem properSum_eq_project : A.C.properSum elliptic p =
    ∑ e, ((A.C.proper.aux e).weight : ℂ) •
      (A.C.proper.aux e).project p (H.q e) (H.residual e) := by
  calc
    _ = ∑ a ∈ H.labels, H.value a := by
      rw [CoefficientFamilies.properSum, CoefficientFibre.proper,
        Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_of_injOn label label_injective.injOn H.mapsTo H.value_zero
        (fun x _ => (H.value_label x).symm)
    _ = _ := by
      rw [labels, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_map, AuxiliaryTransfer.project, LinearMap.comp_apply,
        Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
      rfl

end IdentityAuxiliaries
end CoefficientCase
end Langlands.Stabilization.Geometric
