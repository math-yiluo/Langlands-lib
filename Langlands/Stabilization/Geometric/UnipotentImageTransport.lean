import Langlands.Stabilization.Geometric.Descent.EllipticTransport

/-! Locate a proper transfer image after changing the auxiliary presentation. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F}

namespace BasisTransport

/-- The distribution attached to one possible image, with zero for an
irrelevant source. -/
def imageBlocks (D : DistributionBasis ζ S T) : Option D.ΔE → D.Blocks
  | none => 0
  | some ⟨p,j⟩ => Pi.single p (D.B p j)

theorem image_finite (d : Option D.ΔE) : D.FiniteOnSupports (imageBlocks D d) := by
  intro X _
  cases d with
  | none => simp [imageBlocks]
  | some d =>
    obtain ⟨p,j⟩ := d
    apply (Set.finite_singleton p).subset
    intro q h
    by_contra hn
    exact h.1 (Pi.single_eq_of_ne hn _)

theorem image_eval (d : Option D.ΔE) (f : T.space) :
    D.blockSum (imageBlocks D d) f = match d with
      | none => 0
      | some δ => D.endoscopic δ f := by
  rcases d with _|⟨p,j⟩
  · simp [DistributionBasis.blockSum,imageBlocks]
  · unfold DistributionBasis.blockSum
    rw [finsum_eq_single _ p]
    · simp [imageBlocks,DistributionBasis.endoscopic]
    · intro q h
      simp [imageBlocks,Pi.single_eq_of_ne h]

theorem image_coord (d : Option D.ΔE) (p : ζ.Part S) (j : D.delta p) :
    (D.B p).repr (imageBlocks D d p) j ≠ 0 ↔ d = some ⟨p,j⟩ := by
  rcases d with _|⟨q,k⟩
  · simp [imageBlocks]
  · by_cases h : p = q
    · subst q
      simp [imageBlocks,Module.Basis.repr_self,Finsupp.single_apply]
    · exact iff_of_false (by simp [imageBlocks,Pi.single_eq_of_ne h])
        (fun he => h (Sigma.mk.inj (Option.some.inj he)).1.symm)

theorem image_iff (P : BasisTransport D E) (hw : ζ.WeylConstant S)
    (hv : D.LocalVariation elliptic) (d : Option D.ΔE) (e : Option E.ΔE)
    (he : ∀ f ∈ T.adm, D.blockSum (imageBlocks D d) f =
      E.blockSum (imageBlocks E e) (P.test f))
    (p : ζ.Part S) (hp : elliptic.allowed p) (j : D.delta p) :
    d = some ⟨p,j⟩ ↔ e = some ⟨P.part p,P.delta p j⟩ := by
  rw [← image_coord,← image_coord,P.compare hw hv (image_finite d) (image_finite e) he p hp,
    P.repr_B]

end BasisTransport

namespace ProperTransport

variable {i j : ↥M.settings}

def sameLabel (h : i = j) : ↥i.val.D.Δ ≃ ↥j.val.D.Δ := by
  subst j
  exact Equiv.refl _

theorem sameLabel_eval (h : i = j) (d : ↥i.val.D.Δ) (g : i.val.T.space) (g' : j.val.T.space)
    (ht : sameTest (M := M) h g - g' ∈ j.val.D.stablyNull) :
    i.val.D.endoscopic d.val g = j.val.D.endoscopic (sameLabel (M := M) h d).val g' := by
  subst j
  have he : i.val.D.endoscopic d.val (g - g') = 0 := d.property ht
  rw [map_sub,sub_eq_zero] at he
  exact he

end ProperTransport

namespace EllipticTransport

variable (X : EllipticTransport M D E)

open BasisTransport ProperTransport

abbrev sourceIndex : ↥M.settings := ⟨_,X.src⟩
abbrev targetIndex : ↥M.settings := ⟨_,X.tgt⟩

def label (a : (M.transfers X.sourceIndex).reps.Index) :
    ↥((M.transfers X.sourceIndex).aux a).basis.Δ ≃
      ↥((M.transfers X.targetIndex).aux (X.proper.index a)).basis.Δ :=
  sameLabel (M := M) (X.proper.common a)

/-- One stable auxiliary label gives equal distributions on the
admissible tests on which the two transfers are compared. -/
theorem image_eval_eq (a : (M.transfers X.sourceIndex).reps.Index)
    (d : ↥((M.transfers X.sourceIndex).aux a).basis.Δ) (f : T.space) (hf : f ∈ T.adm) :
    D.blockSum (imageBlocks D (((M.transfers X.sourceIndex).aux a).image d)) f =
    E.blockSum (imageBlocks E (((M.transfers X.targetIndex).aux (X.proper.index a)).image
      (X.label a d))) (X.basis.test f) := by
  obtain ⟨g,hg⟩ := (X.srcMatches a).1.1 f
  obtain ⟨g',hg'⟩ := (X.tgtMatches (X.proper.index a)).1.1 (X.basis.test f)
  have h := sameLabel_eval (M := M) (X.proper.common a) d g g'
    (X.proper.transfer f hf a g g' hg hg')
  exact (image_eval _ f).trans (((X.srcMatches a).2 _ _ hg d).symm.trans
    (h.trans (((X.tgtMatches _).2 _ _ hg' (X.label a d)).trans (image_eval _ _).symm)))

/-- Each allowed source coordinate detects the corresponding target
coordinate, including the test for absence at that coordinate. -/
theorem image_iff (a : (M.transfers X.sourceIndex).reps.Index)
    (d : ↥((M.transfers X.sourceIndex).aux a).basis.Δ)
    (p : ζ.Part S) (hp : elliptic.allowed p) (j : D.delta p) :
    ((M.transfers X.sourceIndex).aux a).image d = some ⟨p,j⟩ ↔
      ((M.transfers X.targetIndex).aux (X.proper.index a)).image (X.label a d) =
        some ⟨X.basis.part p,X.basis.delta p j⟩ :=
  X.basis.image_iff X.weyl X.variation _ _ (X.image_eval_eq a d) p hp j

end EllipticTransport
end Langlands.Stabilization.Geometric.Descent
