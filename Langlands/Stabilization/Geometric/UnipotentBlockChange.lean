import Langlands.Stabilization.Geometric.UnipotentSelectedColumns
import Langlands.Stabilization.Geometric.UnipotentVisibleTransport

/-! # Simultaneous change of stable indices and their normalized tests -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F]
    {S : Finset (Place F)} {M : CoefficientSystem.{0,0,0,0} F} {R : M.Resolved}

namespace CoefficientSystem.Resolved.StableBlock

/-- A single isomorphism of test spaces works for every member of the
stable block. The matching includes the recursive coefficient changes. -/
structure Change (U V : R.StableBlock S) where
  matching : StableLeviLabel.Matching R U.label V.label
  test : U.B.T.space ≃ₗ[ℂ] V.B.T.space
  compatible : ∀ i f, StableLeviLabel.Compatible (a := U.label i)
    (b := V.label (matching.index i)) f (test f)
  null : ∀ f, test f ∈ V.B.D.stablyNull ↔ f ∈ U.B.D.stablyNull

namespace Change

variable {U V W : R.StableBlock S}

def refl (U : R.StableBlock S) : U.Change U where
  matching := .of_eq R (Equiv.refl _) (fun _ => U.atIdentity.member) (fun _ => rfl)
  test := LinearEquiv.refl ℂ _
  compatible i f := .stable (by simp)
  null _ := Iff.rfl

def symm (C : U.Change V) : V.Change U where
  matching := C.matching.symm
  test := C.test.symm
  compatible i f := by
    have h := (C.compatible (C.matching.index.symm i) (C.test.symm f)).symm
    rw [Equiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
    exact h
  null f := by rw [← C.null,LinearEquiv.apply_symm_apply]

def trans (C : U.Change V) (D : V.Change W) : U.Change W where
  matching := C.matching.trans D.matching
  test := C.test.trans D.test
  compatible i f := (C.compatible i f).trans (D.compatible (C.matching.index i) (C.test f))
  null f := (D.null (C.test f)).trans (C.null f)

theorem congr (C : U.Change V) (i : U.Index) (f : U.B.T.space) (g : V.B.T.space)
    (h : C.test f - g ∈ V.B.D.stablyNull) :
    StableLeviLabel.Compatible (a := U.label i) (b := V.label (C.matching.index i)) f g :=
  (C.compatible i f).trans (.stable h)

def Respects (C : U.Change V) (s : Set U.Index) (t : Set V.Index) : Prop :=
  ∀ i, i ∈ s ↔ C.matching.index i ∈ t

variable {C : U.Change V} {D : V.Change W} {s : Set U.Index} {t : Set V.Index} {r : Set W.Index}

theorem Respects.symm (h : C.Respects s t) : C.symm.Respects t s := by
  intro i
  change i ∈ t ↔ C.matching.index.symm i ∈ s
  simpa using (h (C.matching.index.symm i)).symm

theorem Respects.trans (h : C.Respects s t) (k : D.Respects t r) :
    (C.trans D).Respects s r := fun i => (h i).trans (k _)

end Change
end CoefficientSystem.Resolved.StableBlock

namespace Descent.EllipticTransport

variable {G H : GlobalKGroup F} {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    (X : EllipticTransport M D E) (R : M.Resolved)

def sourceBlock (hq : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part S)
    (hp : ζ.IsUnipotentPart S p) : R.StableBlock S where
  B := M.problem X.sourceIndex (R.b X.sourceIndex)
  part := p
  atIdentity := ⟨⟨X.sourceIndex,rfl⟩,rfl,hp⟩
  quasi := hq

def targetBlock (hq : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part S)
    (hp' : ξ.IsUnipotentPart S (X.basis.part p)) : R.StableBlock S where
  B := M.problem X.targetIndex (R.b X.targetIndex)
  part := X.basis.part p
  atIdentity := ⟨⟨X.targetIndex,rfl⟩,rfl,hp'⟩
  quasi := X.quasi.mp hq

/-- The measured comparison of labels is induced by the same test map
as the comparison of the individual stable evaluations. -/
def measuredChange (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0}) {q : GlobalCentralExtension H G}
    (h : X.basis.PullsTests q)
    (hI : ∀ f ∈ T.adm, (X.left R.b).invariantForm elliptic f =
      (X.right R.b).invariantForm elliptic (X.basis.test f))
    (hq : G.toMultipleGroup.IsQuasiSplit) (p : ζ.Part S) (hp : ζ.IsUnipotentPart S p) :
    (X.sourceBlock R hq p hp).Change (X.targetBlock R hq p
      ((X.measuredKernels R A hl hc h).identity X.weyl X.variation hp)) where
  matching := X.matchIdentity R A hl hc h hI hq p hp
  test := X.basis.test
  null := X.basis.null
  compatible d f := by
    let P : X.Selection R :=
      { quasi := hq
        d := ⟨⟨p,d.val⟩,d.property.2⟩
        srcEll := d.property
        srcAdm := D.admissibleΔE_of_identity _ hp
        tgtEll := (X.measuredFibre R A hl hc h p hp d).property
        tgtAdm := E.admissibleΔE_of_identity _
          ((X.measuredKernels R A hl hc h).identity X.weyl X.variation hp) }
    exact StableLeviLabel.Compatible.change (P.change hI) ⟨rfl,rfl⟩

variable {a : AuxiliaryTransfer D} {b : AuxiliaryTransfer E}
    (Q : EllipticTransport M a.basis b.basis)

/-- Detection for the proper pair is invariant on the whole measured
stable block, even for an index with zero transfer. -/
theorem measuredChange_visible (A : R.RawFamilies) (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hc : ConjugacyMeasureStatement.{0}) {q : GlobalCentralExtension b.H a.H}
    (h : Q.basis.PullsTests q)
    (hI : ∀ g ∈ a.tests.adm, (Q.left R.b).invariantForm elliptic g =
      (Q.right R.b).invariantForm elliptic (Q.basis.test g))
    (p : a.character.Part S) (hp : a.character.IsUnipotentPart S p)
    (P : BasisTransport D E) (hw : ζ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (ha : a.HasTransfer ∧ a.MatchesBasis) (hb : b.HasTransfer ∧ b.MatchesBasis)
    (ta : a.ToralImages) (tb : b.ToralImages) (hm : a.Intertwines b P Q.basis)
    {r : ζ.Part S} (hr : ζ.IsUnipotentPart S r) (hr' : ξ.IsUnipotentPart S (P.part r)) :
    (Q.measuredChange R A hl hc h hI a.quasiSplit p hp).Respects
      {i | a.Visible ⟨⟨p,i.val⟩,i.property.2⟩}
      {i | b.Visible ⟨⟨Q.basis.part p,i.val⟩,i.property.2⟩} := by
  intro i
  exact hm.visible ha.2 hb.2 hw hv ta tb hr hr' ⟨⟨p,i.val⟩,i.property.2⟩ hp
    ((Q.measuredKernels R A hl hc h).identity Q.weyl Q.variation hp) ha.1 hb.1

end Descent.EllipticTransport
end Langlands.Stabilization.Geometric
