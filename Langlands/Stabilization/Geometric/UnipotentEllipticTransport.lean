import Langlands.Stabilization.Geometric.UnipotentEllipticLabels
import Langlands.Stabilization.Geometric.Descent.NoncentralTransport
import Langlands.Stabilization.Geometric.Descent.CentralQuotientProduct

/-! Recover ellipticity on transported stable labels from ordinary global classes. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

/-- The ordinary contribution to the extended elliptic set only uses
ordinary elliptic indices of the same part. -/
theorem inverse_witness (p : ζ.Part S) (j : D.delta p) :
    (∃ a ∈ D.Γell, D.inverse a ⟨p,j⟩ ≠ 0) ↔
      ∃ i, (⟨p,i⟩ : D.Γ) ∈ D.Γell ∧ (D.B p).repr (D.A p i) j ≠ 0 := by
  constructor
  · rintro ⟨⟨q,i⟩,hi,h⟩
    have hs := Finsupp.mem_support_iff.mpr h
    rw [DistributionBasis.inverse,Finsupp.support_embDomain] at hs
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hs
    have he : q = p := (Sigma.mk.inj hk).1
    subst q
    refine ⟨i,hi,?_⟩
    exact (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p)
      ((D.B p).repr (D.A p i)) j).symm.trans_ne h
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨p,i⟩,hi,(Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p)
      ((D.B p).repr (D.A p i)) j).trans_ne h⟩

theorem inverse_entry (P : BasisTransport D E) (p : ζ.Part S) (i : D.gamma p) (j : D.delta p) :
    (D.B p).repr (D.A p i) j =
      (E.B (P.part p)).repr (E.A (P.part p) (P.gamma p i)) (P.delta p j) := by
  rw [← P.repr_B,pull,Module.Basis.equiv_symm,Module.Basis.equiv_apply,Equiv.symm_apply_apply]

/-- A correspondence of the globally elliptic orbital classes on the
given part. Ellipticity here includes boundedness outside `S`. -/
structure RationalClasses (P : BasisTransport D E) (p : ζ.Part S) : Prop where
  forward : ∀ c : ζ.OrbitalClass S, GlobalCentralTorus.IsGlobalElliptic G S c.val →
    (D.orbital c).1 = p → ∃ d : ξ.OrbitalClass S,
      GlobalCentralTorus.IsGlobalElliptic H S d.val ∧ E.orbital d = P.invariant (D.orbital c)
  backward : ∀ d : ξ.OrbitalClass S, GlobalCentralTorus.IsGlobalElliptic H S d.val →
    (E.orbital d).1 = P.part p → ∃ c : ζ.OrbitalClass S,
      GlobalCentralTorus.IsGlobalElliptic G S c.val ∧ E.orbital d = P.invariant (D.orbital c)

theorem RationalClasses.ordinary {P : BasisTransport D E} {p : ζ.Part S}
    (h : P.RationalClasses p) (i : D.gamma p) :
    (⟨p,i⟩ : D.Γ) ∈ D.Γell ↔ (⟨P.part p,P.gamma p i⟩ : E.Γ) ∈ E.Γell := by
  constructor
  · rintro ⟨c,hc,he⟩
    obtain ⟨d,hd,hd'⟩ := h.forward c hc (congrArg Sigma.fst he)
    exact ⟨d,hd,hd'.trans (congrArg P.invariant he)⟩
  · rintro ⟨d,hd,he⟩
    obtain ⟨c,hc,hc'⟩ := h.backward d hd (congrArg Sigma.fst he)
    exact ⟨c,hc,P.invariant.injective (hc'.symm.trans he)⟩

theorem RationalClasses.witness {P : BasisTransport D E} {p : ζ.Part S}
    (h : P.RationalClasses p) (j : D.delta p) :
    (∃ a ∈ D.Γell, D.inverse a ⟨p,j⟩ ≠ 0) ↔
      ∃ a ∈ E.Γell, E.inverse a ⟨P.part p,P.delta p j⟩ ≠ 0 := by
  rw [inverse_witness,inverse_witness,← (P.gamma p).exists_congr_right]
  exact exists_congr fun i => and_congr (h.ordinary i) (by rw [P.inverse_entry])

end BasisTransport

namespace EllipticTransport

variable (X : EllipticTransport M D E) (R : M.Resolved)

def properPairs : (M.transfers X.sourceIndex).Pair ≃ (M.transfers X.targetIndex).Pair :=
  Equiv.sigmaCongr X.proper.index X.label

theorem lowerEll_iff (a : (M.transfers X.sourceIndex).Pair) :
    a ∈ (X.left R.b).lowerEll ↔ X.properPairs a ∈ (X.right R.b).lowerEll := by
  have h := ProperTransport.sameLabel_properties R (X.proper.common a.1) a.2
  exact ((R.solves X.sourceIndex a.1 a.2).1.trans h.1).trans
    (R.solves X.targetIndex (X.proper.index a.1) (X.label a.1 a.2)).1.symm

theorem extended_elliptic (p : ζ.Part S) (hp : elliptic.allowed p)
    (hc : X.basis.RationalClasses p) (j : D.delta p) :
    (⟨p,j⟩ : D.ΔE) ∈ (X.left R.b).ΔEell ↔
      (⟨X.basis.part p,X.basis.delta p j⟩ : E.ΔE) ∈ (X.right R.b).ΔEell := by
  refine or_congr (hc.witness j) ?_
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨X.properPairs a,(X.lowerEll_iff R a).mp ha,(X.image_iff a.1 a.2 p hp j).mp he⟩
  · rintro ⟨b,hb,he⟩
    obtain ⟨a,rfl⟩ := X.properPairs.surjective b
    exact ⟨a,(X.lowerEll_iff R a).mpr hb,(X.image_iff a.1 a.2 p hp j).mpr he⟩

theorem stable_elliptic (d : D.ΔE) (ha : D.admissibleΔE d)
    (hc : X.basis.RationalClasses d.1) :
    d ∈ (X.left R.b).Δell ↔ X.basis.endoscopic d ∈ (X.right R.b).Δell :=
  and_congr (X.extended_elliptic R d.1 ((((localization D).2.2 X.weyl).2.1 d).mp ha) hc d.2)
    (X.basis.stable_iff d).symm

def select (hw : ξ.WeylConstant S) (hq : G.toMultipleGroup.IsQuasiSplit)
    (d : ↥D.Δ) (he : d.val ∈ (X.left R.b).Δell) (ha : D.admissibleΔE d.val)
    (hc : X.basis.RationalClasses d.val.1) : X.Selection R where
  quasi := hq
  d := d
  srcEll := he
  srcAdm := ha
  tgtEll := (X.stable_elliptic R d.val ha hc).mp he
  tgtAdm := X.admissible_extended (q := QuotientFrame.globalExtension Z)
    (r := QuotientFrame.globalExtension Y) hw d.val ha

/-- Transport every admissible stable elliptic label on this part. -/
def stableFibre (p : ζ.Part S) (hp : elliptic.allowed p)
    (hc : X.basis.RationalClasses p) :
    {j : D.delta p // (⟨p,j⟩ : D.ΔE) ∈ (X.left R.b).Δell} ≃
    {j : E.delta (X.basis.part p) // (⟨X.basis.part p,j⟩ : E.ΔE) ∈ (X.right R.b).Δell} :=
  (X.basis.delta p).subtypeEquiv (fun j =>
    and_congr (X.extended_elliptic R p hp hc j) (X.basis.stable_iff ⟨p,j⟩).symm)

end EllipticTransport
end Langlands.Stabilization.Geometric.Descent
