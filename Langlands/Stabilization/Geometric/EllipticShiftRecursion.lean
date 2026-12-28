import Langlands.Stabilization.Geometric.Descent.BasisTransport
import Langlands.Stabilization.Geometric.CoefficientInductionProof

/-! # Translation of elliptic coefficients before stable restriction -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange Descent

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {C : CoefficientFamilies.{u,v,w,r} D}

namespace Descent.BasisTransport

variable (P : BasisTransport D D)

/-- A permutation on proper pairs over the given permutation on target labels. -/
structure ProperPairs (C : CoefficientFamilies.{u,v,w,r} D) where
  perm : C.proper.Pair ≃ C.proper.Pair
  image : ∀ x, (C.proper.aux (perm x).1).image (perm x).2 =
    Option.map P.endoscopic ((C.proper.aux x.1).image x.2)
  weight : ∀ x, (C.proper.aux (perm x).1).weight = (C.proper.aux x.1).weight
  coeff : ∀ x, C.lower elliptic (perm x) = C.lower elliptic x

variable {P} (L : P.ProperPairs C)

def ProperPairs.fibre (p : ζ.Part S) : C.proper.Fibre p ≃ C.proper.Fibre (P.part p) :=
  (L.perm.prodCongr (P.delta p)).subtypeEquiv (by
    rintro ⟨x,j⟩
    change (C.proper.aux x.1).image x.2 = some ⟨p,j⟩ ↔
      (C.proper.aux (L.perm x).1).image (L.perm x).2 =
        some (P.endoscopic ⟨p,j⟩)
    rw [L.image]
    cases (C.proper.aux x.1).image x.2 <;> simp)

theorem ProperPairs.coeff_fibre (p : ζ.Part S) (x : C.proper.Fibre p) :
    C.lowerFibre elliptic (P.part p) (L.fibre p x) = C.lowerFibre elliptic p x :=
  L.coeff x.val.1

include L in
theorem proper_pull (p : ζ.Part S) :
    P.pull p (C.properSum elliptic (P.part p)) = C.properSum elliptic p := by
  have hb (j : D.delta p) : P.pull p (D.B (P.part p) (P.delta p j)) = D.B p j := by
    apply Subtype.ext
    ext f
    exact (P.evaluate p _ f).trans (P.extended p j f)
  simp only [CoefficientFamilies.properSum,CoefficientFibre.proper,
    Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  symm
  refine Finset.sum_equiv (L.fibre p) (fun x => ?_) (fun x _ => ?_)
  · rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,L.coeff_fibre]
  · rw [L.coeff_fibre]
    have hw : C.weight (L.fibre p x) = C.weight x :=
      congrArg (fun t : ℚ => (t : ℂ)) (L.weight x.val.1)
    rw [hw]
    exact congrArg (fun y => C.lowerFibre elliptic p x • C.weight x • y) (hb x.val.2).symm

variable (hI : ∀ a, C.aEll (P.invariant a) = C.aEll a)

include hI in
theorem invariant_pull (p : ζ.Part S) :
    P.pull p ((D.A (P.part p)).repr.symm (C.invariant elliptic (P.part p))) =
      (D.A p).repr.symm (C.invariant elliptic p) := by
  apply (D.A p).repr.injective
  ext i
  rw [P.repr_A,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hI ⟨p,i⟩

include L hI in
theorem residual_pull (p : ζ.Part S) :
    P.pull p ((D.B (P.part p)).repr.symm (C.residualCoordinates elliptic (P.part p))) =
      (D.B p).repr.symm (C.residualCoordinates elliptic p) := by
  simp only [CoefficientFamilies.residualCoordinates,CoefficientFibre.stableCoeff,
    LinearEquiv.symm_apply_apply,CoefficientFibre.residual,map_sub,
    invariant_pull hI,proper_pull L]

include L hI in
theorem residual_shift (d : D.ΔE) :
    C.residualCoordinates elliptic (P.endoscopic d).1 (P.endoscopic d).2 =
      C.residualCoordinates elliptic d.1 d.2 := by
  obtain ⟨p,j⟩ := d
  have he := P.repr_B p ((D.B (P.part p)).repr.symm (C.residualCoordinates elliptic (P.part p))) j
  rw [residual_pull L hI,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at he
  exact he.symm

include L hI in
theorem endoscopic_shift (a : D.Γ) : C.aEndEll (P.invariant a) = C.aEndEll a := by
  obtain ⟨p,i⟩ := a
  have he := P.repr_A p (C.properSum elliptic (P.part p) +
    if decide G.toMultipleGroup.IsQuasiSplit then
      (D.B (P.part p)).repr.symm (C.residualCoordinates elliptic (P.part p)) else 0) i
  rw [map_add,proper_pull L,apply_ite (P.pull p),residual_pull L hI,map_zero] at he
  exact he.symm

/-- Restriction of a basis transport to the actual stable labels. -/
def onStable (P : BasisTransport D D) : ↥D.Δ ≃ ↥D.Δ :=
  P.endoscopic.subtypeEquiv fun d => (P.stable_iff d).symm

end Descent.BasisTransport

namespace CoefficientSystem

/-- The shifts are specified on the input bases. Compatible transport on the
proper groups may depend on both the shift and the representative. -/
structure EllipticShifts (M : CoefficientSystem.{u,v,w,r} F) where
  shifts : ∀ i : ↥M.settings, Set (BasisTransport i.val.D i.val.D)
  invariant : ∀ i, ∀ P ∈ shifts i, ∀ a : i.val.D.Γ,
    M.invariant i elliptic (P.invariant a).1 (P.invariant a).2 = M.invariant i elliptic a.1 a.2
  transfer : ∀ i, ∀ P ∈ shifts i, ∀ e, ∃ L ∈ shifts (M.next i e),
    ∀ x : ↥((M.transfers i).aux e).basis.Δ,
      ((M.transfers i).aux e).image (L.onStable x) =
        Option.map P.endoscopic (((M.transfers i).aux e).image x) ∧
      (((M.transfers i).aux e).basis.admissibleΔE (L.onStable x).val ↔
        ((M.transfers i).aux e).basis.admissibleΔE x.val)

namespace EllipticShifts

variable {M : CoefficientSystem.{u,v,w,r} F} (R : M.EllipticShifts)
    {b : ∀ i, M.Lower i} (hb : M.IsSolution b)

include hb in
theorem compatible_pairs (i : ↥M.settings) :
    ∀ P ∈ R.shifts i, Nonempty (P.ProperPairs (M.families i (b i))) := by
  apply (measure fun j : ↥M.settings => j.val.G.inductionRank).wf.induction i
  intro j ih P hP
  choose L hL he using R.transfer j P hP
  let σ : (M.transfers j).Pair ≃ (M.transfers j).Pair :=
    Equiv.sigmaCongrRight fun e => (L e).onStable
  refine ⟨⟨σ,?_,?_,?_⟩⟩
  · exact fun x => (he x.1 x.2).1
  · exact fun _ => rfl
  · rintro ⟨e,x⟩
    obtain ⟨U⟩ := ih (M.next j e) ((coefficientInduction M).1 j e) (L e) (hL e)
    have hx := (hb j e x).2.2
    have hy := (hb j e ((L e).onStable x)).2.2
    refine hy.trans (Eq.trans ?_ hx.symm)
    exact if_congr (he e x).2 ((L e).residual_shift U (R.invariant _ _ (hL e)) x.val) rfl

include hb in
theorem covariance (i : ↥M.settings) (P : BasisTransport i.val.D i.val.D) (hP : P ∈ R.shifts i) :
    let C := M.families i (b i)
    (∀ a, C.aEll (P.invariant a) = C.aEll a) ∧
    (∀ a, C.aEndEll (P.invariant a) = C.aEndEll a) ∧
    ∀ h d, C.bEll h (P.endoscopic d) = C.bEll h d := by
  obtain ⟨U⟩ := R.compatible_pairs hb i P hP
  exact ⟨R.invariant i P hP, P.endoscopic_shift U (R.invariant i P hP),
    fun _ => P.residual_shift U (R.invariant i P hP)⟩

end EllipticShifts
end CoefficientSystem
end Langlands.Stabilization.Geometric
