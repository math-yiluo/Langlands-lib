import Langlands.Stabilization.Geometric.Descent.MeasuredSupport
import Langlands.Stabilization.Geometric.Descent.UnipotentCoordinates
import Langlands.Stabilization.Geometric.UnipotentInductionProof
import Langlands.Stabilization.Geometric.CoefficientRecursionProof

/-! # Expanding a measured unipotent term by transfer labels -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F} {S : Finset (Place F)}

namespace CoefficientFamilies

variable {Z : GlobalCentralTorus G} {χ : Z.Character} {T : GeometricTests χ S}
    {D : DistributionBasis χ S T} (C : CoefficientFamilies.{u,v,w,r} D)

/-- The unique part containing the unipotent indices. -/
def _root_.Langlands.Stabilization.Geometric.GlobalCentralTorus.Character.identityPart
    (χ : Z.Character) (S : Finset (Place F)) : χ.Part S :=
  (χ.existsUnique_unipotentPart S).exists.choose

local notation "p₀" => χ.identityPart S

/-- Residual terms are present only in the quasi-split case. -/
def unipotentResidual : Finset (D.delta (p₀)) :=
  if G.toMultipleGroup.IsQuasiSplit then (C.residualCoordinates elliptic (p₀)).support else ∅

/-- The two contributions to the elliptic recursion in the unipotent part.
Different proper preimages of a single label remain separate. -/
abbrev UnipotentRow := ↥(C.lowerFibre elliptic (p₀)).support ⊕ ↥C.unipotentResidual

/-- Transfer label of a proper or residual term. -/
def unipotentLabel : C.UnipotentRow → D.ΔE
  | .inl x => ⟨p₀, x.val.val.2⟩
  | .inr y => ⟨p₀, y.val⟩

/-- Include the proper weight only on the first summand. -/
def unipotentCoeff : C.UnipotentRow → ℂ
  | .inl x => C.weight x.val * C.lower elliptic x.val.val.1
  | .inr y => C.residualCoordinates elliptic (p₀) y.val

theorem unipotentLabel_mem (x : C.UnipotentRow) : C.unipotentLabel x ∈ D.ΔEunipSupport := by
  rw [D.mem_ΔEunipSupport_iff_part]
  cases x <;> exact (χ.existsUnique_unipotentPart S).exists.choose_spec

theorem unipotentLabel_elliptic (hC : C.EllipticInputs) (x : C.UnipotentRow) :
    C.unipotentLabel x ∈ C.ΔEell := by
  cases x with
  | inl x =>
    have hn : C.lower elliptic x.val.val.1 ≠ 0 := Finsupp.mem_support_iff.mp x.property
    exact Or.inr ⟨x.val.val.1, (hC.2 _ hn).1, x.val.property⟩
  | inr y =>
    apply ((coefficientRecursion C).2.2.2.2.2.2 hC).1
    have hy := y.property
    unfold unipotentResidual at hy
    split at hy
    · exact Finsupp.mem_support_iff.mp hy
    · exact (Finset.notMem_empty _ hy).elim

/-- The recursion uses the same finite collection of rows at every unipotent index. -/
theorem aEndEll_unipotent (b : D.Γ) (hb : b ∈ D.Γunip) :
    C.aEndEll b = ∑ x : C.UnipotentRow, C.unipotentCoeff x * D.transfer (C.unipotentLabel x) b := by
  obtain ⟨p, i⟩ := b
  have he : p = p₀ := ((D.mem_Γunip_iff_part _).mp hb).unique
    (χ.existsUnique_unipotentPart S).exists.choose_spec
  subst p
  rw [aEndEll, (coefficientRecursion C).2.2.1, expanded, Fintype.sum_sum_type]
  congr 1
  · exact (Finset.sum_attach _ _).symm
  · change _ = ∑ y : ↥C.unipotentResidual, C.residualCoordinates elliptic (p₀) y.val *
      D.transfer ⟨p₀, y.val⟩ _
    refine Eq.trans ?_ (Finset.sum_attach C.unipotentResidual
      (fun y => C.residualCoordinates elliptic (p₀) y * D.transfer ⟨p₀, y⟩ ⟨p₀, i⟩)).symm
    unfold unipotentResidual
    split <;> simp only [Finset.sum_empty]

end CoefficientFamilies

namespace Descent.MeasuredOrbit

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {K : ∀ i, Levels (G.component i).G}
    {a : χ.OrbitalClass S} {d : RationalFibre q (A.semisimple (A.orbital a))}
    {p : RationalFibre.BoundedRep K d} (X : MeasuredOrbit.{u,v,w,r} p) (e : A.Γ)

theorem finite_label_lines : (Function.support (X.R.lineScalar (A.invariant e))).Finite := by
  obtain ⟨_, hr⟩ := X.measured.ratios
  exact (X.R.conjugateLines_of_ratios hr (X.R.lift_tests X.measured.inner)
    X.measured.other).finite _

/-- A transfer row including the measured line scalars and rational component order. -/
def transferRow (x : X.C.UnipotentRow) : ℂ :=
  X.C.unipotentCoeff x * X.atLabel e (X.D.transfer (X.C.unipotentLabel x))

theorem atLabel_transfer : X.atLabel e X.C.aEndEll = ∑ x, X.transferRow e x := by
  let L := X.R.lineScalar (A.invariant e)
  have hs := X.finite_label_lines e
  have he (f : X.D.Γ → ℂ) : X.atLabel e f =
      (Nat.card (RationalComponents (Q.component (q.index p.i)).reductive
        (rationalPoints.map (q.map p.i) p.s)) : ℂ)⁻¹ *
      ∑ b ∈ hs.toFinset, L b * f b.val := by
    unfold atLabel JordanSlice.GermTransport.lineOrbitSum
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro b hb
    exact hs.mem_toFinset.mpr (left_ne_zero_of_mul hb)
  rw [he]
  simp only [transferRow, he, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro b _
  rw [X.C.aEndEll_unipotent _ (X.D.ΓunipAt_subset _ b.property), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

end Descent.MeasuredOrbit
end Langlands.Stabilization.Geometric
