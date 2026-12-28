import Langlands.Stabilization.Ordinary.Spectral.RadiusDiagram
import Langlands.Stabilization.Coefficient.ComparisonProof
import Langlands.Endoscopy.Data.StandardOutKernelProof
import Langlands.Endoscopy.Global.CoefficientProof

/-! # Ordinary and adelic weights on a common radius display -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeRegroup
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.Data Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open Multiplicative Representation

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe r u v w z

variable {F : Type} [Field F] [NumberField F]

section Coefficients
variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {E : EndoscopicDatum L a}

omit [TopologicalSpace W] in
/-- An untwisted dual matrix fixes the connected fixed centre pointwise. -/
theorem kappa_one (h : L.twist = 1) : componentOrder (kappaG L) = 1 := by
  have he : kappaG L = neutral (fixedG L) := by
    apply inf_eq_left.mpr
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    rintro y hy
    rw [show y = 1 from (Set.mem_singleton_iff.mp hy).trans h, one_mul, mul_one]
  rw [he, ← Delta.neutral_relIndex]
  exact Subgroup.relIndex_eq_one.mpr (Delta.neutral_le_neutral le_rfl)

/-- Even if the centre is disconnected, evaluation on the split lattice detects
its induced action. We only require the matrix to commute with the centre. -/
theorem split_action (A : GlobalData F E)
    (hc : ∀ z ∈ center L.toMatrixLGroup, L.twist * z = z * L.twist) : A.θ = 1 := by
  have hs : Function.Surjective A.G.splitMap :=
    (Submodule.mkQ_surjective _).comp (Coinvariants.mk_surjective A.G.ρ)
  have : Module.Finite ℤ (Coinvariants A.G.ρ) := Coinvariants.instFinite A.G.ρ
  let b := Module.Free.chooseBasis ℤ A.G.splitLattice
  apply LinearEquiv.ext
  intro x
  obtain ⟨m, rfl⟩ := hs x
  rw [A.descends]
  apply b.ext_elem
  intro i
  let q : ℂˣ := Units.mk0 2 (by norm_num)
  let f : Multiplicative A.G.M →* ℂˣ := {
    toFun y := q ^ (b.repr (A.G.splitMap (toAdd y)) i)
    map_one' := by simp
    map_mul' x y := by simp [zpow_add] }
  obtain ⟨z, hz⟩ := A.G.eval.surjective f
  obtain ⟨y, hy, he⟩ := A.twist z
  have heq : y = z := Subtype.ext (by rw [hy, hc _ z.property, mul_inv_cancel_right])
  specialize he m
  rw [heq, hz] at he
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simpa [f, q] using congrArg Units.val he.symm

/-- The central defect is trivial for the untwisted ambient matrix, independently
of the choice of representative cocycle on the endoscopic datum. -/
theorem defect_one (E : EndoscopicDatum L a) (h : L.twist = 1)
    (hr : L.toMatrixLGroup.IsReductiveModel) : centralDefect E = 1 := by
  have hs : E.s ∈ L.dual := by simpa [h] using E.s_mem
  obtain ⟨Q, m, s, hsL, hm, hsQ, he⟩ :=
    StandardOutKernel.exists_elliptic_replacement hr.1 hs E.semisimple
  obtain ⟨H, hH, hle, hmem⟩ :=
    StandardOutKernel.exists_compact_subgroup_of_elliptic hr.1 Q m hm hsL hsQ
  have eq : {x : ComplexGL L.n | x ∈ L.dual ∧ s * x = x * s} =
      {x : ComplexGL L.n | x ∈ L.dual ∧ E.s * x = x * E.s} := by
    ext x
    exact and_congr_right fun _ => (he x).symm
  have hc : center L.toMatrixLGroup ≤ E.dual := by
    intro z hz
    rw [E.mem_dual_iff, ← eq]
    apply hr.mem_connectedCentralizer_of_compact H hH hle hmem hz.1
    intro y hy
    rw [eq, ← E.mem_dual_iff] at hy
    exact (Subgroup.mem_centralizer_iff.mp hz.2 y (E.dual_le hy)).symm
  apply Subgroup.relIndex_eq_one.mpr
  rw [outKernel_eq L a E hr]
  exact sup_le le_sup_left ((inf_le_left.trans hc).trans le_sup_left)

/-- In an untwisted presentation both indices in the MW to Arthur comparison are one. -/
theorem standard_weight (A : GlobalData F E) (h : L.twist = 1)
    (hr : L.toMatrixLGroup.IsReductiveModel) (hd : HasDiagonalCartan E.dual) :
    mwCoefficient A = arthurCoefficient A := by
  have hθ := split_action A (fun z _ => by rw [h, one_mul, mul_one])
  obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := mwArthurCoefficient A hr hd
  obtain ⟨_, _, _, _, _, _, hs⟩ := arthurDeterminant A
  exact he.mpr ⟨(hs (Or.inl hθ)).1, defect_one E h hr⟩

/-- The quotient whose order occurs in Arthur's barred centre factor. -/
abbrev Barred (E : EndoscopicDatum L a) := fixedH E ⧸ (fixedG L).subgroupOf (fixedH E)

/-- Correspondences of the four underlying sets entering the ordinary weight.
The two realizations may use different Weil groups and matrix models. -/
structure WeightData {R : Setting F} {c : R.Eell} (x : R.RealizedRepresentative c)
    (A : GlobalData F E) where
  ambient : let U := x.realization.globalData x.property.2 x.centreG x.centreH
            ↥(kerOne U.G.ρ U.G.smooth) ≃ ↥(kerOne A.G.ρ A.G.smooth)
  source : let U := x.realization.globalData x.property.2 x.centreG x.centreH
           ↥(kerOne U.H.ρ U.H.smooth) ≃ ↥(kerOne A.H.ρ A.H.smooth)
  barred : Barred x.datum.datum ≃ Barred E
  outer : x.datum.datum.Out ≃ E.Out

theorem WeightData.weight {R : Setting F} {c : R.Eell} {x : R.RealizedRepresentative c}
    {A : GlobalData F E} (Y : WeightData x A) (h : L.twist = 1)
    (hr : L.toMatrixLGroup.IsReductiveModel) (hd : HasDiagonalCartan E.dual) :
    R.iota c = mwCoefficient A := by
  let U := x.realization.globalData x.property.2 x.centreG x.centreH
  have hG : U.G.kernelOrder = A.G.kernelOrder := Nat.card_congr Y.ambient
  have hH : U.H.kernelOrder = A.H.kernelOrder := Nat.card_congr Y.source
  have hb : barredCentreOrder x.datum.datum = barredCentreOrder E := Nat.card_congr Y.barred
  rw [Setting.iota_eq R.coefficientIndependence x, standard_weight A h hr hd]
  change arthurCoefficient U = arthurCoefficient A
  unfold arthurCoefficient k
  rw [kappa_one (L := R.L.untwisted) rfl, kappa_one h, hG, hH, hb, Nat.card_congr Y.outer]

end Coefficients

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} {i : Idx}
  {P : D.Principal i} [LocallyOfFiniteType (D.X i).G.X.hom] [IsAffineHom (D.X i).G.X.hom]
  {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,z} S} {N : AdelicSpectralNorms T} {d : I → ℂ}

/-- A compatible display on every test of this radius, with weight comparisons
specified by the finite invariants of the representatives. -/
structure OrdinaryCover (P : D.Principal i) (B : AdelicEndoscopicFamily.{v,w,v,w,z} S)
    (N : AdelicSpectralNorms T) (d : I → ℂ) (t : ℝ) where
  full : B.Exhausts false
  twist : B.L.twist = 1
  cocycle : B.a = 1
  reductive : B.L.toMatrixLGroup.IsReductiveModel
  cartan : ∀ j, HasDiagonalCartan (B.datum j).datum.dual
  display : ∀ φ, Display P B N d t φ
  representative : ∀ φ (j : ↥(B.E (display φ).V)), (A.site i).S.RealizedRepresentative
    (HeckeDiagram.elliptic _ ((display φ).classes j).val)
  factors : ∀ φ j, WeightData (representative φ j) (B.globalData j.val)

theorem OrdinaryCover.identity {t : ℝ} (C : OrdinaryCover P B N d t)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (hD : D.Inputs)
    (hB : B.Inputs N) (ht : 0 ≤ t) (sizes : PreservesSize B N) : Identity B N d t := by
  apply of_quasisplit P hq hD hB ht sizes
  intro φ
  refine ⟨C.display φ, fun j => ?_⟩
  exact congrArg (fun r : ℚ => (r : ℂ)) ((C.factors φ j).weight C.twist
    C.reductive (C.cartan j.val))

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
