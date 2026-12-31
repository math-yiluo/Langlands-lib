import Langlands.Stabilization.Global.DihedralAgreement
import Langlands.Stabilization.Global.DihedralClassProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Stabilization.Coefficient.SL2CoefficientProof

/-! # The split type (a) formulas by restriction and comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Coefficient

namespace Langlands.Stabilization.Global
open HeckeSpectrum Dihedral
universe r u v w k z y

namespace Dihedral
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {E : Type} {B : HeckeSystem X E} {e : E} {c : Class X}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

private theorem signed (h : R.Tests) (u : X.Level S) (hu : u.val = R.product.tensor h) :
    ∑ b, 2 * R.globalSign b * R.productTrace b h = 2 * (R.atProduct h u hu).signed := by
  unfold PacketTest.signed
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
  rfl

private theorem evaluate [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (P : Pair B e c) (I W : X.U.ClassParts X.D) (T : B.Classes)
    (adm : B.Admissible) (identity : B.ClassIdentity id (I - W) T)
    (hS : X.V ⊆ S) (sole : P.SoleFibre T S) (present : R.Presents I c R.multiplicity)
    (torus : P.TorusWeights T R (fun b => 2 * R.globalSign b)) :
    P.Agreement I W T R := by
  intro h u hu
  let R' := R.atProduct h u hu
  have disc : I (includeLevel u) c = R'.discrete := present h u hu
  have tor (g) (hg : (B.M e).Matches (includeLevel u) g) :
      T e g P.first + T e g P.second = 2 * R'.signed :=
    (torus h u hu g hg).trans (signed R h u hu)
  obtain ⟨g₀, hg₀⟩ := B.exists_levelMatching adm hS u
  let g : B.Tests := fun d => includeLevel (g₀ d)
  have only : P.Only T S g := by
    refine ⟨sole.1, fun a ha hc => sole.2.1 a hc ⟨g e, Finsupp.mem_support_iff.mp ha⟩, ?_⟩
    intro d hd hne a ha hc
    exact (Finsupp.mem_support_iff.mp ha) (sole.2.2 d hd hne a hc (g d))
  obtain ⟨weight, -, -, sum, -, cmp⟩ := dihedralClass sl2Coefficient P I W T identity hS u g
    (fun d _ => hg₀ d) only R'
  have stable := (cmp (tor (g e) (hg₀ e))).mp disc
  have inv := disc.trans sum
  refine ⟨disc, inv, stable, ⟨g e, hg₀ e⟩, fun q hq => ⟨tor q hq, ?_⟩⟩
  rw [inv, stable, weight, tor q hq]
  ring

private theorem sameLabels {A J : Type*} {l l' : A → Option J}
    (h : ∀ a b, l a = some b ↔ l' a = some b) : l = l' := by
  funext a
  cases he : l a with
  | some b => exact ((h a b).mp he).symm
  | none =>
    cases he' : l' a with
    | none => rfl
    | some b => exact he.symm.trans ((h a b).mpr he')

end Dihedral

/-- The same labels count the discrete copies in the restriction model
and give the stable and transferred parts of the ordinary class identity. -/
theorem dihedralAgreement : DihedralAgreementStatement.{r,u,v,w,k,z,y} := by
  intro validation restriction Z F _ _ Idx A G H i hq t ht X B I
  obtain ⟨V, W, U, T, hI, hW, hT, classId, applyTest⟩ := validation Z G H i hq t ht
  refine ⟨V, W, U, T, hI, hW, hT, classId, ?_⟩
  intro _ _ e c P S hS real D A₀ _ _ _ _ _ _ κ L _ _ ord spectral empty cov tc counted f R p
    hp cal trivial unit distinct occ M lift
  obtain ⟨sole, weight, l, m, label, counts, present, -, -, rule, eq⟩ :=
    applyTest P hS real D L ord spectral empty cov tc counted R p hp cal trivial unit distinct occ
  have sep := (Z.separation Z.separate Z.nonzero Z.localNonzero Z.correlation Z.localProducts
    Z.interpolation R D.reductive D.central P.ordinary trivial unit).1.mpr distinct
  obtain ⟨l', copy, -, label'⟩ := Z.products Z.copy Z.individual Z.haar Z.spherical Z.pure
    D t c cov tc hS R cal sep unit occ
  have he : l = l' := sameLabels fun a b => (label a b).trans (((label' a).2 b).symm)
  subst l'
  have hm := restriction D t c M R lift tc l m copy counts
  have sign := rule.mpr hm
  subst m
  exact ⟨sole, weight, evaluate R P I W T (H.admissible i) classId hS sole present
    (eq.mp sign).2, l, label, counts, sign⟩

end Langlands.Stabilization.Global
