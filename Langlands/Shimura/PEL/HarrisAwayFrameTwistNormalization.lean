import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedDegree
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalIntegralFrame
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationEqualDegreeRay
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationRayPositivityProof

/-! # Twist normalization of away frames by the degree of the polarization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index toRational)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    [Dat.ReferenceLattice]
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} (η : X.AwayFrame hAway compatibility a)

local notation "T" => Over.mk a.hom
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)
local notation "g" => (Module.finrank ℚ E * n ^ 2)
local notation "Bₚ" => CoefficientExtension.of (R := PrimeLocalIntegers p) X.abelian
local notation "awayId" => Tate.rationalIso (A := X.abelian) (B := X.abelian) T Away
  (Functor.mapIso (primeToPRationalization p S) (Iso.refl Bₚ))

omit [QuasiSeparatedSpace S] [Dat.ReferenceLattice] in
private theorem awayId_eq_refl : awayId = LinearEquiv.refl ℚ (X.AwayTate a) := by
  rw [Functor.mapIso_refl]
  exact Tate.rationalIso_refl T Away

/-- If the lattice of an away frame is the integral away Tate module of the tuple, the tuple's
own abelian scheme with the identity realizes it. -/
def selfRealization
    (hlat : ∀ w : X.AwayTate a, w ∈ η.lattice ↔
      ∃ x : Tate.AwayAt X.abelian a.hom p, toRational X.abelian.toGrp T Away x = w) :
    η.LatticeRealization where
  abelian := X.abelian
  iso := Iso.refl _
  mem_iff w := by
    change w ∈ η.lattice ↔ ∃ x : Tate.AwayAt X.abelian a.hom p,
      awayId (toRational X.abelian.toGrp T Away x) = w
    rw [awayId_eq_refl]
    exact hlat w

/-- **Twist normalization by the degree.** Let `η` be an away frame of a prime-local Harris
tuple over a connected locally Noetherian base whose lattice is the integral away Tate module.
If the tuple's polarization is the image of an actual polarization `pol` of degree `d²`, and
every normalized polarization of the datum has degree `d²`, then `η` normalizes the twist with
the scalar `1`. -/
theorem twistNormalizes_one_of_hasDegreeSquare [IsLocallyNoetherian S] [ConnectedSpace S]
    (hlat : ∀ w : X.AwayTate a, w ∈ η.lattice ↔
      ∃ x : Tate.AwayAt X.abelian a.hom p, toRational X.abelian.toGrp T Away x = w)
    {pol : X.abelian ⟶ X.dualWitness.dual P} (hX : X.polarization = homToHomP p pol)
    (hpol : X.dualWitness.IsPolarization P pol) {d : ℕ} (hd : 0 < d)
    (hdeg : HasDegreeSquare pol d)
    (hidx : Dat.IsNormalizedDegreeIndex P hAway compatibility d) :
    η.TwistNormalizes 1 := by
  classical
  let M := η.selfRealization hlat
  obtain ⟨N⟩ := M.nonempty_normalizedPolarization
  have hN : HasDegreeSquare N.hom d := hidx S s X a η M N
  let pol' : M.abelian ⟶ M.dualWitness.dual P :=
    DualWitness.transportMap P (Iso.refl X.abelian) M.dualWitness X.dualWitness pol
  have hpol' : M.dualWitness.IsPolarization P pol' :=
    DualWitness.isPolarization_transportMap P (Iso.refl X.abelian) M.dualWitness X.dualWitness
      pol hpol
  have hdeg' : HasDegreeSquare pol' d :=
    (hasDegreeSquare_iso_iff pol hpol.1 (Iso.refl X.abelian)
      (M.dualWitness.mapIso P X.dualWitness (Iso.refl X.abelian)) d).mpr hdeg
  have htr : homToHomP p pol' = M.transportedPolarization := by
    change homToHomP p ((Iso.refl X.abelian).hom ≫ pol ≫
        M.dualWitness.map P X.dualWitness (Iso.refl X.abelian).hom) =
      M.dualWitness.pullbackP P p X.dualWitness M.iso.hom X.polarization
    rw [← compP_homToHomP, ← compP_homToHomP, ← compP_assoc, ← DualWitness.dualP_homToHomP, hX]
    rfl
  have hq : Rationalization.ofHom N.hom = N.scalar.val • Rationalization.ofHom pol' := by
    have hr := congrArg (homPToHom0 p M.abelian (M.dualWitness.dual P)) N.hom_localizes
    rw [← htr, homPToHom0_smul, homPToHom0_homToHomP, homPToHom0_homToHomP,
      N.localScalar_eq] at hr
    exact hr
  have hdim : X.abelian.HasRelativeDimension g := X.dimension
  have hgpos : 0 < g :=
    Nat.mul_pos Module.finrank_pos (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  have heq : N.hom = pol' :=
    M.dualWitness.eq_of_rational_multiple_of_hasDegreeSquare P hdim hgpos hd hpol'
      N.isPolarization hdeg' hN a.hom hq
  have hscalar : N.scalar = 1 := by
    rw [heq] at hq
    by_contra hne
    have hne' : N.scalar.val - 1 ≠ 0 := sub_ne_zero.mpr fun h₁ => hne (Units.ext h₁)
    have h0 : (N.scalar.val - 1) • Rationalization.ofHom pol' = 0 := by
      rw [sub_smul, one_smul, ← hq, sub_self]
    have hz : Rationalization.ofHom pol' =
        Rationalization.ofHom (0 : M.abelian ⟶ M.dualWitness.dual P) := by
      rw [map_zero, ← one_smul ℚ (Rationalization.ofHom pol'), ← inv_mul_cancel₀ hne',
        mul_smul, h0, smul_zero]
    obtain ⟨m, hm, hm'⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq _ _).mp hz
    have hpos := polarizationRayPositivity P S inferInstance X.abelian g hgpos hdim
      M.dualWitness pol' pol' hpol' hpol' m 0 hm (by rw [hm', smul_zero, zero_smul])
    simp at hpos
  have hnorm := N.normalizes
  rwa [hscalar] at hnorm

/-- An away frame of a prime-local Harris tuple over a connected locally Noetherian base whose
lattice is the integral away Tate module is integral, when the tuple's polarization is the image
of an actual polarization of degree `d²` and every normalized polarization of the datum has
degree `d²`. -/
theorem isIntegral_of_hasDegreeSquare [IsLocallyNoetherian S] [ConnectedSpace S]
    (hlat : ∀ w : X.AwayTate a, w ∈ η.lattice ↔
      ∃ x : Tate.AwayAt X.abelian a.hom p, toRational X.abelian.toGrp T Away x = w)
    {pol : X.abelian ⟶ X.dualWitness.dual P} (hX : X.polarization = homToHomP p pol)
    (hpol : X.dualWitness.IsPolarization P pol) {d : ℕ} (hd : 0 < d)
    (hdeg : HasDegreeSquare pol d)
    (hidx : Dat.IsNormalizedDegreeIndex P hAway compatibility d) :
    η.IsIntegral :=
  ⟨hlat, η.twistNormalizes_one_of_hasDegreeSquare hlat hX hpol hd hdeg hidx⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame
