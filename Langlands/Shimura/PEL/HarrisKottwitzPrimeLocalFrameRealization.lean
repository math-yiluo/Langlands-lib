import Langlands.AbelianScheme.Tate.AwayLatticeRealization
import Langlands.AbelianScheme.Tate.AwayLatticeReflection
import Langlands.AlgebraicGeometry.ProjectiveSpace.FiniteAffineNeighborhoods
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFrameLattice

/-! # Realization of the lattice attached to a Harris away frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (toRational)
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
    {a : HarrisGeometricPoint S}
    (η : X.AwayFrame hAway compatibility a)

local notation "V" => Global.PrimeToFiniteAdeles p ⊗[ℚ] A
local notation "Away" => (fun m : ℕ => Nat.Coprime m p)
local notation "T" => Over.mk a.hom
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))

/-- An actual abelian scheme with an identification in the localized category whose
integral away Tate image equals the frame lattice at the chosen point. -/
structure AwayFrame.LatticeRealization where
  abelian : AbelianScheme S
  iso : CoefficientExtension.of (R := PrimeLocalIntegers p) abelian ≅
    CoefficientExtension.of (R := PrimeLocalIntegers p) X.abelian
  mem_iff (w : X.AwayTate a) :
    w ∈ η.lattice ↔ ∃ x : Tate.AwayAt abelian a.hom p,
      Tate.rationalIso T Away (Functor.mapIso rat iso) (toRational abelian.toGrp T Away x) = w

/-- If the level preserves the reference lattice, the frame lattice is realized on the
connected test by a prime-to-`p` isogeny. -/
theorem AwayFrame.nonempty_latticeRealization [IsLocallyNoetherian S] [ConnectedSpace S]
    {U : TameLevel D p}
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))
    (hU : ∀ u ∈ U.subgroup, ∀ x : V,
      x * (u.unop.val.1 : V) ∈ Dat.awayReferenceLattice ↔ x ∈ Dat.awayReferenceLattice) :
    Nonempty η.LatticeRealization := by
  have hfib : Langlands.AlgebraicGeometry.HasFiberwiseAffineNeighborhoods X.abelian.X.hom :=
    Langlands.AlgebraicGeometry.hasFiberwiseAffineNeighborhoods_of_locally_hProjective
      X.abelian.X.hom X.projective
  obtain ⟨k, hlo, hup⟩ := η.exists_lattice_bounds
  obtain ⟨B, e, he⟩ := Tate.exists_primeToPLattice_realization a.hom a.finiteFibers
    torsionFiniteEtale X.abelian (awayIndex_isUnit s) hfib η.lattice.toAddSubgroup
    (fun g w => η.transport_mem_lattice_iff η level hη hη hU g.asIso w) k hlo hup
  exact ⟨⟨B, e, he⟩⟩

namespace AwayFrame.LatticeRealization

variable {η} (M N : η.LatticeRealization)

/-- Path transport on the rational Tate image agrees with transport on the
integral Tate group of the realizing abelian scheme. -/
theorem rationalImage_alongPath {b : HarrisGeometricPoint S}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (x : Tate.AwayAt M.abelian a.hom p) :
    Tate.rationalIso (Over.mk b.hom) Away (Functor.mapIso rat M.iso)
      (toRational M.abelian.toGrp (Over.mk b.hom) Away
        (Tate.integralTransport torsionFiniteEtale M.abelian Away (awayIndex_isUnit s) γ x)) =
    X.awayPath γ (Tate.rationalIso T Away (Functor.mapIso rat M.iso)
      (toRational M.abelian.toGrp T Away x)) := by
  rw [Tate.toRational_transport]
  exact (Tate.rationalTransport_iso torsionFiniteEtale Away (awayIndex_isUnit s)
    (Functor.mapIso rat M.iso) γ (toRational M.abelian.toGrp T Away x)).symm

/-- The realization of a lattice also realizes its transport by a finite étale path. -/
def alongPathOfLattice {b : HarrisGeometricPoint S}
    (ξ : X.AwayFrame hAway compatibility b)
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (hγ : ∀ w, X.awayPath γ w ∈ ξ.lattice ↔ w ∈ η.lattice) :
    ξ.LatticeRealization where
  abelian := M.abelian
  iso := M.iso
  mem_iff w := by
    let g := X.awayPath γ
    let gB := Tate.integralTransport torsionFiniteEtale M.abelian Away (awayIndex_isUnit s) γ
    obtain ⟨v, rfl⟩ := g.surjective w
    rw [hγ, M.mem_iff]
    let Tb := Over.mk b.hom
    have hcomp (x : Tate.AwayAt M.abelian a.hom p) :
        Tate.rationalIso Tb Away (Functor.mapIso rat M.iso)
          (toRational M.abelian.toGrp Tb Away (gB x)) =
        g (Tate.rationalIso T Away (Functor.mapIso rat M.iso)
          (toRational M.abelian.toGrp T Away x)) :=
      M.rationalImage_alongPath γ x
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨gB x, (hcomp x).trans (congrArg g hx)⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := gB.surjective y
      exact ⟨x, g.injective ((hcomp x).symm.trans hy)⟩

/-- The same abelian scheme and localized isomorphism realize the lattice of the
level orbit at the other end of a finite étale path. -/
def alongPath [IsLocallyNoetherian S] {U : TameLevel D p} {b : HarrisGeometricPoint S}
    (ξ : X.AwayFrame hAway compatibility b)
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))
    (hξ : level.orbit b = TameOrbit.mk U (fun x => ξ.1 x))
    (hU : ∀ u ∈ U.subgroup, ∀ x : V,
      x * (u.unop.val.1 : V) ∈ Dat.awayReferenceLattice ↔ x ∈ Dat.awayReferenceLattice)
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) :
    ξ.LatticeRealization :=
  M.alongPathOfLattice ξ γ (η.transport_mem_lattice_iff ξ level hη hξ hU γ)

private theorem compare_preserves_image (x : Tate.AwayAt M.abelian a.hom p) :
    ∃ y : Tate.AwayAt N.abelian a.hom p,
      Tate.rationalHomMap T Away (homPToHom0 p _ _ (M.iso ≪≫ N.iso.symm).hom)
        (toRational M.abelian.toGrp T Away x) = toRational N.abelian.toGrp T Away y := by
  let w := Tate.rationalIso T Away (Functor.mapIso rat M.iso) (toRational M.abelian.toGrp T Away x)
  obtain ⟨y, hy⟩ := (N.mem_iff w).mp ((M.mem_iff w).mpr ⟨x, rfl⟩)
  refine ⟨y, ?_⟩
  apply (Tate.rationalIso T Away (Functor.mapIso rat N.iso)).injective
  change Tate.rationalIso T Away (Functor.mapIso rat N.iso)
    (Tate.rationalIso T Away (Functor.mapIso rat (M.iso ≪≫ N.iso.symm))
      (toRational M.abelian.toGrp T Away x)) =
    Tate.rationalIso T Away (Functor.mapIso rat N.iso) (toRational N.abelian.toGrp T Away y)
  rw [hy, ← LinearEquiv.trans_apply, ← Tate.rationalIso_trans, ← Functor.mapIso_trans]
  simp [w]

/-- Two realizations of one frame lattice are isomorphic by an actual isomorphism
lifting the comparison in the prime-to-`p` category. -/
theorem exists_actual_compare [IsLocallyNoetherian S] [ConnectedSpace S] :
    ∃ i : M.abelian ≅ N.abelian,
      homToHomP p i.hom = (M.iso ≪≫ N.iso.symm).hom ∧
      homToHomP p i.inv = (M.iso ≪≫ N.iso.symm).inv :=
  Tate.exists_iso_of_away_images torsionFiniteEtale (awayIndex_isUnit s) a.hom
    (M.iso ≪≫ N.iso.symm) (M.compare_preserves_image N) (N.compare_preserves_image M)

#print axioms AwayFrame.nonempty_latticeRealization
#print axioms rationalImage_alongPath
#print axioms compare_preserves_image
#print axioms exists_actual_compare

end AwayFrame.LatticeRealization

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
