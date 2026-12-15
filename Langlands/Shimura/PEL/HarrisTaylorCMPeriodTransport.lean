import Langlands.Shimura.PEL.HarrisTaylorCMPeriodFrame
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFramePath
import Langlands.AbelianScheme.Tate.WeilAlongHomBaseChange
import Langlands.AbelianScheme.Tate.AdelicBaseChange
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof

/-! # Transport of polarized period frames away from the residue characteristic -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open scoped TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale
namespace InitialPolarization

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] {X : AbelianScheme S} {P : Prerequisites.{0}}
    (J : InitialPolarization P X) {M : Type} [Field M] [Algebra ℚ M]
    (i : M →ₐ[ℚ] End0 X) (ψ : LinearMap.BilinForm ℚ M)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {p : ℕ} [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- A regular away frame with the pairing induced by the given polarization. -/
abbrev RegularAway (t : Over S) :=
  AwayWeilHom0Frame p hAway P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability J.W.hasDual J.W.geometry
    J.W.inverseBundle J.W.evaluation compatibility t (homToHom0 J.lam) M i M ψ

local notation "R" => PrimeToFiniteAdeles p
local notation "Away" => (fun m : ℕ => Nat.Coprime m p)

/-- Compare frames over a pulled back model and over the composed point. -/
def regularAwayPull (b : T ⟶ S) (t : Over T) :
    (J.pull b).RegularAway ((rationalBaseChangeEnd b X).comp i) ψ compatibility hAway t ≃
    J.RegularAway i ψ compatibility hAway ((Over.map b).obj t) := by
  let Y := (baseChange b).obj X
  let u := (Over.map b).obj t
  let V := (J.pull b).W
  letI := scalarExtensionAlgebraModule M M R
  letI := Tate.primeToFiniteAdeleAlgebraModule Y t hAway ((rationalBaseChangeEnd b X).comp i)
  letI := Tate.primeToFiniteAdeleAlgebraModule X u hAway i
  letI := GroupScheme.Tate.primeToFiniteAdeleModule Y.toGrp t hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp u hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(t.left, ⊤) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(u.left, ⊤) hAway
  refine FormIso.transport (Tate.primeToFiniteAdeleAlgebraBaseChange b t X i hAway)
    (LinearEquiv.refl R _) ?_
  intro x y
  exact (awayAdelicWeilAlongHomBilinearMap_baseChange b X P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.universality
    J.W.hasDual J.W.geometry J.W.inverseBundle J.W.evaluation
    V.hasDual V.geometry V.inverseBundle V.evaluation t compatibility J.lam hAway x y).symm

variable {a b : HarrisGeometricPoint S}

/-- A path transports both the Tate basis and the trivialization of the twist. -/
def regularAwayPath
    (hu : ∀ k : GroupScheme.Tate.Index Away, IsUnit (k.val : Γ(S, ⊤)))
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers) :
    J.RegularAway i ψ compatibility hAway (Over.mk a.hom) ≃
    J.RegularAway i ψ compatibility hAway (Over.mk b.hom) := by
  letI := scalarExtensionAlgebraModule M M R
  letI := Tate.primeToFiniteAdeleAlgebraModule X (Over.mk a.hom) hAway i
  letI := Tate.primeToFiniteAdeleAlgebraModule X (Over.mk b.hom) hAway i
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp (Over.mk a.hom) hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.toGrp (Over.mk b.hom) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk b.hom).left, ⊤) hAway
  let finiteMu (k : GroupScheme.Tate.Index Away) : IsFinite (GroupScheme.mu S k.val).X.hom :=
    (GroupScheme.muFiniteEtale S k.val k.property.1 (hu k)).1
  let etaleMu (k : GroupScheme.Tate.Index Away) : Etale (GroupScheme.mu S k.val).X.hom :=
    (GroupScheme.muFiniteEtale S k.val k.property.1 (hu k)).2
  refine FormIso.transport
    (Tate.primeToFiniteAdeleAlgebraTransport torsionFiniteEtale X p
      hu hAway i γ)
    (TateTwist.Geometry.sectionPrimeToFiniteAdeleTransport hAway
      (hμfin := finiteMu) (hμet := etaleMu) γ) ?_
  intro x y
  have hWeil := (rationalWeilGeometricTransport
    P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability compatibility S X J.W.hasDual J.W.geometry
    J.W.inverseBundle J.W.evaluation
    a.Ω b.Ω a.hom b.hom a.finiteFibers b.finiteFibers torsionFiniteEtale Away
    hu finiteMu etaleMu γ).1 x
    (Tate.rationalHomMap (Over.mk a.hom) Away (homToHom0 J.lam) y)
  have hmap := Tate.rationalTransport_homMap torsionFiniteEtale Away hu
    (homToHom0 J.lam) γ y
  erw [hmap] at hWeil
  simp only [awayAdelicWeilAlongHom0BilinearMap_apply, rationalWeilAlongHom0BilinearMap_apply,
    Tate.primeToFiniteAdeleAlgebraTransport_apply,
    TateTwist.Geometry.sectionPrimeToFiniteAdeleTransport_apply]
  exact hWeil.symm

/-- Geometric specialization over a connected locally noetherian base. -/
def regularAwaySpecialize [ConnectedSpace S] [IsLocallyNoetherian S]
    (hu : ∀ k : GroupScheme.Tate.Index Away, IsUnit (k.val : Γ(S, ⊤)))
    (s : Over S) (t : Over S) (a b : HarrisGeometricPoint S)
    (ha : s = Over.mk a.hom) (hb : t = Over.mk b.hom) :
    J.RegularAway i ψ compatibility hAway s ≃ J.RegularAway i ψ compatibility hAway t := by
  subst s t
  exact J.regularAwayPath i ψ compatibility hAway hu
    (Classical.choice (geometricPathExists a.hom b.hom a.finiteFibers b.finiteFibers))

end InitialPolarization
end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
