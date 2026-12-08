import Langlands.Shimura.PEL.HarrisKottwitzTateScalarSplit

/-! # Assembling a Weil-compatible frame from its prime and away factors -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Langlands.AbelianScheme Langlands.Shimura.PEL

variable (p : ℕ) [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

section Twist

variable (R : Type u) [CommRing R]

local notation "Af" => FiniteAdeles ℚ
local notation "Away" => PrimeToFiniteAdeles p
local notation "splitTwist" => TateTwist.Divisibility.rationalPrimeAwayEquiv R p

/-- The two factor trivializations of the rational Tate twist assemble
to a trivialization over the full finite adeles. -/
def assembleTwistTrivialization :
    letI := TateTwist.Divisibility.primeToFiniteAdeleModule R hAway
    letI := TateTwist.Divisibility.finiteAdeleModule R (fun _ => True) h
    (ℚ_[p] ≃ₗ[ℚ_[p]] TateTwist.Rational R p) →
      (Away ≃ₗ[Away] TateTwist.Divisibility.RationalAway R p) → (Af ≃ₗ[Af] TateTwist.Divisibility.RationalFull R) := by
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule R hAway
  letI := TateTwist.Divisibility.finiteAdeleModule R (fun _ => True) h
  intro tₚ tAway
  let e := ((finiteAdelesPrimeAwayEquiv p).toAddEquiv.trans
    (tₚ.toAddEquiv.prodCongr tAway.toAddEquiv)).trans (splitTwist).symm.toAddEquiv
  refine { e with map_smul' := ?_ }
  intro a c
  have he (r : Af) :
      splitTwist (e r) =
        (tₚ (finiteAdelesPrimeAwayEquiv p r).1, tAway (finiteAdelesPrimeAwayEquiv p r).2) :=
    LinearEquiv.apply_symm_apply splitTwist _
  apply LinearEquiv.injective splitTwist
  change splitTwist (e (a * c)) =
    splitTwist (TateTwist.Divisibility.finiteAdeleAction R (fun _ => True) h a (e c))
  rw [he, rationalTwistPrimeAwayEquiv_finiteAdeleAction p hAway, he, map_mul]
  exact Prod.ext (tₚ.map_smul _ _) (tAway.map_smul _ _)

theorem rationalPrimeAwayEquiv_assembleTwistTrivialization :
    let := TateTwist.Divisibility.primeToFiniteAdeleModule R hAway
    ∀ (tₚ : ℚ_[p] ≃ₗ[ℚ_[p]] TateTwist.Rational R p)
      (tAway : Away ≃ₗ[Away] TateTwist.Divisibility.RationalAway R p) (c : Af),
    splitTwist (assembleTwistTrivialization p hAway R tₚ tAway c) =
      (tₚ (finiteAdelesPrimeAwayEquiv p c).1, tAway (finiteAdelesPrimeAwayEquiv p c).2) := by
  intro _ tₚ tAway c
  exact LinearEquiv.apply_symm_apply splitTwist _

end Twist

section Frame

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u}) (T : Over S)

variable (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

local notation "Af" => FiniteAdeles ℚ
local notation "Away" => PrimeToFiniteAdeles p
local notation "splitSource" => adelicTensorPrimeAwayEquiv p V
local notation "splitTate" =>
  GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p
local notation "primeForm" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T p lam
local notation "awayForm" => awayAdelicWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T lam hAway

/-- Prime-adic tensor-linear frames compatible with the Weil form of a
rational homomorphism to the dual. -/
abbrev PrimeWeilHom0Frame :=
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := primeTateAlgebraModule p B A T i
  FormIso (B ⊗[ℚ] ℚ_[p]) (ψ.baseChange ℚ_[p]) primeForm

/-- Away tensor-linear frames compatible with the Weil form of a
rational homomorphism to the dual. -/
abbrev AwayWeilHom0Frame :=
  letI := scalarExtensionAlgebraModule B V Away
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway
  FormIso (B ⊗[ℚ] Away) (ψ.baseChange Away) awayForm

/-- Finite-adelic tensor-linear frames compatible with the Weil form of a
rational homomorphism to the dual. -/
abbrev AdelicWeilHom0Frame (h : RationalProfiniteIntegerAdeleComparison) :=
  letI := scalarExtensionAlgebraModule B V Af
  letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
  letI := GroupScheme.Tate.finiteAdeleModule A.toGrp T (fun _ => True) h
  letI := TateTwist.Divisibility.finiteAdeleModule Γ(T.left, ⊤) (fun _ => True) h
  FormIso (B ⊗[ℚ] Af) (ψ.baseChange Af)
    (adelicWeilAlongHom0BilinearMap preservation composition unitCoherence associativity
      comparison symmetry stability hA geometryA MA evaluationA compatibility T lam
      (fun _ => True) h)

local notation "PrimeFrame" => PrimeWeilHom0Frame p preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ
local notation "AwayFrame" => AwayWeilHom0Frame p hAway preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ
local notation "FullFrame" => AdelicWeilHom0Frame preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ h

private def assembleTateFrame :
    letI := scalarExtensionAlgebraModule B V ℚ_[p]
    letI := scalarExtensionAlgebraModule B V Away
    letI := scalarExtensionAlgebraModule B V Af
    letI := primeTateAlgebraModule p B A T i
    letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
    letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
    ((ℚ_[p] ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] ℚ_[p]] Tate.PrimeAdic.Rational A T p) →
      ((Away ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] Away] Tate.RationalAway A T p) →
      ((Af ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] Af] Tate.RationalFull A T) := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := scalarExtensionAlgebraModule B V Away
  letI := scalarExtensionAlgebraModule B V Af
  letI := primeTateAlgebraModule p B A T i
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
  intro eₚ eAway
  let e := ((splitSource).toAddEquiv.trans (eₚ.toAddEquiv.prodCongr eAway.toAddEquiv)).trans
    (splitTate).symm.toAddEquiv
  refine { e with map_smul' := ?_ }
  intro b x
  have he (y : Af ⊗[ℚ] V) :
      splitTate (e y) = (eₚ (splitSource y).1, eAway (splitSource y).2) :=
    LinearEquiv.apply_symm_apply splitTate _
  apply LinearEquiv.injective splitTate
  change splitTate (e (scalarExtensionAlgebraAction B V Af b x)) =
    splitTate (Tate.finiteAdeleAlgebraAction A T (fun _ => True) h i b (e x))
  rw [he, rationalTatePrimeAwayEquiv_algebraAction p B A T i hAway, he,
    adelicTensorPrimeAwayEquiv_algebraAction]
  exact Prod.ext (eₚ.map_smul _ _) (eAway.map_smul _ _)

/-- A prime-adic and an away Weil-compatible frame combine to a full
Weil-compatible frame. -/
def assembleWeilHom0Frame (ηₚ : PrimeFrame) (ηAway : AwayFrame) : FullFrame := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := scalarExtensionAlgebraModule B V Away
  letI := scalarExtensionAlgebraModule B V Af
  letI := primeTateAlgebraModule p B A T i
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway
  letI := TateTwist.Divisibility.finiteAdeleModule Γ(T.left, ⊤) (fun _ => True) h
  let e := assembleTateFrame p hAway T B i V ηₚ.1 ηAway.1
  refine ⟨e, ?_⟩
  obtain ⟨tₚ, htₚ⟩ := ηₚ.2
  obtain ⟨tAway, htAway⟩ := ηAway.2
  refine ⟨assembleTwistTrivialization p hAway Γ(T.left, ⊤) tₚ tAway, ?_⟩
  intro x y
  apply (TateTwist.Divisibility.rationalPrimeAwayEquiv Γ(T.left, ⊤) p).injective
  have he (z : Af ⊗[ℚ] V) :
      splitTate (e z) = (ηₚ.1 (splitSource z).1, ηAway.1 (splitSource z).2) :=
    LinearEquiv.apply_symm_apply splitTate _
  rw [rationalPrimeAwayEquiv_adelicWeilAlongHom0BilinearMap preservation composition
    unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
    compatibility T p lam h hAway, he, he,
    rationalPrimeAwayEquiv_assembleTwistTrivialization, adelicTensorPrimeAwayEquiv_baseChange]
  exact Prod.ext (htₚ _ _) (htAway _ _)

/-- The full frame has the prescribed prime and away projections. -/
theorem rationalPrimeAwayEquiv_assembleWeilHom0Frame
    (ηₚ : PrimeFrame) (ηAway : AwayFrame) (x : Af ⊗[ℚ] V) :
    splitTate ((assembleWeilHom0Frame p hAway preservation composition unitCoherence
      associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
      T lam B i V ψ ηₚ ηAway).1 x) =
      (ηₚ.1 (splitSource x).1, ηAway.1 (splitSource x).2) :=
  LinearEquiv.apply_symm_apply splitTate _

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
