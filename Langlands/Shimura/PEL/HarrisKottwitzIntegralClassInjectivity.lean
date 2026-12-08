import Langlands.Shimura.PEL.HarrisKottwitzIntegralClassMap
import Langlands.Shimura.PEL.HarrisKottwitzReflectPrimeToPIso
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricPathProof

/-! # Injectivity of the generic comparison on integral Harris classes -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S]
    [ConnectedSpace S]
    [hμfin : ∀ k : Index (fun _ => True), IsFinite (GroupScheme.mu S k.val).X.hom]
    [hμet : ∀ k : Index (fun _ => True), Etale (GroupScheme.mu S k.val).X.hom]
    {b : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (s : S ⟶ Spec (.of K))
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)
    (additivity : PositivePairAdditivity D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S))
    (hb : b = s ≫ primeLocalGenericMap K p)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "reflexStructure" => D.harrisTaylorReflexStructure C sCM
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "lev" => Kp.productLevelFunctor.obj U
local notation "hu" => cmBaseTorsionUnit s
local notation "Reps" => WithAwayLevel (Dat := Dat) (P := P) (s := b) hAway compatibility U
local notation "Classes" => WithAwayLevel.Classes (Dat := Dat) (P := P) (s := b)
  (hAway := hAway) (compatibility := compatibility) U
local notation "family" => CompatibleGeometricFamily D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  sCM compatibility h torsionFiniteEtale hu additivity lev
local notation "rationalClass[" x "," u "," a "]" =>
  integralProductClassAt Kp s (x : Reps).tuple u hAway compatibility (x : Reps).level additivity hb a
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 2400 in
/-- The rational product class at a single geometric point detects the
integral isomorphism class on a connected generic base. -/
theorem integralClass_eq_of_productClassAt_eq {x y : Reps} (u : PolarizationNumerator x.tuple)
    (v : PolarizationNumerator y.tuple) (a : HarrisGeometricPoint S)
    (hclass : rationalClass[x,u,a] = rationalClass[y,v,a]) :
    (Quotient.mk _ x : Classes) = Quotient.mk _ y := by
  let := auxiliaryStarRing D C
  let ox := x.tuple.toGenericPolarizedAction s (inferInstance : Nonempty S) u
  let oy := y.tuple.toGenericPolarizedAction s (inferInstance : Nonempty S) v
  let rx := integralProductRepresentativeAt Kp s x.tuple u hAway compatibility x.level a
  let ry := integralProductRepresentativeAt Kp s y.tuple v hAway compatibility y.level a
  have hx := integralProductRepresentativeAt_condition Kp s x.tuple u hAway compatibility x.level hb a
  have hy := integralProductRepresentativeAt_condition Kp s y.tuple v hAway compatibility y.level hb a
  obtain ⟨q, e, hq, hlv⟩ :=
    (HarrisNumericalWeilLevel.classOf_eq_iff D C hΦ P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
      reflexStructure compatibility h a.hom a.finiteFibers torsionFiniteEtale hu additivity L sCM
      rx ry hx hy (x.tuple.toGenericPolarizedAction_numerical s u hb)
      (y.tuple.toGenericPolarizedAction_numerical s v hb)).mp hclass
  let T := Over.mk a.hom
  let bx := x.tuple.abelian
  let by' := y.tuple.abelian
  let Λx := GroupScheme.Tate.PrimeAdic.integralImage bx.toGrp T p
  let Λy := GroupScheme.Tate.PrimeAdic.integralImage by'.toGrp T p
  let e₀ : Rationalization.of bx ≅ Rationalization.of by' := RationalAlgebraAction.underlyingIso e
  let r : Tate.PrimeAdic.Rational bx T p ≃ₗ[ℚ_[p]] Tate.PrimeAdic.Rational by' T p :=
    Tate.PrimeAdic.rationalIso T p e₀
  let k : x.tuple.AwayTate a →ₗ[ℚ] y.tuple.AwayTate a :=
    Tate.rationalHomMap T (fun m => m.Coprime p) e₀.hom
  have hmap := productInvariantOrbitLocalData_levelIso Kp (P := P) hAway compatibility a
    torsionFiniteEtale hu additivity ox oy U q e hq rx.2
  have hdy := integralProductOrbit_localData Kp s y.tuple v hAway compatibility y.level a
  have hdx := integralProductOrbit_localData Kp s x.tuple u hAway compatibility x.level a
  let move (d : Set (Tate.PrimeAdic.Rational bx T p) × TameOrbit U (x.tuple.AwayTate a)) :=
    (r '' d.1, TameOrbit.postcomp k d.2)
  have hd : ((Λy : Set (Tate.PrimeAdic.Rational by' T p)), y.level.orbit a) =
      move ((Λx : Set (Tate.PrimeAdic.Rational bx T p)), x.level.orbit a) := by
    have hl := congrArg (productInvariantOrbitLocalData Kp (P := P) hAway compatibility a
      torsionFiniteEtale hu oy U) hlv
    exact hdy.symm.trans (hl.symm.trans (hmap.trans (congrArg move hdx)))
  have hprime (z : Tate.PrimeAdic.Rational bx T p) : r z ∈ Λy ↔ z ∈ Λx := by
    have he := congrArg Prod.fst hd
    change (Λy : Set (Tate.PrimeAdic.Rational by' T p)) = r '' (Λx : Set _) at he
    rw [show (r z ∈ Λy) = (r z ∈ (Λy : Set _)) from rfl, he, Set.mem_image]
    exact ⟨fun ⟨w, hw, hwz⟩ => r.injective hwz ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  let f := Tate.PrimeAdic.primeToPIsoOfRationalIso p torsionFiniteEtale hu a.hom e₀ hprime
  have hf : homPToHom0 p bx by' f.hom = e₀.hom :=
    Tate.PrimeAdic.homPToHom0_primeToPIsoOfRationalIso_hom p torsionFiniteEtale hu a.hom e₀ hprime
  have hp := hu ⟨p, (Fact.out : p.Prime).pos, trivial⟩
  let : Submodule.IsLattice ℚ_[p] Λx := geometricPrimeTateImage_isLattice p a.hom _ x.tuple.dimension hp
  have hrank := (Tate.PrimeAdic.geometricPrimeAdicRank S bx _ x.tuple.dimension p hp a.Ω a.hom).2.2
  let : Nontrivial (Tate.PrimeAdic.Rational bx T p) := Module.nontrivial_of_finrank_pos (by
    change 0 < Module.finrank ℚ_[p] (Tate.PrimeAdic.RationalAt bx p a.hom)
    rw [hrank]
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos Module.finrank_pos (pow_pos (Nat.zero_lt_one.trans D.rank_gt_one) 2)))
  let τ : PrimeToPIso x.tuple y.tuple :=
    primeToPIsoOfNumeratorCompatibilities T hu f e hf u v q hq
  have he : homPToHom0 p bx by' τ.iso.hom = e₀.hom := hf
  have ha : TameOrbit.postcomp (τ.awayMap a) (x.level.orbit a) = y.level.orbit a := by
    change TameOrbit.postcomp (Tate.rationalHomMap T (fun m => m.Coprime p)
      (homPToHom0 p bx by' τ.iso.hom)) (x.level.orbit a) = y.level.orbit a
    rw [he]
    exact (congrArg Prod.snd hd).symm
  apply Quotient.sound
  refine ⟨⟨τ, ?_⟩⟩
  intro t
  obtain ⟨γ⟩ := geometricPathExists a.hom t.hom a.finiteFibers t.finiteFibers
  have hcomm : (y.tuple.awayPath γ) ∘ (τ.awayMap a) = (τ.awayMap t) ∘ (x.tuple.awayPath γ) := by
    funext z
    exact Tate.rationalTransport_homMap torsionFiniteEtale (fun m => m.Coprime p)
      (awayIndex_isUnit b) (homPToHom0 p bx by' τ.iso.hom) γ z
  calc
    TameOrbit.postcomp (τ.awayMap t) (x.level.orbit t) =
        TameOrbit.postcomp (τ.awayMap t)
          (TameOrbit.postcomp (x.tuple.awayPath γ) (x.level.orbit a)) :=
      congrArg (TameOrbit.postcomp (τ.awayMap t)) (x.level.transport γ).symm
    _ = TameOrbit.postcomp (y.tuple.awayPath γ)
          (TameOrbit.postcomp (τ.awayMap a) (x.level.orbit a)) := by
      rw [TameOrbit.postcomp_comp, TameOrbit.postcomp_comp, hcomm]
    _ = y.level.orbit t := by rw [ha, y.level.transport γ]

/-- The generic comparison embeds the connected integral classes into the
compatible geometric families at product level. -/
def integralGenericClassEmbedding : Classes ↪ family where
  toFun := integralGenericClassMap Kp s hAway compatibility U additivity hb
  inj' := by
    intro x y he
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        let a := HarrisGeometricPoint.ofResidue S (Classical.arbitrary S)
        exact integralClass_eq_of_productClassAt_eq Kp s hAway compatibility U additivity hb
          x.tuple.polarizationNumerator y.tuple.polarizationNumerator a
          (congrArg (fun xi : family => xi.1 a) he)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
