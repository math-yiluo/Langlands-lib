import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDegreeSquare
import Langlands.AbelianScheme.RationalIsoRelativeDimensionProof
import Langlands.AbelianScheme.Tate.AwayWeilDegree
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalNormalizedPolarization

/-! # Degree of a normalized Harris polarization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.GroupScheme.Tate (Index toRational)
open Langlands.Shimura.PEL
open Langlands.TateTwist.Divisibility (awayAdeleBasisOf awayAdeleBasisOf_integral)
open Global.PrimeToRationalProfiniteIntegerAdeleComparison (integralEquiv)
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

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "Z₀" => Global.PrimeToProfiniteIntegerRing p
local notation "V" => R ⊗[ℚ] A
local notation "Λ" => Dat.awayReferenceLattice
local notation "ψ" => D.harrisHodgePELFormBaseChange C R
local notation "Away" => (fun k : ℕ => Nat.Coprime k p)

local instance : Module R₀ V :=
  HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)

/-- The extended trace form with values in the integral away finite adeles. -/
def HarrisKottwitzPrimeLocalDatum.awayReferencePairing (x y : Λ) : R₀ :=
  ⟨ψ (x : V) (y : V), Dat.awayReferenceLattice_pairing_integral x.property y.property⟩

namespace HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

variable {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} {η : X.AwayFrame hAway compatibility a}
    (M : η.LatticeRealization)

local notation "T" => Over.mk a.hom
local notation "G" => Γ((T).left, ⊤)
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))
local notation "e" => Tate.rationalIso T Away (Functor.mapIso rat M.iso)
local notation "W" => M.dualWitness
local notation "B" => M.abelian
local notation "I" => integralWeilBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).inverseBundle
  (W).evaluation compatibility T Away
local notation "along" => rationalWeilAlongHom0BilinearMap P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability
  (W).hasDual (W).geometry (W).inverseBundle (W).evaluation compatibility T

/-- A realizing isomorphism identifies the integral away Tate group with the
reference lattice through the given frame. -/
def referenceLatticeEquiv : Λ ≃+ Tate.AwayAt B a.hom p := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  let α := η.toAwayLinearEquiv.toAddEquiv
  let f : Tate.AwayAt B a.hom p →+ V :=
    α.symm.toAddMonoidHom.comp
      ((e).toAddEquiv.toAddMonoidHom.comp (toRational (B).toGrp T Away).toAddMonoidHom)
  let f₀ : Tate.AwayAt B a.hom p →+ Λ := f.codRestrict (Λ).toAddSubgroup (fun x => by
    apply (η.apply_mem_lattice_iff _).mp
    change α (α.symm (e (toRational (B).toGrp T Away x))) ∈ η.lattice
    rw [AddEquiv.apply_symm_apply]
    exact (M.mem_iff _).mpr ⟨x, rfl⟩)
  refine (AddEquiv.ofBijective f₀ ⟨fun x y hxy => ?_, fun x => ?_⟩).symm
  · apply GroupScheme.Tate.away_toRational_injective (B).toGrp T p
    apply (e).injective
    apply α.symm.injective
    exact congrArg Subtype.val hxy
  · obtain ⟨y, hy⟩ := (M.mem_iff _).mp ((η.apply_mem_lattice_iff (x : V)).mpr x.property)
    refine ⟨y, Subtype.ext ?_⟩
    change α.symm (e (toRational (B).toGrp T Away y)) = (x : V)
    rw [hy]
    exact α.symm_apply_apply x

theorem referenceLatticeEquiv_apply (x : Λ) :
    e (toRational (B).toGrp T Away (M.referenceLatticeEquiv x)) = η.1 (x : V) := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp T hAway
  let α := η.toAwayLinearEquiv.toAddEquiv
  have hx := congrArg Subtype.val (M.referenceLatticeEquiv.symm_apply_apply x)
  change α.symm (e (toRational (B).toGrp T Away (M.referenceLatticeEquiv x))) = (x : V) at hx
  exact α.symm.injective (hx.trans (α.symm_apply_apply x).symm)

/-- A normalized actual polarization and its scaling in the localized category. -/
structure NormalizedPolarization where
  scalar : ℚˣ
  localScalar : (PrimeLocalIntegers p)ˣ
  normalizes : η.TwistNormalizes scalar
  localScalar_eq : PrimeLocalIntegers.toRat p localScalar.val = scalar.val
  hom : B ⟶ (W).dual P
  hom_localizes : homToHomP p hom = localScalar.val • M.transportedPolarization
  isPolarization : (W).IsPolarization P hom
  isPrimeToP : IsPrimeToPIsogeny p hom

theorem nonempty_normalizedPolarization [IsLocallyNoetherian S] [ConnectedSpace S] :
    Nonempty M.NormalizedPolarization := by
  obtain ⟨r, q, hr, hq, μ, hμ, hpol, hprime⟩ := M.exists_normalizedPolarization
  exact ⟨⟨r, q, hr, hq, μ, hμ, hpol, hprime⟩⟩

theorem prescribedRelativeDimension : HarrisTaylor.PrescribedRelativeDimension E B n :=
  (rationalIsoRelativeDimension S B X.abelian (Functor.mapIso rat M.iso) _).mpr X.dimension

variable {M} (N : M.NormalizedPolarization)

local notation "Basis" => Z₀ ≃ₗ[Z₀] TateTwist.Divisibility.Away G p

/-- The normalization identifies the actual integral Weil form with the
integral trace form on the reference lattice. -/
theorem NormalizedPolarization.integralWeil_eq (b : Basis)
    (hb : ∀ x y, N.scalar.val • X.awayWeil hAway compatibility a (η.1 x) (η.1 y) =
      awayAdeleBasisOf hAway b (ψ x y)) (x y : Λ) :
    b ((integralEquiv hAway).symm (Dat.awayReferencePairing x y)) =
      I (M.referenceLatticeEquiv x) (Tate.map T Away N.hom (M.referenceLatticeEquiv y)) := by
  apply TateTwist.Divisibility.away_toRational_injective G p
  let x₀ := toRational (B).toGrp T Away (M.referenceLatticeEquiv x)
  let y₀ := toRational (B).toGrp T Away (M.referenceLatticeEquiv y)
  have hN : homToHom0 N.hom =
      N.scalar.val • homPToHom0 p B ((W).dual P) M.transportedPolarization := by
    calc
      _ = homPToHom0 p B ((W).dual P) (homToHomP p N.hom) :=
        (homPToHom0_homToHomP p N.hom).symm
      _ = _ := by rw [N.hom_localizes, homPToHom0_smul, N.localScalar_eq]
  have htransport : along (homPToHom0 p B ((W).dual P) M.transportedPolarization) Away x₀ y₀ =
      X.awayWeil hAway compatibility a (η.1 (x : V)) (η.1 (y : V)) :=
    (M.rationalWeilAlongHom0BilinearMap_transported x₀ y₀).trans
      (congrArg₂ (fun u v => X.awayWeil hAway compatibility a u v)
        (M.referenceLatticeEquiv_apply x) (M.referenceLatticeEquiv_apply y))
  calc
    _ = awayAdeleBasisOf hAway b (ψ x y) := by
      rw [← awayAdeleBasisOf_integral, RingEquiv.apply_symm_apply]
      rfl
    _ = N.scalar.val • X.awayWeil hAway compatibility a (η.1 (x : V)) (η.1 (y : V)) :=
      (hb x y).symm
    _ = N.scalar.val • along (homPToHom0 p B ((W).dual P) M.transportedPolarization)
        Away x₀ y₀ :=
      congrArg (N.scalar.val • ·) htransport.symm
    _ = along (N.scalar.val • homPToHom0 p B ((W).dual P) M.transportedPolarization)
        Away x₀ y₀ :=
      (rationalWeilAlongHom0BilinearMap_smul P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).geometry
        (W).inverseBundle (W).evaluation compatibility T N.scalar.val _ Away x₀ y₀).symm
    _ = along (homToHom0 N.hom) Away x₀ y₀ :=
      congrArg (fun f => along f Away x₀ y₀) hN.symm
    _ = _ := by
      let Q := rationalWeilBilinearMap P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).inverseBundle
        (W).evaluation compatibility T Away
      have hy : Tate.rationalHomMap T Away (Rationalization.ofHom N.hom) y₀ =
          toRational ((W).dual P).toGrp T Away
            (Tate.map T Away N.hom (M.referenceLatticeEquiv y)) := by
        rw [Tate.rationalHomMap_ofHom]
        rfl
      exact (congrArg (Q x₀) hy).trans
        (rationalWeilBilinearMap_toRational P.preservation P.composition P.unitCoherence
          P.associativity P.comparison P.symmetry P.stability (W).hasDual (W).inverseBundle
          (W).evaluation compatibility T Away _ _)

/-- The degree measured at the identity of the dual above the chosen
geometric point. -/
def NormalizedPolarization.geometricDegree : ℕ :=
  (AbelianScheme.hom N.hom).finrank
    ((a.hom ≫ unitSection ((W).dual P)) (IsLocalRing.closedPoint a.Ω))

/-- A prime-to-`p` inverse multiple of the normalized polarization makes its
degree the size of the reduced right radical of the reference form. -/
theorem NormalizedPolarization.geometricDegree_eq_card (k : Index Away)
    (g : (W).dual P ⟶ B) (hf : N.hom ≫ g = k.val • 𝟙 B)
    (hg : g ≫ N.hom = k.val • 𝟙 ((W).dual P)) :
    N.geometricDegree = Nat.card (Tate.RightRadicalMod Dat.awayReferencePairing k.val) := by
  obtain ⟨b, hb⟩ := N.normalizes.2.2
  let b₀ := (integralEquiv hAway).symm.toAddEquiv.trans b.toAddEquiv
  exact (W).finrank_eq_card_rightRadicalMod P compatibility a.hom N.hom g k
    (awayIndex_isUnit s k) hf hg Dat.awayReferencePairing M.referenceLatticeEquiv
    b₀ (N.integralWeil_eq b hb)

theorem NormalizedPolarization.exists_integralInverse
    [IsLocallyNoetherian S] [ConnectedSpace S] :
    ∃ (k : Index Away) (g : (W).dual P ⟶ B), N.hom ≫ g = k.val • 𝟙 B ∧
      g ≫ N.hom = k.val • 𝟙 ((W).dual P) := by
  apply exists_integralInverse_of_homToHomP N.hom
  rw [N.hom_localizes]
  exact M.isPrimeToPPolarization_transported.1.unit_smul N.localScalar

/-- Normalized polarizations on two realizations have the same degree. -/
theorem NormalizedPolarization.geometricDegree_eq [IsLocallyNoetherian S] [ConnectedSpace S]
    {S' : Scheme.{0}} [QuasiSeparatedSpace S'] [IsLocallyNoetherian S'] [ConnectedSpace S']
    {s' : S' ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X' : HarrisKottwitzPrimeLocalTuple Dat P s'} {a' : HarrisGeometricPoint S'}
    {η' : X'.AwayFrame hAway compatibility a'} {M' : η'.LatticeRealization}
    (N' : M'.NormalizedPolarization) : N.geometricDegree = N'.geometricDegree := by
  obtain ⟨k, g, hg₁, hg₂⟩ := N.exists_integralInverse
  obtain ⟨l, g', hg₁', hg₂'⟩ := N'.exists_integralInverse
  let m : Index Away := ⟨k.val * l.val, Nat.mul_pos k.property.1 l.property.1,
    Nat.Coprime.mul_left k.property.2 l.property.2⟩
  exact (N.geometricDegree_eq_card m (l.val • g)
    (by simp only [m, Preadditive.comp_nsmul, hg₁, smul_smul, Nat.mul_comm l.val k.val])
    (by simp only [m, Preadditive.nsmul_comp, hg₂, smul_smul, Nat.mul_comm l.val k.val])).trans
      (N'.geometricDegree_eq_card m (k.val • g')
        (by simp only [m, Preadditive.comp_nsmul, hg₁', smul_smul])
        (by simp only [m, Preadditive.nsmul_comp, hg₂', smul_smul])).symm

/-- The geometric degree determines the constant rank of a normalized
polarization over the connected test. -/
theorem NormalizedPolarization.hasDegreeSquare_iff [IsLocallyNoetherian S] [ConnectedSpace S]
    {d : ℕ} : HasDegreeSquare N.hom d ↔ N.geometricDegree = d ^ 2 := by
  let t := (a.hom ≫ unitSection ((W).dual P)) (IsLocalRing.closedPoint a.Ω)
  let : ConnectedSpace ((W).dual P).X.left :=
    GeometricallyConnected.connectedSpace ((W).dual P).X.hom ((W).dual P).X.hom.isOpenMap
  refine ⟨fun hd => hd t, fun hd y => ?_⟩
  have hconst := isLocallyConstant_finrank_of_isIsogeny N.hom N.isPolarization.1
  exact (hconst.apply_eq_of_preconnectedSpace y t).trans hd

#print axioms referenceLatticeEquiv_apply
#print axioms nonempty_normalizedPolarization
#print axioms prescribedRelativeDimension
#print axioms NormalizedPolarization.integralWeil_eq
#print axioms NormalizedPolarization.geometricDegree_eq_card
#print axioms NormalizedPolarization.exists_integralInverse
#print axioms NormalizedPolarization.geometricDegree_eq
#print axioms NormalizedPolarization.hasDegreeSquare_iff

end HarrisKottwitzPrimeLocalTuple.AwayFrame.LatticeRealization

variable (Dat) (P : Prerequisites.{0})
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- Every normalized realization of a frame for the datum has degree `d²`. -/
def HarrisKottwitzPrimeLocalDatum.IsNormalizedDegreeIndex (d : ℕ) : Prop :=
  ∀ (S : Scheme.{0}) [QuasiSeparatedSpace S] [IsLocallyNoetherian S] [ConnectedSpace S]
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (X : HarrisKottwitzPrimeLocalTuple Dat P s) (a : HarrisGeometricPoint S)
    (η : X.AwayFrame hAway compatibility a) (M : η.LatticeRealization)
    (N : M.NormalizedPolarization), HasDegreeSquare N.hom d

/-- A single positive degree index prime to `p` works for all normalized
realizations of a Harris datum. -/
theorem HarrisKottwitzPrimeLocalDatum.exists_pos_isNormalizedDegreeIndex :
    ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ Dat.IsNormalizedDegreeIndex P hAway compatibility d := by
  classical
  by_cases h₁ : Dat.IsNormalizedDegreeIndex P hAway compatibility 1
  · exact ⟨1, Nat.one_pos, Nat.coprime_one_left p, h₁⟩
  · simp only [HarrisKottwitzPrimeLocalDatum.IsNormalizedDegreeIndex, not_forall] at h₁
    obtain ⟨S, hSep, hNoeth, hConn, s, X, a, η, M, N, _⟩ := h₁
    let := hSep
    let := hNoeth
    let := hConn
    obtain ⟨d, hd, hdeg⟩ := M.dualWitness.exists_pos_hasDegreeSquare P
      M.prescribedRelativeDimension N.isPolarization a.hom
    have heq := N.hasDegreeSquare_iff.mp hdeg
    have hprime : N.geometricDegree.Coprime p := N.isPrimeToP.2 _
    rw [heq, Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ))] at hprime
    refine ⟨d, hd, hprime, fun S' _ _ _ s' X' a' η' M' N' => ?_⟩
    exact N'.hasDegreeSquare_iff.mpr ((N'.geometricDegree_eq N).trans heq)

#print axioms HarrisKottwitzPrimeLocalDatum.exists_pos_isNormalizedDegreeIndex

end Langlands.Shimura.CentralSimpleUnitaryData
