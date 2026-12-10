import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDegreeSquare
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationEqualDegreeRay
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimeToPPolarizationPullback
import Langlands.AbelianScheme.RationalIsoRelativeDimensionProof
import Langlands.Shimura.PEL.HarrisKottwitzTameInvariantModelComparison

/-! # Actual polarizations on tame-invariant integral models -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.TameInvariantModel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {t : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p}
    {x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}
    (M : TameInvariantModel x)

local notation "g" => Module.finrank ℚ E * n ^ 2
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))

theorem prescribedRelativeDimension : M.abelian.HasRelativeDimension g :=
  (rationalIsoRelativeDimension S M.abelian x.tuple.abelian (Functor.mapIso rat M.iso) _).mpr
    x.tuple.dimension

/-- An actual prime-to-`p` polarization in the ray specified by the tuple. -/
structure RayPolarization where
  dualWitness : DualWitness M.abelian
  hom : M.abelian ⟶ dualWitness.dual P
  isPolarization : dualWitness.IsPolarization P hom
  isPrimeToP : IsPrimeToPIsogeny p hom
  scalar : (PrimeLocalIntegers p)ˣ
  hom_localizes : homToHomP p hom = scalar.val •
    dualWitness.pullbackP P p x.tuple.dualWitness M.iso.hom x.tuple.polarization

theorem nonempty_rayPolarization [ConnectedSpace S] : Nonempty M.RayPolarization := by
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  let V := DualWitness.ofQuasiSeparated M.abelian
  have hpol := V.isPrimeToPPolarization_pullbackP P x.tuple.dualWitness
    (awayIndex_isUnit s) a.hom (f := M.iso.hom) inferInstance x.tuple.isPolarization
  obtain ⟨_, k, μ, hk, hμ, hμp, he⟩ := hpol
  obtain ⟨u, hu⟩ := PrimeLocalIntegers.isUnit_natCast p hk
  exact ⟨⟨V, μ, hμ, hμp, u, he.symm.trans (congrArg (· • _) hu.symm)⟩⟩

namespace RayPolarization

variable {M} (μ : M.RayPolarization)

theorem exists_pos_hasDegreeSquare [ConnectedSpace S] :
    ∃ d : ℕ, 0 < d ∧ HasDegreeSquare μ.hom d := by
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  exact μ.dualWitness.exists_pos_hasDegreeSquare P M.prescribedRelativeDimension μ.isPolarization a.hom

/-- The polarization ray comparison is unchanged by actual base change. -/
def pullbackOver (b : T ⟶ S) (hb : b ≫ s = t) : (M.pullbackOver b hb).RayPolarization := by
  let V := μ.dualWitness
  let V' := V.pullback P b
  let lam' := V.pullbackMap P b V' μ.hom
  let J := V.baseChangeIso P b V'
  have hpol : V'.IsPolarization P lam' :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S T b M.abelian
      V.hasDual V.geometry V.inverseBundle V.evaluation
      V'.hasDual V'.geometry V'.inverseBundle V'.evaluation μ.hom μ.isPolarization
  refine ⟨V', lam', hpol, ⟨hpol.1, ?_⟩, μ.scalar, ?_⟩
  · have : IsFinite (AbelianScheme.hom μ.hom) := μ.isPrimeToP.1.1
    have : Flat (AbelianScheme.hom μ.hom) := μ.isPrimeToP.1.2.1
    have hh := μ.isPrimeToP.1.baseChange b
    have : IsFinite (AbelianScheme.hom ((baseChange b).map μ.hom)) := hh.1
    have : Flat (AbelianScheme.hom ((baseChange b).map μ.hom)) := hh.2.1
    let e := underlyingSchemeIso J
    intro y
    change ((AbelianScheme.hom ((baseChange b).map μ.hom) ≫ e.hom).finrank y).Coprime p
    rw [finrank_comp_iso _ e, Scheme.Hom.finrank_of_isPullback _ _ _ _ (hom_baseChange_isPullback b μ.hom)]
    exact μ.isPrimeToP.2 _
  · have hmap := congrArg (V.pullbackPMap P p b V') μ.hom_localizes
    rw [homToHomP_apply p, DualWitness.pullbackPMap_tmul P p, map_smul,
      DualWitness.pullbackPMap_pullbackP P p] at hmap
    exact hmap

theorem hasDegreeSquare_pullbackOver (b : T ⟶ S) (hb : b ≫ s = t)
    {d : ℕ} (hd : HasDegreeSquare μ.hom d) :
    HasDegreeSquare (μ.pullbackOver b hb).hom d :=
  HasDegreeSquare.post_iso (μ.isPolarization.1.baseChange b)
    (HasDegreeSquare.baseChange μ.isPolarization.1 hd b)
    (μ.dualWitness.baseChangeIso P b (μ.dualWitness.pullback P b))

variable {N : TameInvariantModel y} (ν : N.RayPolarization)

/-- An actual comparison of invariant models preserves their polarizations if
the two chosen polarizations in the prescribed rays have the same degree. -/
theorem transportMap_eq_of_hasDegreeSquare [ConnectedSpace S]
    (e : WithAwayLevel.Iso x y) (i : M.abelian ≅ N.abelian)
    (hi : homToHomP p i.hom = ((M.iso ≪≫ e.tupleIso.iso) ≪≫ N.iso.symm).hom)
    {d : ℕ} (hd : 0 < d) (hμ : HasDegreeSquare μ.hom d) (hν : HasDegreeSquare ν.hom d) :
    DualWitness.transportMap P i μ.dualWitness ν.dualWitness ν.hom = μ.hom := by
  let V := μ.dualWitness
  let V' := ν.dualWitness
  let lam := DualWitness.transportMap P i V V' ν.hom
  have hlam : V.IsPolarization P lam :=
    DualWitness.isPolarization_transportMap P i V V' ν.hom ν.isPolarization
  have hdeg : HasDegreeSquare lam d := by
    unfold lam DualWitness.transportMap
    exact HasDegreeSquare.pre_iso (ν.isPolarization.1.comp (isIsogeny_of_iso (V.mapIso P V' i)))
      (HasDegreeSquare.post_iso ν.isPolarization.1 hν (V.mapIso P V' i)) i
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  apply V.eq_of_rational_multiple_of_hasDegreeSquare P M.prescribedRelativeDimension
    (Nat.mul_pos Module.finrank_pos (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2))
    hd μ.isPolarization hlam hμ hdeg a.hom
  let u := ν.scalar * e.tupleIso.scalar * μ.scalar⁻¹
  refine (show Rationalization.ofHom lam = PrimeLocalIntegers.toRat p u.val •
    Rationalization.ofHom μ.hom from ?_)
  have hl : homToHomP p lam = (u : PrimeLocalIntegers p) • homToHomP p μ.hom := by
    have hcomp : compP p _ _ _ (homToHomP p i.hom) N.iso.hom =
        compP p _ _ _ M.iso.hom e.tupleIso.iso.hom := by
      change homToHomP p i.hom ≫ N.iso.hom = M.iso.hom ≫ e.tupleIso.iso.hom
      rw [hi, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    change homToHomP p (i.hom ≫ ν.hom ≫ V.map P V' i.hom) = _
    rw [← compP_homToHomP, ← compP_homToHomP, ← compP_assoc, ← DualWitness.dualP_homToHomP]
    change V.pullbackP P p V' (homToHomP p i.hom) (homToHomP p ν.hom) = _
    rw [ν.hom_localizes, DualWitness.pullbackP_smul, ← DualWitness.pullbackP_compP, hcomp,
      DualWitness.pullbackP_compP, e.tupleIso.polarization_eq, DualWitness.pullbackP_smul,
      μ.hom_localizes, smul_smul, smul_smul, ← Units.val_mul]
    congr 1
    simp [u, mul_assoc]
  have hr := congrArg (homPToHom0 p M.abelian (V.dual P)) hl
  dsimp only [V] at hr
  rw [homPToHom0_homToHomP, homPToHom0_smul, homPToHom0_homToHomP] at hr
  exact hr

#print axioms prescribedRelativeDimension
#print axioms nonempty_rayPolarization
#print axioms exists_pos_hasDegreeSquare
#print axioms pullbackOver
#print axioms hasDegreeSquare_pullbackOver
#print axioms transportMap_eq_of_hasDegreeSquare

end RayPolarization

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.TameInvariantModel
