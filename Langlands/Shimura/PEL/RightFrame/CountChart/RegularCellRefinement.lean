import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellTraceDescent
import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellLevel
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzAuxiliaryPrime
import Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport
import Langlands.Shimura.Unitary.KottwitzGeometricChartProof
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity
import Langlands.LocalField.ResidueNormalization

/-! # A single split auxiliary prime for a finite set of labels -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open _root_.CategoryTheory NumberField _root_.Algebra Langlands.Global
open Langlands.Global.AdelicFunctoriality
open Langlands.GaloisRepresentation KottwitzLocal KottwitzUnramified LevelHecke CompactOpenLevel
open BaseChange GeneralLinear.Iwasawa KazhdanPatterson Unramified
open Correspondence (sphericalSubgroup)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

/-- Choose an auxiliary factor, a refined level and a family of regular labels covering
all strict weights and all complementary coordinates. At any other comparison prime,
vanishing for that family suffices for the original finite test. -/
theorem exists_regularCellRefinement
    {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    (L : Type) [Field L] [NumberField L] [IsCMField L] [IsQuadraticExtension ℚ L] [Algebra L F]
    (U : SmallCMLevel D) (s : Finset D.rationalInvolution.FiniteAdelicPoints) :
    ∃ (q₀ : ℕ) (_ : Fact q₀.Prime)
      (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
      (w : FinitePlacesAbove F (rationalPrimePlace q₀)) (U' : SmallCMLevel D)
      (X : Type) (b : X → D.rationalInvolution.FiniteAdelicPoints),
    (∀ (x : X) {K : Type} [Field K], HasRegularSupportAt D U' q₀ cq w {b x} (fun _ => (1 : K))) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ≠ q₀ →
    ∀ (ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
      (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p))
      (hs : (inverseOpposite U.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p
            (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (ch.level.comap (D.rationalInvolution.dividingLocalMap p
          ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway),
    ∃ (Kaway' : Subgroup (D.rationalInvolution.PrimeToPoints p))
      (hs' : (inverseOpposite U'.obj).subgroup.map
          (D.rationalInvolution.finiteAdelicPointsSplit p
            (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
        (ch.level.comap (D.rationalInvolution.dividingLocalMap p
          ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway'),
    ∀ {Γ k : Type} [Group Γ] [Field k] [CharZero k] [Algebra k ℂ]
      (f : LevelHeckeAlgebra ℚ ch.level) (γ : Γ) {N : ℕ}
      (Y : Fin N → Action (SmoothRep.{0,0,0} k D.rationalInvolution.FiniteAdelicPoints) Γ),
    (∀ i, (Y i).V.IsAdmissible) →
    (∀ x, cellAlternatingTrace hs' f γ n Y (b x) = 0) →
    ∀ g ∈ s, cellAlternatingTrace hs f γ n Y g = 0 := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (lt_trans Nat.zero_lt_one D.rank_gt_one).ne'
  let Q := inverseOpposite U.obj
  obtain ⟨S, hS⟩ := KottwitzGlobal.exists_finiteLocalSupport D.rationalInvolution Q s
  obtain ⟨q₀, hq₀, hnot, -, hq, cq, Raway, hprod⟩ := exists_splitGoodPrime_not_mem D L Q S
  obtain ⟨w⟩ := KottwitzLocal.nonempty_upperPlace (E := E) (K := F) (p := q₀) hq
  obtain ⟨chart⟩ := geometricChartExistence.{0, 0, 0} (E := E) (K := F) (A := A)
    D.toSecondKindInvolution (r + 1) q₀ cq (padicAlgClComplexEquiv q₀).symm.toRingHom
  have hU := map_level_adelicUpperFactorSplit (r := r) (p := q₀) cq hq w chart
    (K := Q.subgroup) (Kaway := Raway) hprod
  let e := adelicUpperFactorSplit cq hq w
  let R := awayProjectionLevel e Q
  have hR := subgroup_awayProjectionLevel_upperFactor cq hq w Q hU
  rw [← hR] at hU
  obtain ⟨U', hU', keep⟩ := exists_regularCellLevel D cq hq w U hU
  let M := splitPlaceField w.1
  let v : M.Carrierˣ := Units.mk0 _ (LocalField.uniformizer_ne_zero M.Carrier)
  have hv : FML.ord M.Carrier (v : M.Carrier) = 1 := LocalField.ord_uniformizer M.Carrier
  let X := StrictWeight (r+1) × (OtherUpperFactors r w × D.rationalInvolution.PrimeToPoints q₀)
  let b : X → D.rationalInvolution.FiniteAdelicPoints := fun x =>
    e.symm (diagonalUnits (uniformizerDiagonal v x.1.val), x.2)
  refine ⟨q₀, hq₀, cq, w.1, U', X, b, ?_, ?_⟩
  · intro x K _
    exact hasRegularSupportAt_regularCell D cq hq w U' hU' v hv x.1 x.2 _
  intro p _ hpq ch Kaway hs
  obtain ⟨Kaway', hs'⟩ := keep p hpq ch Kaway hs
  refine ⟨Kaway', hs', ?_⟩
  intro Γ k _ _ _ _ f γ N Y hY hz g hg
  have hfirst : (e g).1 ∈ sphericalSubgroup M r := by
    obtain ⟨z, hzQ, heq⟩ := hS q₀ hnot g hg
    have hz' := Subgroup.mem_map_of_mem e.toMonoidHom hzQ
    rw [hU] at hz'
    have hzg : (e z).1 = (e g).1 := by
      change D.rationalInvolution.finiteLocalMap (rationalPrimePlace q₀) z = _ at heq
      dsimp only [e]
      rw [adelicUpperFactorSplit_apply, adelicUpperFactorSplit_apply, heq]
    rw [← hzg]
    exact hz'.1
  exact cellAlternatingTrace_descent M v hv e R hU hU'
    (adelicUpperFactorSplit_localInclusion_fst cq hq w hpq) hs hs' f γ (r+1) Y hY g hfirst
    (fun d => hz (d, (e g).2))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
