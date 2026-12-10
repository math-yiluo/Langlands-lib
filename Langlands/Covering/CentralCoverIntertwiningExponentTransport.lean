import Langlands.Covering.CentralCoverIntertwiningLeviOffset
import Langlands.Covering.CentralCoverSplitExponentDecomposition
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicStandardPositiveLog
import Langlands.Global.AdelicWeylPositiveTransport

/-!
# Weyl transport of exponents on the cover
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints PositiveRealTorus Multiplicative
open EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X}
  {c : fam.M J ⟶ fam.M I} {pr : fam.P J ⟶ fam.M J}
  (hW : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w c)
  (hpr : fam.l J ≫ pr = 𝟙 (fam.M J))
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjI : IsUnipotentLift π σ _ jI) (hjJ : IsUnipotentLift π σ _ jJ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)
  (sI₀ : Multiplicative (RealCharacterDual F (fam.P I)) →ₜ* AdelicGroupPoints F (fam.P I))
  (sJ₀ : Multiplicative (RealCharacterDual F (fam.P J)) →ₜ* AdelicGroupPoints F (fam.P J))
  (sI : Multiplicative (RealCharacterDual F (fam.P I)) →* E)
  (sJ : Multiplicative (RealCharacterDual F (fam.P J)) →* E)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "DP" => RealCharacterDual F (fam.P I)
local notation "DQ" => RealCharacterDual F (fam.P J)
local notation "radJ" => (fam.iU J ≫ fam.p J)
local notation "wA" => innerAdelicPoint F G w
local notation "wi" => σ (rationalInnerPoint F G w)
local notation "Γ" => intertwiningRationalSubgroup F (fam.p I) (fam.iU I) radJ wA
local notation "μ" => intertwiningMeasure F (fam.p I) (fam.iU I) radJ wA
local notation "δI" => halfModulusParameter F (fam.P I)
local notation "δJ" => halfModulusParameter F (fam.P J)
local notation "weyl" => weylParameter (fam.l I) c pr

/-- The unnormalized exponent of the covering intertwining integral is the
Weyl translate of the source exponent plus the inducing parameter minus the
source half-modulus, with the target half-modulus added. -/
def CoverIntertwiningExponentTransportStatement : Prop :=
  have := hW
  have := hpr
  have := hπ
  have := hσ
  have := hjI
  have := hjJ
  have := ‹IsTopologicalGroup E›
  (∀ x ∈ fam.positiveSplitComponent I, sI₀ (ofAdd (characterLog F (fam.P I) x)) = x) →
    (∀ a, sJ₀ a ∈ fam.positiveSplitComponent J) →
    (∀ a, characterLog F (fam.P J) (sJ₀ a) = a.toAdd) →
    (∀ a, π (sI a) = map F (fam.P I) G (fam.p I) (sI₀ a)) →
    (∀ a, π (sJ a) = map F (fam.P J) G (fam.p J) (sJ₀ a)) →
    ∀ φ : E → ℂ, Continuous φ → (∀ n e, φ (jI n * e) = φ e) →
    ∀ ν lam : ComplexCharacterParameter F (fam.P I),
      HasCoverSplitExponent sI ν φ →
      (∀ e, Integrable (intertwiningIntegrand hK π σ (fam.iU I) radJ jJ w φ lam e) μ) →
      HasCoverSplitExponent sJ (δJ + weyl (ν + (lam - δI)))
        (intertwiningIntegral hK π σ (fam.iU I) radJ jJ w φ lam)

set_option maxHeartbeats 2600000 in
include hW hpr hπ hσ hjI hjJ in
/-- The same polynomial degree bound holds after Weyl transport. -/
theorem coverIntertwiningExponentTransportOfDegree
    (hIInv : ∀ x ∈ fam.positiveSplitComponent I, sI₀ (ofAdd (characterLog F (fam.P I) x)) = x)
    (hJMem : ∀ a, sJ₀ a ∈ fam.positiveSplitComponent J)
    (hJLog : ∀ a, characterLog F (fam.P J) (sJ₀ a) = a.toAdd)
    (hIProj : ∀ a, π (sI a) = map F (fam.P I) G (fam.p I) (sI₀ a))
    (hJProj : ∀ a, π (sJ a) = map F (fam.P J) G (fam.p J) (sJ₀ a))
    (φ : E → ℂ) (hφ : Continuous φ) (hφU : ∀ n e, φ (jI n * e) = φ e)
    (ν lam : ComplexCharacterParameter F (fam.P I)) (k : ℕ)
    (hk : HasCoverSplitExponentOfDegree sI ν k φ)
    (hint : ∀ e, Integrable (intertwiningIntegrand hK π σ (fam.iU I) radJ jJ w φ lam e) μ) :
    HasCoverSplitExponentOfDegree sJ (δJ + weyl (ν + (lam - δI))) k
      (intertwiningIntegral hK π σ (fam.iU I) radJ jJ w φ lam) := by
  let hG := fam.connectedReductive
  let hP := (fam.isCompatible I).parabolic
  let hQ := (fam.isCompatible J).parabolic
  let hU := fam.isUnipotentRadical I
  let hV := fam.isUnipotentRadical J
  let hl := (fam.isCompatible I).levi
  let hl' := (fam.isCompatible J).levi
  let : IsAffineHom (fam.M I).X.hom := hl.isConnectedReductive.isAffineHom
  let : IsAffineHom (fam.U J).X.hom := IsClosedSubgroup.isAffineHom hV.1.isClosedSubgroup
  let : Smooth (fam.U J).X.hom := hV.1.smooth
  let L := realCharacterDualMap F (fam.P J) (fam.P I) (pr ≫ c ≫ fam.l I)
  let lmap : Multiplicative DQ →* Multiplicative DP := AddMonoidHom.toMultiplicative L.toAddMonoidHom
  have hData (a : Multiplicative DQ) : ∃ m : AdelicGroupPoints F (fam.M J),
      sJ₀ a = map F (fam.M J) (fam.P J) (fam.l J) m ∧
      sI₀ (lmap a) = map F (fam.M J) (fam.P I) (c ≫ fam.l I) m ∧
      characterLog F (fam.P I) (sI₀ (lmap a)) = L a.toAdd := by
    obtain ⟨t, ht, hq⟩ := hJMem a
    let t₁ : intrinsicSubgroup F (fam.A J) := ⟨t, ht⟩
    let m := map F (fam.A J).toGrp (fam.M J) (fam.a J) t
    let q₁ := positivePointMap F (fam.P J) (fam.A J) (fam.a J ≫ fam.l J) t₁
    let p₁ := map F (fam.P J) (fam.P I) (pr ≫ c ≫ fam.l I) q₁
    have hq₁ : q₁ = sJ₀ a := hq
    have hmQ : q₁ = map F (fam.M J) (fam.P J) (fam.l J) m := by
      dsimp only [q₁, m]
      rw [positivePointMap_apply, map_comp_apply_of_hom]
    have hmP : p₁ = map F (fam.M J) (fam.P I) (c ≫ fam.l I) m := by
      dsimp only [p₁]
      rw [hmQ, ← map_comp_apply_of_hom, ← Category.assoc (fam.l J) pr, hpr, Category.id_comp]
    obtain ⟨hpos, _, hlog, _⟩ :=
      weylPositiveTransport (fam.isCompatible I).splitComponent (fam.isCompatible J).splitComponent hW hpr t₁
    change p₁ ∈ fam.positiveSplitComponent I at hpos
    change characterLog F (fam.P I) p₁ = L (characterLog F (fam.P J) q₁) at hlog
    rw [hq₁, hJLog] at hlog
    have hi₁ : sI₀ (lmap a) = p₁ := by
      change sI₀ (ofAdd (L a.toAdd)) = p₁
      rw [← hlog, hIInv p₁ hpos]
    exact ⟨m, hq₁.symm.trans hmQ, hi₁.trans hmP, hi₁ ▸ hlog⟩
  have hConj (a : Multiplicative DQ) : wi⁻¹ * sJ a * wi = sI (lmap a) := by
    let : Finite π.ker := hπ.finite_ker.to_subtype
    let k := Nat.card π.ker
    have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hpow : Function.Surjective fun z : Multiplicative DQ => z ^ k := by
      intro z
      refine ⟨ofAdd ((k : ℝ)⁻¹ • z.toAdd), ?_⟩
      apply toAdd.injective
      change k • ((k : ℝ)⁻¹ • z.toAdd) = z.toAdd
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk, one_smul]
    have hEq := hπ.eq_of_comp_eq_of_power_surjective hpow
      (j₁ := (MulAut.conj wi⁻¹).toMonoidHom.comp sJ) (j₂ := sI.comp lmap) (by
        apply MonoidHom.ext
        intro a
        obtain ⟨m, hmQ, hmP, _⟩ := hData a
        have hWm := hW.adelic_comp_eq m
        rw [← map_comp_apply_of_hom (p := fam.l I) c, ← hmQ, ← hmP] at hWm
        change π (wi⁻¹ * sJ a * (wi⁻¹)⁻¹) = π (sI (lmap a))
        simp only [inv_inv, map_mul, map_inv, hσ (rationalInnerPoint F G w), hJProj, hIProj]
        exact hWm.symm)
    have h := DFunLike.congr_fun hEq a
    change wi⁻¹ * sJ a * (wi⁻¹)⁻¹ = sI (lmap a) at h
    simpa only [inv_inv] using h
  let inner := intertwiningIntegrand hK π σ (fam.iU I) radJ jJ w
  let term := intertwiningIntegral hK π σ (fam.iU I) radJ jJ w
  let shift (X : DQ) (e : E) := φ (sI (ofAdd (L X)) * e)
  let factor (X : DQ) := Complex.exp (complexParameterPairing F (fam.P J) (δJ + weyl (lam - δI)) X)
  have hTranslation (X : DQ) (e : E) :
      term φ lam (sJ (ofAdd X) * e) = factor X * term (shift X) lam e ∧
      Integrable (inner (shift X) lam e) μ := by
    obtain ⟨m, hmQ, hmP, hlog⟩ := hData (ofAdd X)
    have hb : π (sJ (ofAdd X)) = map F (fam.P J) G (fam.p J)
        (map F (fam.M J) (fam.P J) (fam.l J) m) := (hJProj _).trans (congrArg _ hmQ)
    obtain ⟨hEq, hInt⟩ := coverIntertwiningLeviOffset hW hπ hσ hjI hjJ hK
      hG hP hU hl hQ hV hl' m (sJ (ofAdd X)) hb φ hφ hφU lam e
    have hShift : (fun y => φ ((wi⁻¹ * sJ (ofAdd X) * wi) * y)) = shift X := by
      funext y
      rw [hConj]
      rfl
    rw [hShift, ← hmQ, ← hmP] at hEq
    rw [hShift] at hInt
    refine ⟨?_, hInt.mp (hint _)⟩
    refine hEq.trans ?_
    simp only [factor, parameterPower, hJLog, hlog, toAdd_ofAdd, map_add, LinearMap.add_apply,
      weylParameter_pairing, Complex.exp_add, L, term]
  let : FiniteDimensional ℝ DQ := (fam.standardPositiveLog J).1
  intro e
  let f (z : LeftCosetSpace Γ) (X : DQ) :=
    Complex.exp (-complexParameterPairing F (fam.P I) ν (L X)) * inner (shift X) lam e z
  have hPoly (z : LeftCosetSpace Γ) : f z ∈ polynomialFunctions DQ k := by
    let y := wi⁻¹ * jJ (Quotient.out z) * e
    have hmem := polynomialFunctions_comp_linear L (hk y)
    have hEq : f z = hK.heightPower lam (π y) •
        ((fun Y : DP => φ (sI (ofAdd Y) * y) *
          Complex.exp (-complexParameterPairing F (fam.P I) ν Y)) ∘ L) := by
      funext X
      change _ = hK.heightPower lam (π y) *
        (φ (sI (ofAdd (L X)) * y) * Complex.exp (-complexParameterPairing F (fam.P I) ν (L X)))
      simp only [f, inner, intertwiningIntegrand, parameterTwist, shift, y]
      ring
    rw [hEq]
    exact Submodule.smul_mem _ _ hmem
  have hInt (X : DQ) : Integrable (fun z => f z X) μ :=
    ((hTranslation X e).2).const_mul _
  have hEq : (fun X : DQ => term φ lam (sJ (ofAdd X) * e) *
      Complex.exp (-complexParameterPairing F (fam.P J) (δJ + weyl (ν + (lam - δI))) X)) =
      fun X => ∫ z, f z X ∂μ := by
    funext X
    rw [(hTranslation X e).1]
    dsimp only [f]
    rw [integral_const_mul]
    change (factor X * term (shift X) lam e) *
      Complex.exp (-complexParameterPairing F (fam.P J) (δJ + weyl (ν + (lam - δI))) X) =
      Complex.exp (-complexParameterPairing F (fam.P I) ν (L X)) * term (shift X) lam e
    rw [mul_right_comm, ← Complex.exp_add]
    congr 2
    simp only [map_add, LinearMap.add_apply, weylParameter_pairing]
    ring
  rw [hEq]
  exact exponentPolynomialIntegral k f μ hPoly hInt

theorem coverIntertwiningExponentTransport :
    CoverIntertwiningExponentTransportStatement hW hpr hπ hσ hjI hjJ hK sI₀ sJ₀ sI sJ := by
  intro hIInv hJMem hJLog hIProj hJProj φ hφ hφU ν lam hν hint
  obtain ⟨k, hk⟩ := hν
  exact ⟨k, coverIntertwiningExponentTransportOfDegree hW hpr hπ hσ hjI hjJ hK sI₀ sJ₀ sI sJ
    hIInv hJMem hJLog hIProj hJProj φ hφ hφU ν lam k hk hint⟩

end Langlands.Covering.CentralCover
