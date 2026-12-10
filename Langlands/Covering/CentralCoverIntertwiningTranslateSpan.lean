import Langlands.Covering.CentralCoverIntertwiningLeviOffset
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.CuspidalTestExpansion.PieceTranslates

/-!
# Positive Levi translate spans for covering intertwining integrals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints PositiveRealTorus
open EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {I J : StandardIndex F G fam.i fam.ν}
  {E : Type v} [Group E] [TopologicalSpace E]
  (π : E →* AdelicGroupPoints F G)

/-- The preimage of the positive split component of a standard parabolic. -/
def coverPositiveSplitSubgroup (J : StandardIndex F G fam.i fam.ν) : Subgroup E :=
  ((fam.positiveSplitComponent J).map (map F (fam.P J) G (fam.p J)).toMonoidHom).comap π

/-- The span of left translates by lifts of positive split points. -/
def coverSplitTranslateSpan (J : StandardIndex F G fam.i fam.ν) (f : E → ℂ) :
    Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ (Set.range fun b : coverPositiveSplitSubgroup fam π J =>
    fun e : E => f (b.val * e))

variable {fam π} [IsTopologicalGroup E] {σ : rationalSubgroup F G →* E}
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : fam.M J ⟶ fam.M I}
  (hW : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) w c)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jI : parabolicUnipotentImage F (fam.p I) (fam.iU I) →* E}
  {jJ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) →* E}
  (hjI : IsUnipotentLift π σ _ jI) (hjJ : IsUnipotentLift π σ _ jJ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p I) K)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "radJ" => (fam.iU J ≫ fam.p J)
local notation "wi" => σ (rationalInnerPoint F G w)
local notation "μ" => intertwiningMeasure F (fam.p I) (fam.iU I) radJ (innerAdelicPoint F G w)
local notation "Int" => intertwiningIntegral hK π σ (fam.iU I) radJ jJ w
local notation "inner" => intertwiningIntegrand hK π σ (fam.iU I) radJ jJ w

/-- Elements of the positive source translate span remain continuous,
radical invariant and integrable for the intertwining integral. Their
integrals lie in the positive target translate span of the integral of
the original function. -/
def CoverIntertwiningTranslateSpanStatement : Prop :=
  have := hW
  have := hπ
  have := hσ
  have := hjI
  have := hjJ
  have := ‹IsTopologicalGroup E›
  ∀ f : E → ℂ, Continuous f → (∀ n e, f (jI n * e) = f e) →
    ∀ lam : ComplexCharacterParameter F (fam.P I), (∀ e, Integrable (inner f lam e) μ) →
    ∀ g ∈ coverSplitTranslateSpan fam π I f,
      Continuous g ∧ (∀ n e, g (jI n * e) = g e) ∧ (∀ e, Integrable (inner g lam e) μ) ∧
      Int g lam ∈ coverSplitTranslateSpan fam π J (Int f lam)

set_option maxHeartbeats 2600000 in
theorem coverIntertwiningTranslateSpan : CoverIntertwiningTranslateSpanStatement hW hπ hσ hjI hjJ hK := by
  intro f hf hfU lam hfInt g hg
  let hG := fam.connectedReductive
  let hP := (fam.isCompatible I).parabolic
  let hQ := (fam.isCompatible J).parabolic
  let hU := fam.isUnipotentRadical I
  let hV := fam.isUnipotentRadical J
  let hl := (fam.isCompatible I).levi
  let hl' := (fam.isCompatible J).levi
  let : IsAffineHom (fam.U J).X.hom := IsClosedSubgroup.isAffineHom hV.1.isClosedSubgroup
  let : IsIso c := hW.isIso
  obtain ⟨d, hd, hdIso⟩ := fam.exists_splitComponent_iso_of_iso c
  let targetSpan := coverSplitTranslateSpan fam π J (Int f lam)
  let A (e : E) : (E → ℂ) →ₗ[ℂ] (LeftCosetSpace
      (intertwiningRationalSubgroup F (fam.p I) (fam.iU I) radJ (innerAdelicPoint F G w)) → ℂ) :=
    { toFun := fun g => inner g lam e
      map_add' := fun g h => funext fun x => by
        simp only [intertwiningIntegrand, parameterTwist, Pi.add_apply, add_mul]
      map_smul' := fun z g => funext fun x => by
        simp only [RingHom.id_apply, intertwiningIntegrand, parameterTwist, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  change g ∈ Submodule.span ℂ _ at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, rfl⟩ := hg
    obtain ⟨xP, hxP, hb⟩ := b.property
    obtain ⟨t, ht, rfl⟩ := hxP
    let bP := map F (fam.A I).toGrp (fam.P I) (fam.a I ≫ fam.l I) t
    let t' : intrinsicSubgroup F (fam.A J) :=
      ⟨map F (fam.A I).toGrp (fam.A J).toGrp (inv d) t,
        map_intrinsicSubgroup_le F (fam.A I) (fam.A J) (Additive.ofMul (inv d)) ⟨t, ht, rfl⟩⟩
    let m := map F (fam.A J).toGrp (fam.M J) (fam.a J) t'.val
    have hm : map F (fam.M J) (fam.P I) (c ≫ fam.l I) m = bP := by
      have hd' : inv d ≫ fam.a J ≫ c = fam.a I := by
        rw [← hd, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      simp only [m, t', bP, ← map_comp_apply_of_hom, Category.assoc]
      rw [← Category.assoc (fam.a J) c, ← Category.assoc (inv d) (fam.a J ≫ c), hd']
    let y := wi * b.val * wi⁻¹
    have hProj : π y = map F (fam.P J) G (fam.p J) (map F (fam.M J) (fam.P J) (fam.l J) m) := by
      have h := hW.adelic_comp_eq m
      rw [← map_comp_apply_of_hom (p := fam.l I) c, hm] at h
      have hb₀ : π b.val = map F (fam.P I) G (fam.p I) bP := hb.symm
      simp only [y, map_mul, map_inv, hσ (rationalInnerPoint F G w), hb₀, h]
      change (innerAdelicPoint F G w) * ((innerAdelicPoint F G w)⁻¹ * _ * innerAdelicPoint F G w) *
        (innerAdelicPoint F G w)⁻¹ = _
      group
    have hy : y ∈ coverPositiveSplitSubgroup fam π J := by
      refine ⟨map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) t'.val, ⟨t'.val, t'.property, rfl⟩, ?_⟩
      change map F (fam.P J) G (fam.p J) (map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) t'.val) = π y
      rw [map_comp_apply_of_hom, ← hProj]
    have hArg : wi⁻¹ * y * wi = b.val := by dsimp only [y]; group
    let scalar := parameterPower F (fam.P J) (halfModulusParameter F (fam.P J))
        (map F (fam.M J) (fam.P J) (fam.l J) m) *
      parameterPower F (fam.P I) (lam - halfModulusParameter F (fam.P I)) bP
    have hScalar : scalar ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hTrans (e : E) := coverIntertwiningLeviOffset hW hπ hσ hjI hjJ hK
      hG hP hU hl hQ hV hl' m y hProj f hf hfU lam e
    have hTerm (e : E) : Int f lam (y * e) = scalar * Int (fun x => f (b.val * x)) lam e := by
      have h := (hTrans e).1
      rw [hArg, hm] at h
      exact h
    have hInt (e : E) : Integrable (inner (fun x => f (b.val * x)) lam e) μ := by
      have h := (hTrans e).2
      rw [hArg] at h
      exact h.mp (hfInt _)
    refine ⟨hf.comp (continuous_const.mul continuous_id), ?_, hInt, ?_⟩
    · intro n e
      let α := conjAdelic (fam.p I) (fam.iU I) hU.1.isNormal bP
      have hα (x : parabolicUnipotentImage F (fam.p I) (fam.iU I)) :
          (α x).val = (MulAut.conj (π b.val)).toMonoidHom x.val := by
        change (α x).val = π b.val * x.val * (π b.val)⁻¹
        rw [conjAdelic_coe, show π b.val = map F (fam.P I) G (fam.p I) bP from hb.symm]
      have hconj (r : (map F (fam.U I) G (fam.iU I ≫ fam.p I)).toMonoidHom.range) :
          (MulAut.conj (π b.val)).toMonoidHom r.val ∈ parabolicUnipotentImage F (fam.p I) (fam.iU I) := by
        rw [← hα r]
        exact (α r).property
      let : Smooth (fam.U I).X.hom := hU.1.smooth
      have hLift := coverUnipotentConjugation F G (fam.U I) (fam.iU I ≫ fam.p I) hU.1.isUnipotent inferInstance
        E π hπ (parabolicUnipotentImage F (fam.p I) (fam.iU I)) jI jI hjI.lift hjI.lift b.val hconj n
      have hMove : b.val * jI n = jI (α n) * b.val :=
        eq_mul_of_mul_inv_eq (hLift.trans (congrArg jI (Subtype.ext (hα n).symm)))
      change f (b.val * (jI n * e)) = f (b.val * e)
      rw [← mul_assoc, hMove, mul_assoc, hfU]
    · have hSpan : (fun e => Int f lam (y * e)) ∈ targetSpan :=
        Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      have heq : Int (fun x => f (b.val * x)) lam = scalar⁻¹ • (fun e => Int f lam (y * e)) := by
        funext e
        change _ = scalar⁻¹ * Int f lam (y * e)
        rw [hTerm, ← mul_assoc, inv_mul_cancel₀ hScalar, one_mul]
      rw [heq]
      exact targetSpan.smul_mem _ hSpan
  | zero =>
    have hInt (e : E) : inner 0 lam e = 0 := (A e).map_zero
    have hZero : Int 0 lam = 0 := by
      funext e
      simp only [intertwiningIntegral, hInt, integral_zero, Pi.zero_apply]
    refine ⟨continuous_const, fun _ _ => rfl, fun e => ?_, hZero.symm ▸ targetSpan.zero_mem⟩
    rw [hInt]
    exact integrable_zero _ _ _
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    have hAdd (e : E) : inner (g₁ + g₂) lam e = inner g₁ lam e + inner g₂ lam e := (A e).map_add _ _
    have hTerm : Int (g₁ + g₂) lam = Int g₁ lam + Int g₂ lam := by
      funext e
      simp only [intertwiningIntegral, Pi.add_apply, hAdd, integral_add (hg₁.2.2.1 e) (hg₂.2.2.1 e)]
    refine ⟨hg₁.1.add hg₂.1, fun n e => ?_, fun e => ?_, hTerm.symm ▸ targetSpan.add_mem hg₁.2.2.2 hg₂.2.2.2⟩
    · simp only [Pi.add_apply, hg₁.2.1 n e, hg₂.2.1 n e]
    · rw [hAdd]
      exact (hg₁.2.2.1 e).add (hg₂.2.2.1 e)
  | smul z g _ hg =>
    have hSmul (e : E) : inner (z • g) lam e = z • inner g lam e := (A e).map_smul _ _
    have hTerm : Int (z • g) lam = z • Int g lam := by
      funext e
      simp only [intertwiningIntegral, Pi.smul_apply, hSmul, integral_smul]
    refine ⟨hg.1.const_smul z, fun n e => ?_, fun e => ?_, hTerm.symm ▸ targetSpan.smul_mem _ hg.2.2.2⟩
    · simp only [Pi.smul_apply, hg.2.1 n e]
    · rw [hSmul]
      exact (hg.2.2.1 e).smul z

end Langlands.Covering.CentralCover
