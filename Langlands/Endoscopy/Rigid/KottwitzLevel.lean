import Langlands.Endoscopy.Rigid.KottwitzCoordinate
import Langlands.Endoscopy.Rigid.KottwitzSplit
import Langlands.Endoscopy.Rigid.BasicTorusMap

/-! # Basic cocycles at a fixed splitting field -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open ClassFieldTheory.Local GaloisCohomology LocalDuality groupCohomology KottwitzSplit
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {E : DExtension F K}

local notation "B" => affinePoints S.toGrp (CommAlgCat.of F K)
local notation "Z" => {z // IsBasicCocycle E (𝟙 S.toGrp) z}

/-- For a torus, cohomology preserves the entire restriction to the kernel. -/
theorem basic_restrict_eq {z z' : Z} (h : BasicH1.mk E _ z = BasicH1.mk E _ z')
    (x : DPoints F K) : z.val.val (E.incl x) = z'.val.val (E.incl x) := by
  obtain ⟨b,hb⟩ := Quotient.exact h
  have he : z'.val.val (E.incl x) = b⁻¹ * z.val.val (E.incl x) * E.proj (E.incl x) • b :=
    hb (E.incl x)
  rw [he, E.proj_incl, one_smul, mul_right_comm, inv_mul_cancel, one_mul]

namespace KottwitzLevel

variable {N : OpenNormalSubgroup Gal(K/F)}

private theorem left_kernel (z : Z) (x : DPoints F K) (w : E.carrier) :
    z.val.val (E.incl x * w) = z.val.val (E.incl x) * z.val.val w := by
  rw [z.val.property]
  change _ * E.proj (E.incl x) • z.val.val w = _
  rw [E.proj_incl, one_smul]

theorem fixed [IsGalois F K] [CharZero F] [IsSepClosure F K] (hS : IsTorus S.toGrp) (z : Z)
    (m : Ylat F K S)
    (hm : ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom m (x.val N))
    (σ : Gal(K/F)) : torusAction F K S σ m = m := by
  obtain ⟨w,rfl⟩ := E.surjective_proj σ
  apply dPoints_eval_ext hS N
  intro x
  obtain ⟨v,hv⟩ := dPoints_surjective N
    (Units.map (E.proj w).symm.toMonoidHom (x.val N))
  change v.val N = _ at hv
  have hd : (dAction (E.proj w) v).val N = x.val N := by
    change Units.map (E.proj w).toMonoidHom (v.val N) = _
    rw [hv]
    apply Units.ext
    exact (E.proj w).apply_symm_apply _
  have he : w * E.incl v = E.incl (dAction (E.proj w) v) * w := by
    rw [← E.conj_incl, inv_mul_cancel_right]
  have hz := congrArg z.val.val he
  rw [left_kernel, z.val.property, mul_comm (z.val.val (E.incl _)), mul_left_cancel_iff,
    hm, hm] at hz
  change E.proj w • cocharacterEvalHom m (v.val N) = _ at hz
  rw [cocharacterEvalHom_galois, show Units.map (E.proj w).toMonoidHom (v.val N) =
    (dAction (E.proj w) v).val N from rfl, hd] at hz
  exact hz

variable {L : Type u} [Field L] [Algebra F L] [Algebra L K] [IsScalarTower F L K]
    [FiniteDimensional F L] [IsGalois F L] [Fintype Gal(L/F)]
    (C : FundamentalCoordinate E N L) (hS : IsTorus S.toGrp)
    (hs : IsSplitTorus (baseChanged F L S).toGrp)

local notation "p" => (AlgEquiv.restrictNormalHom L : Gal(K/F) →* Gal(L/F))
local notation "D" => latticeRepresentation F L S
local notation "extY" => cocharacterLattice.towerExtension F L K S
local notation "q" => standard F L K S C.a

omit [FiniteDimensional F L] in
include hs in
theorem norm_fixed (y : Ylat F L S) (σ : Gal(K/F)) :
    torusAction F K S σ (extY ((D).ρ.norm y)) = extY ((D).ρ.norm y) := by
  rw [← ext_act F L K S hs, Representation.self_norm_apply]

omit [FiniteDimensional F L] in
include C in
private theorem t_left (x : DPoints F K) (w : E.carrier) :
    C.t (E.incl x * w) = x.val N * C.t w := by
  have hu (u : Kˣ) : Units.map (1 : Gal(K/F)).toMonoidHom u = u := rfl
  rw [C.mul, E.proj_incl, hu, C.incl, show (1 : Gal(K/F)).restrictNormal L = 1 from
    map_one p, cocycles₂_map_one_fst, C.normalized, map_zero, toMul_zero, mul_one]

omit [FiniteDimensional F L] in
include C in
private theorem decompose (s : Gal(K/F) → E.carrier) (hs₁ : Continuous s)
    (hs₂ : ∀ σ, E.proj (s σ) = σ) (z : Z) (m : Ylat F K S)
    (hm : ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom m (x.val N)) :
    ∃ c : Gal(K/F) → B, IsLocallyConstant c ∧
      ∀ w, z.val.val w = cocharacterEvalHom m (C.t w) * c (E.proj w) := by
  let u := cocharacterEvalHom m
  let c (σ : Gal(K/F)) := z.val.val (s σ) / u (C.t (s σ))
  refine ⟨c, (z.property.1.comp_continuous hs₁).div ((C.lc.comp_continuous hs₁).comp u),
    fun w => ?_⟩
  have hx : w * (s (E.proj w))⁻¹ ∈ E.incl.range := by
    rw [E.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hs₂, mul_inv_cancel]
  obtain ⟨x,hx⟩ := hx
  have he : E.incl x * s (E.proj w) = w := by rw [hx, inv_mul_cancel_right]
  have hz := left_kernel z x (s (E.proj w))
  have ht := t_left C x (s (E.proj w))
  rw [he, hm] at hz
  rw [he] at ht
  unfold c u
  rw [hz, ht, map_mul, mul_assoc, mul_comm _ (_ / _), div_mul_cancel]

variable [IsGalois F K]

omit [FiniteDimensional F L] in
/-- The coordinate factor absorbs precisely the prescribed differential. -/
private theorem multiply_iff (m : Ylat F K S)
    (hm : ∀ σ, torusAction F K S σ m = m) (c : Gal(K/F) → B) (v w : E.carrier) :
    let u := cocharacterEvalHom m
    u (C.t (v * w)) * c (E.proj (v * w)) =
        (u (C.t v) * c (E.proj v)) * E.proj v • (u (C.t w) * c (E.proj w)) ↔
      c (E.proj v) * E.proj v • c (E.proj w) = c (E.proj v * E.proj w) *
        u (unitInclusion L K (C.a (p (E.proj v), p (E.proj w)))).toMul := by
  dsimp only
  rw [C.mul, map_mul, map_mul, map_mul, smul_mul', cocharacterEvalHom_galois, hm,
    mul_mul_mul_comm (cocharacterEvalHom m (C.t v)), mul_assoc, mul_left_cancel_iff,
    mul_comm, eq_comm]
  rfl

/-- The basic representative defined using a single finite coordinate. -/
def cocycle (C : FundamentalCoordinate E N L) (hS : IsTorus S.toGrp)
    (hs : IsSplitTorus (baseChanged F L S).toGrp) (y : Ylat F L S) : Z := by
  let m := extY ((D).ρ.norm y)
  let u := cocharacterEvalHom m
  have hp : IsLocallyConstant p :=
    (IsLocallyConstant.of_discrete (id : Gal(L/F) → Gal(L/F))).comp_continuous
      (BrauerComparison.normalKrullRestriction F L K).continuous
  refine ⟨⟨fun w => u (C.t w) * standard F L K S C.a y (p (E.proj w)), fun v w => ?_⟩,
    (C.lc.comp u).mul ((hp.comp_continuous E.continuous_proj).comp (standard F L K S C.a y)),
    N, m, fun x => ?_⟩
  · apply (multiply_iff C m (norm_fixed hs y) (fun σ => standard F L K S C.a y (p σ)) v w).mpr
    exact differential F L K S hs hS C.a y (E.proj v) (E.proj w)
  · change u (C.t (E.incl x)) * standard F L K S C.a y (p (E.proj (E.incl x))) = _
    rw [basicTorus_id, C.incl, E.proj_incl, map_one, standard_one _ _ _ _ _ C.normalized, mul_one]

theorem restrict (y : Ylat F L S) (x : DPoints F K) :
    (cocycle C hS hs y).val.val (E.incl x) =
      cocharacterEvalHom (extY ((D).ρ.norm y)) (x.val N) := by
  change cocharacterEvalHom _ (C.t (E.incl x)) * q y (p (E.proj (E.incl x))) = _
  rw [C.incl, E.proj_incl, map_one, standard_one _ _ _ _ _ C.normalized, mul_one]

variable [IsGalois L K]

/-- A basic class whose restriction is given at this level has a standard representative. -/
theorem surj [CharZero F] [IsSepClosure F K]
    (s : Gal(K/F) → E.carrier) (hs₁ : Continuous s) (hs₂ : ∀ σ, E.proj (s σ) = σ)
    (z : Z) (m : Ylat F K S)
    (hm : ∀ x : DPoints F K, z.val.val (E.incl x) = cocharacterEvalHom m (x.val N)) :
    ∃ y : Ylat F L S, BasicH1.mk E _ (cocycle C hS hs y) = BasicH1.mk E _ z := by
  have hf := fixed hS z m hm
  obtain ⟨c,hlc,hc⟩ := decompose C s hs₁ hs₂ z m hm
  obtain ⟨d,rfl⟩ := (cocharacterLattice.towerExtension_bijective F L K S hs).surjective m
  have hd : d ∈ (D).ρ.invariants := by
    intro g
    have hp : Function.Surjective p := AlgEquiv.restrictNormalHom_surjective K
    obtain ⟨σ,rfl⟩ := hp g
    apply (cocharacterLattice.towerExtension_bijective F L K S hs).injective
    rw [ext_act F L K S hs, hf]
  have hδ (σ τ : Gal(K/F)) : c σ * σ • c τ = c (σ * τ) *
      cocharacterEvalHom (extY d) (unitInclusion L K (C.a (p σ, p τ))).toMul := by
    obtain ⟨v,rfl⟩ := E.surjective_proj σ
    obtain ⟨w,rfl⟩ := E.surjective_proj τ
    apply (multiply_iff C _ hf c v w).mp
    rw [← hc, ← hc, ← hc]
    exact z.val.property v w
  obtain ⟨y,b,hy,hb⟩ := section_surj F L K S hs hS C.a C.tate C.normalized ⟨d,hd⟩ c hlc hδ
  change (D).ρ.norm y = d at hy
  refine ⟨y, Quotient.sound ⟨b, fun w => ?_⟩⟩
  change z.val.val w = b⁻¹ *
    (cocharacterEvalHom (extY ((D).ρ.norm y)) (C.t w) * q y (p (E.proj w))) * E.proj w • b
  rw [hy, hc, hb]
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_left_comm _ _ _))

private theorem relation {G : Type u} [CommGroup G] (u x y b t : G) :
    u * x = b⁻¹ * (u * y) * t ↔ x / y = b⁻¹ * t := by
  rw [div_eq_iff_eq_mul, mul_left_comm (b⁻¹), mul_assoc u, mul_left_cancel_iff, mul_right_comm]

omit [IsGalois L K] in
include C hS hs in
private theorem cohomologous (y y' : Ylat F L S) (h : (D).ρ.norm y = (D).ρ.norm y')
    (w : E.carrier) (b : B) :
    (cocycle C hS hs y).val.val w =
        b⁻¹ * (cocycle C hS hs y').val.val w * w • b ↔
      q (y - y') (p (E.proj w)) = b⁻¹ * E.proj w • b := by
  change cocharacterEvalHom (extY ((D).ρ.norm y)) (C.t w) * q y (p (E.proj w)) =
    b⁻¹ * (cocharacterEvalHom (extY ((D).ρ.norm y')) (C.t w) * q y' (p (E.proj w))) *
      E.proj w • b ↔ _
  rw [h, standard_sub, relation]

/-- Two representatives give the same class precisely when the finite
coinvariant of their difference is zero. -/
theorem eq_iff [CharZero F] [IsSepClosure F K] (y y' : Ylat F L S) :
    BasicH1.mk E _ (cocycle C hS hs y) = BasicH1.mk E _ (cocycle C hS hs y') ↔
      Representation.Coinvariants.mk (integralAction D) (y - y') = 0 := by
  rw [← principal_iff F L K S hs hS C.a C.tate, map_sub, sub_eq_zero]
  constructor
  · intro he
    have hn : (D).ρ.norm y = (D).ρ.norm y' := by
      apply (cocharacterLattice.towerExtension_bijective F L K S hs).injective
      apply dPoints_eval_ext hS N
      intro x
      rw [← restrict C hS hs, ← restrict C hS hs]
      exact basic_restrict_eq he x
    obtain ⟨b,hb⟩ := Quotient.exact he.symm
    refine ⟨hn, b, fun σ => ?_⟩
    obtain ⟨w,rfl⟩ := E.surjective_proj σ
    exact (cohomologous C hS hs y y' hn w b).mp (hb w)
  · rintro ⟨hn,b,hb⟩
    symm
    exact Quotient.sound ⟨b, fun w => (cohomologous C hS hs y y' hn w b).mpr (hb _)⟩

end KottwitzLevel
end Langlands.Endoscopy.Rigid
