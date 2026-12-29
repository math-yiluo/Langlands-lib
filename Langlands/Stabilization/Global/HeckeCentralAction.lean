import Langlands.Stabilization.Global.HeckeConstituent
import Langlands.Stabilization.Global.HeckeTransferred

/-! # Central characters on the contributing adelic representations -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global.HeckeCentralAction
open Spectral HeckeSpectrum HeckeConstituent
universe v w
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : AdelicTwist F G} (π : AdelicOmegaRep.{0,v} T)

local notation "A" => AdelicGroupPoints F G
local notation "C" => Subgroup.center (AdelicGroupPoints F G)

theorem commute_integrated (z : C) (h : T.Test) (x : π.V) :
    π.rho z.val (π.integrated h x) = π.integrated h (π.rho z.val x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  change (l.comp (π.rho z.val)) ((π.integrals h).choose x) =
    l ((π.integrals h).choose (π.rho z.val x))
  rw [(π.integrals h).choose_spec.2, (π.integrals h).choose_spec.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e : π.rho z.val * π.rho y = π.rho y * π.rho z.val := by
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp z.property) y]
  change h.val y * l ((π.rho z.val * π.rho y) x) = h.val y * l ((π.rho y * π.rho z.val) x)
  rw [e]

theorem eigen (hπ : π.IsIrreducible) (z : C) :
    ∃ (c : ℂ) (x : π.core), x ≠ 0 ∧ π.rho z.val x = c • x.val := by
  have hsimple : IsSimpleModule T.TestAlgebra π.core := hπ.2
  have hnt : Nontrivial π.core := IsSimpleModule.nontrivial T.TestAlgebra π.core
  have hn : ∃ h : T.Test, (π.integrated h).toLinearMap.range ≠ ⊥ := by
    by_contra! he
    exact (Submodule.nontrivial_iff_ne_bot.mp hnt) (le_bot_iff.mp (iSup_le fun h => (he h).le))
  obtain ⟨h, hh⟩ := hn
  let S := (π.integrated h).toLinearMap.range
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hh
  have : FiniteDimensional ℂ S := (mem_finiteRankEnd_iff _).mp (π.integrals h).choose_spec.1
  have hs : ∀ x ∈ S, (π.rho z.val).toLinearMap x ∈ S := by
    rintro _ ⟨y, rfl⟩
    exact ⟨π.rho z.val y, (commute_integrated π z h y).symm⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((π.rho z.val).toLinearMap.restrict hs)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hs' : S ≤ π.core := le_iSup (fun k : T.Test => (π.integrated k).toLinearMap.range) h
  exact ⟨c, ⟨x.val, hs' x.property⟩, fun e => hx.2 (Subtype.ext (congrArg (fun u : π.core => u.val) e)),
    congrArg Subtype.val hx.apply_eq_smul⟩

theorem stable (z : C) (c : ℂ) (a : T.TestAlgebra) :
    ∀ x : π.core, π.rho z.val x = c • x.val →
      π.rho z.val (a • x : π.core) = c • (a • x : π.core).val := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro x hx
    rw [algebraMap_smul, Submodule.coe_smul_of_tower, map_smul, hx, smul_comm]
  | grade1 h =>
    intro x hx
    change π.rho z.val ((π.action (FreeAlgebra.ι ℂ h) x).val) =
      c • (π.action (FreeAlgebra.ι ℂ h) x).val
    simp only [AdelicOmegaRep.action, FreeAlgebra.lift_ι_apply]
    change π.rho z.val (π.integrated h x) = c • π.integrated h x
    rw [commute_integrated, hx, map_smul]
  | mul a b ha hb =>
    intro x hx
    rw [mul_smul]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [add_smul, Submodule.coe_add, map_add, ha x hx, hb x hx, smul_add]

theorem scalar (hπ : π.IsIrreducible) (z : C) :
    ∃ c : ℂ, ∀ x : π.V, π.rho z.val x = c • x := by
  obtain ⟨c, x, hx, he⟩ := eigen π hπ z
  have : IsSimpleModule T.TestAlgebra π.core := hπ.2
  have hall : Set.EqOn (π.rho z.val) (fun y => c • y) (π.core : Set π.V) := by
    intro y hy
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective T.TestAlgebra hx (⟨y, hy⟩ : π.core)
    change a • x = (⟨y, hy⟩ : π.core) at ha
    have ht := stable π z c a x he
    rw [ha] at ht
    exact ht
  exact ⟨c, fun y => hall.closure (π.rho z.val).continuous
    (continuous_const.smul continuous_id) (hπ.1 y)⟩

theorem vector (hπ : π.IsIrreducible) : ∃ x : π.core, x.val ≠ 0 := by
  have : IsSimpleModule T.TestAlgebra π.core := hπ.2
  have : Nontrivial π.core := IsSimpleModule.nontrivial T.TestAlgebra π.core
  obtain ⟨x, hx⟩ := exists_ne (0 : π.core)
  exact ⟨x, fun h => hx (Subtype.ext h)⟩

theorem character (hπ : π.IsIrreducible) :
    ∃! ζ : C →ₜ* ℂˣ, ∀ z : C, ∀ x : π.V, π.rho z.val x = (ζ z : ℂ) • x := by
  choose c hc using scalar π hπ
  obtain ⟨x, hx⟩ := vector π hπ
  have ho : c 1 = 1 := by
    apply smul_left_injective ℂ hx
    change c 1 • x.val = (1 : ℂ) • x.val
    rw [← hc, Subgroup.coe_one, map_one, one_smul]
    rfl
  have hm (z w : C) : c (z * w) = c z * c w := by
    apply smul_left_injective ℂ hx
    change c (z * w) • x.val = (c z * c w) • x.val
    rw [← hc, Subgroup.coe_mul, map_mul, mul_smul, ← hc, ← hc]
    rfl
  let a : C →* ℂˣ := {
    toFun := fun z => Units.mkOfMulEqOne (c z) (c z⁻¹) (by rw [← hm, mul_inv_cancel, ho])
    map_one' := Units.ext ho
    map_mul' := fun z w => Units.ext (hm z w) }
  have hn : ∃ l : StrongDual ℂ π.V, l x.val ≠ 0 := by
    by_contra! hh
    exact hx ((SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      fun l => (hh l).trans (map_zero l).symm)
  obtain ⟨l, hl⟩ := hn
  have hcont : Continuous c := by
    have he : c = fun z : C => l (π.rho z.val x.val) / l x.val := by
      funext z
      rw [hc, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hl]
    rw [he]
    exact (l.continuous.comp (π.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))).div_const _
  have ha : Continuous a := Units.continuous_iff.mpr ⟨hcont, hcont.comp continuous_inv⟩
  refine ⟨⟨a, ha⟩, hc, ?_⟩
  intro ζ hζ
  apply ContinuousMonoidHom.ext
  intro z
  exact Units.ext (smul_left_injective ℂ hx ((hζ z x).symm.trans (hc z x)))

local notation "act" => finitePlotSmoothRightAction F G
local notation "Forms" => FinitePlotSmoothRationalFunctions F G

variable {D : HeckeData F G} {O : AutomorphicModel D}

/-- In addition to the finite translations, intertwine the infinite part
of each rational central translation on the automorphic subquotient. -/
def Realized (O : AutomorphicModel D) : Prop :=
  ∃ Y Z, O.IsConstituent Y Z ∧ ∃ L : CoreMap π Y Z,
    ∀ z : C, z.val ∈ rationalSubgroup F G → ∀ f ∈ Y,
      let a := ofInfinite F G (infinite F G z.val)
      L.L (act a f) = π.rho a (L.L f)

omit [LocallyOfFiniteType G.X.hom] in
theorem translate (z : C) (hz : z.val ∈ rationalSubgroup F G) (f : Forms) : act z.val f = f := by
  obtain ⟨q, hq⟩ := hz
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f.val.val.val (x * z.val) = f.val.val.val x
  rw [Subgroup.mem_center_iff.mp z.property x, ← hq]
  exact f.val.val.property q x

theorem fixed (h : Realized π O) (z : C) (hz : z.val ∈ rationalSubgroup F G)
    (x : π.core) : π.rho z.val x = x.val := by
  obtain ⟨Y, Z, hy, L, he⟩ := h
  obtain ⟨f, hf, e⟩ := L.image x.property
  let a := ofInfinite F G (infinite F G z.val)
  let b := ofFinite F G (finite F G z.val)
  have hab : a * b = z.val := by
    rw [show a = pair F G (infinite F G z.val) 1 from rfl,
      show b = pair F G 1 (finite F G z.val) from rfl,
      pair_mul, mul_one, one_mul, pair_projections]
  have hb : infinite F G b = 1 := infinite_ofFinite F G _
  have hbf := HeckeConstituent.stable hy hb hf
  calc
    _ = π.rho a (π.rho b (L.L f)) := by
      change π.rho z.val x.val = (π.rho a * π.rho b) (L.L f)
      rw [← map_mul, hab, e]
    _ = L.L (act a (act b f)) := by rw [← L.equivariant b hb f hf]; exact (he z hz _ hbf).symm
    _ = x.val := by
      change L.L ((act a * act b) f) = x.val
      rw [← map_mul, hab, translate z hz, e]

theorem central (hπ : π.IsIrreducible) (h : Realized π O) :
    ∃ ζ : C →ₜ* ℂˣ, (∀ z : C, z.val ∈ rationalSubgroup F G → ζ z = 1) ∧
      ∀ z : C, ∀ x : π.V, π.rho z.val x = (ζ z : ℂ) • x := by
  obtain ⟨ζ, hζ, _⟩ := character π hπ
  obtain ⟨x, hx⟩ := vector π hπ
  refine ⟨ζ, fun z hz => Units.ext (smul_left_injective ℂ hx ?_), hζ⟩
  change (ζ z : ℂ) • x.val = ((1 : ℂˣ) : ℂ) • x.val
  rw [← hζ, fixed π h z hz x, Units.val_one, one_smul]

end Langlands.Stabilization.Global.HeckeCentralAction

namespace Langlands.Stabilization.Global
open Spectral Spectral.AdelicTwist.Stability HeckeCentralAction HeckeSpectrum
universe v w

/-- The full centre acts by a unique continuous character. Automorphic
realization with the infinite translations supplies the descent needed
on all nonzero constituents of the pair comparison. -/
def HeckeCentralActionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (d : I → ℂ) (O : AutomorphicModel X.D),
    (∀ i, ∃! ζ : Subgroup.center (AdelicGroupPoints F X.G) →ₜ* ℂˣ,
      ∀ z : Subgroup.center (AdelicGroupPoints F X.G), ∀ x : (S.rep i).V,
        (S.rep i).rho z.val x = (ζ z : ℂ) • x) ∧
    (ram ⊆ X.V → (∀ j, (B.source j).rows.U = X.U) →
      (∀ i, d i ≠ 0 → Realized (S.rep i) O) →
      HeckeTransferred.Alignment X B d ∧
        ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i))

end Langlands.Stabilization.Global
