import Langlands.Endoscopy.Weighted.ContinuousPointLift

/-! # The continuous pairing on extendible torus cochains -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open _root_.CategoryTheory Principal groupCohomology BrauerComparison ClassFieldTheory.Local
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

section Addition
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
local notation "Γ" => Gal(Ω/F)
local notation "Z₀" => IntegerScalars
local notation "D" => TopRep.homogeneousCochains (discreteUnitsRepresentation F Ω)

private theorem cycles_class {a : Γ × Γ → Ωˣ} (ha : IsLocallyConstant a) (ca : IsMulCocycle₂ a) :
    ∃ y : (D).cycles 2, ((D).iCycles 2).hom y = unitTwo ha ∧
      ((D).homologyπ 2).hom y = galoisClass ha ca := by
  have h : ∃ y : (D).cycles 2, ((D).iCycles 2).hom y = unitTwo ha := by
    let f := unitTwo ha
    let t : TopModuleCat.of Z₀ Z₀ ⟶ (D).X 2 :=
      TopModuleCat.ofHom (ContinuousLinearMap.toSpanSingleton Z₀ f)
    have ht : t ≫ (D).d 2 3 = 0 := by
      apply ConcreteCategory.hom_ext
      intro r
      change ((D).d 2 3).hom (r • unitTwo ha) = 0
      rw [map_smul, unitTwo_cycle ha ca, smul_zero]
    refine ⟨((D).liftCycles t 3 (by simp) ht).hom 1, ?_⟩
    exact (ConcreteCategory.congr_hom ((D).liftCycles_i t 3 (by simp) ht) (1 : Z₀)).trans
      (one_smul IntegerScalars.{0} f)
  exact ⟨h.choose,h.choose_spec,rfl⟩

theorem galoisClass_mul {a b c : Γ × Γ → Ωˣ} (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (hc : IsLocallyConstant c) (ca : IsMulCocycle₂ a) (cb : IsMulCocycle₂ b) (cc : IsMulCocycle₂ c)
    (h : c = a * b) : galoisClass hc cc = galoisClass ha ca + galoisClass hb cb := by
  obtain ⟨x,hx,ex⟩ := cycles_class ha ca
  obtain ⟨y,hy,ey⟩ := cycles_class hb cb
  obtain ⟨z,hz,ez⟩ := cycles_class hc cc
  have he : z = x + y := by
    apply (ModuleCat.mono_iff_injective
      ((forget₂ (TopModuleCat Z₀) (ModuleCat Z₀)).map ((D).iCycles 2))).mp inferInstance
    change ((D).iCycles 2).hom z = ((D).iCycles 2).hom (x + y)
    rw [map_add,hx,hy,hz]
    apply Subtype.ext
    ext r s t
    change Additive.ofMul (r • c (r⁻¹ * s,s⁻¹ * t)) =
      Additive.ofMul (r • a (r⁻¹ * s,s⁻¹ * t)) + Additive.ofMul (r • b (r⁻¹ * s,s⁻¹ * t))
    rw [h,Pi.mul_apply,smul_mul']
    rfl
  rw [← ez,he,map_add,ex,ey]

variable {W : Type} [Group W] [MulDistribMulAction W Ωˣ] {π : W →* Gal(Ω/F)}
  (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)

theorem ExtendsLocally.unitClass_mul {a b c : W × W → Ωˣ}
    (u : ExtendsLocally (Prod.map π π) a) (v : ExtendsLocally (Prod.map π π) b)
    (w : ExtendsLocally (Prod.map π π) c)
    (ca : IsMulCocycle₂ a) (cb : IsMulCocycle₂ b) (cc : IsMulCocycle₂ c) (h : c = a * b) :
    w.unitClass hd ha cc = u.unitClass hd ha ca + v.unitClass hd ha cb := by
  apply galoisClass_mul
  let : TopologicalSpace Ωˣ := ⊥
  let : DiscreteTopology Ωˣ := ⟨rfl⟩
  apply (hd.prodMap hd).equalizer w.lc.continuous (u.lc.comp₂ v.lc (· * ·)).continuous
  funext p
  exact (w.restrict p).trans ((congrFun h p).trans (congrArg₂ (· * ·) (u.restrict p)
    (v.restrict p)).symm)

variable {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex W U V} {L : TorusComplex W A B}
  {Y : TorusComplex W R S} {p : L.Map Y} {x y : (W → U) × V} {z w : (W → R) × S}
  (E : TorusLogCup X p Ωˣ) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)

namespace LocalLogs

theorem mul_left (hx : X.IsCycle x) (hy : X.IsCycle y) (h : X.IsCycle (x * y)) (hz : Y.IsCycle z)
    (a : LocalLogs π X p x z) (b : LocalLogs π X p y z) (c : LocalLogs π X p (x * y) z) :
    c.value h hz E h₀ h₁ hd ha = a.value hx hz E h₀ h₁ hd ha + b.value hy hz E h₀ h₁ hd ha := by
  apply ExtendsLocally.unitClass_mul
  exact (E.boundary (TorusLogCup.lift h₀ h₁ z) hz).cup_mul x y

theorem mul_right (hx : X.IsCycle x) (hz : Y.IsCycle z) (hw : Y.IsCycle w) (h : Y.IsCycle (z * w))
    (a : LocalLogs π X p x z) (b : LocalLogs π X p x w) (c : LocalLogs π X p x (z * w)) :
    c.value hx h E h₀ h₁ hd ha = a.value hx hz E h₀ h₁ hd ha + b.value hx hw E h₀ h₁ hd ha := by
  let t := TorusLogCup.lift h₀ h₁ z
  let u := TorusLogCup.lift h₀ h₁ w
  have ht : ExtendsLocally π (t.mul u).l :=
    (a.logarithm h₀ h₁).comp₂ (b.logarithm h₀ h₁) (· * ·)
  have hk := (a.square hx hz h₀ h₁ E).comp₂ (b.square hx hw h₀ h₁ E) (· * ·)
  have eq := E.cup_mul t hz u hw h x
  have hcycle := (E.boundary (t.mul u) h).cup_cycle hx
  rw [eq] at hcycle
  rw [← c.of_log hd ha hx h E h₀ h₁ (t.mul u) ht hk hcycle eq]
  exact ExtendsLocally.unitClass_mul hd ha _ _ _ _ _ _ rfl

end LocalLogs
end Addition

section Pairing
variable {W F Ω : Type} [Group W] [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
  [MulDistribMulAction W Ωˣ] {π : W →* Gal(Ω/F)}
  (hd : DenseRange π) (ha : ∀ w (m : Ωˣ), π w • m = w • m)
  {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex W U V} {L : TorusComplex W A B}
  {Y : TorusComplex W R S} {p : L.Map Y}
  (E : TorusLogCup X p Ωˣ) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
  (φ : continuousUnitCohomology F Ω 2 →+ Additive ℂˣ)

/-- Impose local extendibility in addition to the original regularity test. -/
def extendible (π : W →* Gal(Ω/F)) (X : TorusComplex W U V) : TorusComplex W U V :=
  { X with regular := fun f => X.regular f ∧ ExtendsLocally π f }

def extendibleMap (π : W →* Gal(Ω/F)) {X' : TorusComplex W R S} (g : X.Map X') :
    (extendible π X).Map (extendible π X') where
  f₀ := g.f₀
  f₁ := g.f₁
  eq₀ := g.eq₀
  eq₁ := g.eq₁
  comm := g.comm
  regular f h := ⟨g.regular f h.1,h.2.comp g.f₀⟩

omit [Algebra.IsIntegral F Ω] [MulDistribMulAction W Ωˣ] in
theorem cycle_of_extendible {x : (W → U) × V} (h : (extendible π X).IsCycle x) :
    X.IsCycle x := ⟨h.1.1,h.2⟩

namespace LocalLogs
variable (d : LocalLogs π X p 1 1) {x : (W → U) × V} {z : (W → R) × S}

omit [Algebra.IsIntegral F Ω] [MulDistribMulAction W Ωˣ] in
include d in
theorem at_cycles (hx : (extendible π X).IsCycle x) (hz : (extendible π Y).IsCycle z) :
    LocalLogs π X p x z :=
  ⟨hx.1.2,hz.1.2,d.geo₀,d.geo₁,d.dual₀,d.log₀,d.log₁⟩

open Classical in
def pair (x : (W → U) × V) (z : (W → R) × S) : ℂˣ :=
  if h : (extendible π X).IsCycle x ∧ (extendible π Y).IsCycle z then
    (φ ((d.at_cycles h.1 h.2).value (cycle_of_extendible h.1) (cycle_of_extendible h.2)
      E h₀ h₁ hd ha)).toMul
  else 1

theorem pair_eq (hx : (extendible π X).IsCycle x) (hz : (extendible π Y).IsCycle z) :
    d.pair hd ha E h₀ h₁ φ x z = (φ ((d.at_cycles hx hz).value (cycle_of_extendible hx)
      (cycle_of_extendible hz) E h₀ h₁ hd ha)).toMul := by
  rw [pair,dite_eq_left (And.intro hx hz)]

/-- A pairing on the two subcomplexes computed in continuous Galois
cohomology even when the initial complexes are defined over the Weil group. -/
def pairing : (extendible π X).Pairing (extendible π Y) where
  pair := d.pair hd ha E h₀ h₁ φ
  mul_left x y z hx hy h hz := by
    rw [d.pair_eq hd ha E h₀ h₁ φ h hz,d.pair_eq hd ha E h₀ h₁ φ hx hz,
      d.pair_eq hd ha E h₀ h₁ φ hy hz,
      mul_left hd ha E h₀ h₁ (cycle_of_extendible hx) (cycle_of_extendible hy)
        (cycle_of_extendible h) (cycle_of_extendible hz) (d.at_cycles hx hz)
        (d.at_cycles hy hz) (d.at_cycles h hz),map_add,toMul_add]
  mul_right x z w hx hz hw h := by
    rw [d.pair_eq hd ha E h₀ h₁ φ hx h,d.pair_eq hd ha E h₀ h₁ φ hx hz,
      d.pair_eq hd ha E h₀ h₁ φ hx hw,
      mul_right hd ha E h₀ h₁ (cycle_of_extendible hx) (cycle_of_extendible hz)
        (cycle_of_extendible hw) (cycle_of_extendible h) (d.at_cycles hx hz)
        (d.at_cycles hx hw) (d.at_cycles hx h),map_add,toMul_add]
  change_left x z a hx hz h := by
    rw [d.pair_eq hd ha E h₀ h₁ φ h hz,d.pair_eq hd ha E h₀ h₁ φ hx hz]
    exact congrArg (fun c => (φ c).toMul)
      ((d.at_cycles hx hz).geometric_boundary hd ha (cycle_of_extendible hx)
        (cycle_of_extendible hz) E h₀ h₁ a (cycle_of_extendible h) (d.at_cycles h hz))
  change_right x z a hx hz h := by
    rw [d.pair_eq hd ha E h₀ h₁ φ hx h,d.pair_eq hd ha E h₀ h₁ φ hx hz]
    exact congrArg (fun c => (φ c).toMul)
      ((d.at_cycles hx hz).dual_boundary hd ha (cycle_of_extendible hx)
        (cycle_of_extendible hz) E h₀ h₁ a (cycle_of_extendible h) (d.at_cycles hx h)).symm

variable {U' V' A' B' R' S' : Type*} [CommGroup U'] [CommGroup V'] [CommGroup A']
  [CommGroup B'] [CommGroup R'] [CommGroup S'] {X' : TorusComplex W U' V'}
  {L' : TorusComplex W A' B'} {Y' : TorusComplex W R' S'} {p' : L'.Map Y'}
  (E' : TorusLogCup X' p' Ωˣ) (h₀' : Function.Surjective p'.f₀) (h₁' : Function.Surjective p'.f₁)
  (d' : LocalLogs π X' p' 1 1) (g : X.Map X') (f : Y'.Map Y)

theorem natural (D : TorusLogCup.Adjoint E E' g f) :
    TorusComplex.Natural (extendibleMap π g) (extendibleMap π f) (d.pairing hd ha E h₀ h₁ φ)
      (d'.pairing hd ha E' h₀' h₁' φ) := by
  intro x w hx hw
  change d.pair hd ha E h₀ h₁ φ x ((extendibleMap π f).push w) =
    d'.pair hd ha E' h₀' h₁' φ ((extendibleMap π g).push x) w
  have hf := (extendibleMap π f).cycle hw
  have hg := (extendibleMap π g).cycle hx
  rw [d.pair_eq hd ha E h₀ h₁ φ hx hf,d'.pair_eq hd ha E' h₀' h₁' φ hg hw]
  exact congrArg (fun c => (φ c).toMul) (adjoint hd ha (cycle_of_extendible hx) E h₀ h₁
    E' h₀' h₁' g f D (cycle_of_extendible hw) (d.at_cycles hx hf) (d'.at_cycles hg hw))

end LocalLogs
end Pairing
end Langlands.Endoscopy.Weighted.WeylCup
