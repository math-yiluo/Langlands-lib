import Langlands.Endoscopy.Cover.CentralDefect
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.Tactic.Abel

/-! # Descent of the corrected defect and the comparison between lifts -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Multiplicative

namespace CentralDefect

universe u v

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {N : Type*} [AddCommGroup N] {Y : Type*} [AddCommGroup Y]
  {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ Y} {υ : Representation ℤ Γ M}
  {f : τ.IntertwiningMap ρ} {g : ρ.IntertwiningMap υ}

private theorem lift_exists (hf : Function.Injective f.toLinearMap) (p : HyperCocycle f) :
    ∃ l, IsAdjointLift p l := by
  let c := HyperCocycle.snd f p
  have h1 : c 1 = 1 := by
    have h := (HyperCocycle.isPair f p).2 1 1
    have hn : TwoCocycle.eval τ (adjointCocycle f (HyperCocycle.fst f p)) (1,1) = 1 :=
      (TwoCocycle.rep τ (adjointCocycle f (HyperCocycle.fst f p))).property.2.1 1
    rw [hn, one_mul] at h
    have he : dualAct τ 1 (c 1) = 1 := mul_left_cancel h
    apply MonoidHom.ext
    intro n
    have hn' := DFunLike.congr_fun he n
    change c 1 (ofAdd (τ (1 : Γ)⁻¹ n.toAdd)) = 1 at hn'
    rw [inv_one, map_one, Module.End.one_apply] at hn'
    exact hn'
  have hfm : Function.Injective f.toLinearMap.toAddMonoidHom.toMultiplicative :=
    ofAdd.injective.comp (hf.comp toAdd.injective)
  choose e he using fun a : DualPoints N => Topology.exists_complex_character_extension
    f.toLinearMap.toAddMonoidHom.toMultiplicative hfm a
  have hs (a) : adjointMap f (e a) = a := he a
  refine ⟨fun σ => e (c σ) * (e 1)⁻¹,
    (HyperCocycle.isPair f p).1.comp (fun a => e a * (e 1)⁻¹), ?_, ?_⟩
  · dsimp only
    rw [h1]
    exact mul_inv_cancel (e 1)
  · intro σ
    rw [map_mul, map_inv (adjointMap f), hs, hs]
    exact mul_inv_eq_iff_eq_mul.mpr (mul_one (c σ)).symm

omit [TopologicalSpace Γ] in

/-- Surjectivity on lattices makes pullback of complex characters injective. -/
theorem injective (hg : Function.Surjective g.toLinearMap) : Function.Injective (adjointMap g) := by
  intro a b hab
  apply MonoidHom.ext
  intro m
  obtain ⟨y,hy⟩ := hg m.toAdd
  have h := DFunLike.congr_fun hab (ofAdd y)
  change a (ofAdd (g.toLinearMap y)) = b (ofAdd (g.toLinearMap y)) at h
  rw [hy] at h
  exact h

omit [TopologicalSpace Γ] in
private theorem factor_exists (hg : Function.Surjective g.toLinearMap)
    (hex : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap)
    (a : DualPoints Y) (ha : adjointMap f a = 1) : ∃ d, adjointMap g d = a := by
  let π := g.toLinearMap.toAddMonoidHom.toMultiplicative
  have hπ : Function.Surjective π := by
    intro m
    obtain ⟨y,hy⟩ := hg m.toAdd
    exact ⟨ofAdd y, congrArg ofAdd hy⟩
  have hker : π.ker ≤ a.ker := by
    intro y hy
    have h : y.toAdd ∈ LinearMap.ker g.toLinearMap := congrArg toAdd (MonoidHom.mem_ker.mp hy)
    rw [hex] at h
    obtain ⟨n,hn⟩ := h
    have he := DFunLike.congr_fun ha (ofAdd n)
    change a (ofAdd (f.toLinearMap n)) = 1 at he
    rw [hn] at he
    exact he
  refine ⟨π.liftOfSurjective hπ ⟨a,hker⟩, MonoidHom.ext fun y => ?_⟩
  exact π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ) ⟨a,hker⟩ y

omit [TopologicalSpace Γ] in
private theorem descend {X : Type*} [TopologicalSpace X]
    (hg : Function.Surjective g.toLinearMap)
    (hex : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap)
    {a : X → DualPoints Y} (ha : IsLocallyConstant a) (h : ∀ x, adjointMap f (a x) = 1) :
    ∃ d : X → DualPoints M, IsLocallyConstant d ∧ ∀ x, adjointMap g (d x) = a x := by
  refine ⟨Function.invFun (adjointMap g) ∘ a, ha.comp _, fun x => ?_⟩
  exact Function.invFun_eq (factor_exists hg hex (a x) (h x))

omit [TopologicalSpace Γ] in
private theorem equivariant (f : τ.IntertwiningMap ρ) (s : Γ) (a : DualPoints Y) :
    adjointMap f (dualAct ρ s a) = dualAct τ s (adjointMap f a) := by
  apply MonoidHom.ext
  intro n
  change a (ofAdd (ρ s⁻¹ (f n.toAdd))) = a (ofAdd (f (τ s⁻¹ n.toAdd)))
  rw [f.isIntertwining]

private theorem central {p : HyperCocycle f} {l} (hl : IsAdjointLift p l) (s r : Γ) :
    adjointMap f (correctedFactor ρ (HyperCocycle.fst f p) l s r) = 1 := by
  have h := (HyperCocycle.isPair f p).2 s r
  rw [correctedFactor, map_mul, map_mul, map_inv (adjointMap f), map_mul, equivariant,
    hl.2.2, hl.2.2, hl.2.2, h, mul_comm (HyperCocycle.snd f p (s*r))]
  exact mul_inv_cancel _

private theorem locally_constant [IsTopologicalGroup Γ] (hρ : IsLocallyConstant ρ)
    (z : TwoCocycle ρ) {l : Γ → DualPoints Y} (hl : IsLocallyConstant l) :
    IsLocallyConstant fun x : Γ × Γ => correctedFactor ρ z l x.1 x.2 := by
  have hz : IsLocallyConstant (TwoCocycle.eval ρ z) := (TwoCocycle.rep ρ z).property.1
  have ha : IsLocallyConstant fun x : Γ × Γ => dualAct ρ x.1 (l x.2) :=
    (hρ.comp_continuous continuous_fst.inv).comp₂ (hl.comp_continuous continuous_snd)
      fun e a => a.comp e.toAddMonoidHom.toMultiplicative
  exact (hz.mul (hl.comp_continuous continuous_mul)).mul
    ((hl.comp_continuous continuous_fst).mul ha).inv

private theorem cocycle_aux {A : Type*} [CommGroup A] (a b c d x y z u v w : A)
    (h : a * b = c * d) :
    a * u * (x * y)⁻¹ * (b * w * (u * z)⁻¹) = c * v * (y * z)⁻¹ * (d * w * (x * v)⁻¹) := by
  rw [eq_mul_inv_of_mul_eq h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private theorem cocycle (z : TwoCocycle ρ) (l : Γ → DualPoints Y) (s r q : Γ) :
    correctedFactor ρ z l s r * correctedFactor ρ z l (s*r) q =
      dualAct ρ s (correctedFactor ρ z l r q) * correctedFactor ρ z l s (r*q) := by
  apply MonoidHom.ext
  intro m
  have h : dualAct ρ (s*r) (l q) m = dualAct ρ r (l q) (ofAdd (ρ s⁻¹ m.toAdd)) := by
    change l q (ofAdd (ρ (s*r)⁻¹ m.toAdd)) = l q (ofAdd (ρ r⁻¹ (ρ s⁻¹ m.toAdd)))
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  have he (a : DualPoints Y) : dualAct ρ s a m = a (ofAdd (ρ s⁻¹ m.toAdd)) := rfl
  simp only [correctedFactor, MonoidHom.mul_apply, MonoidHom.inv_apply, he, h, mul_assoc s r q]
  apply cocycle_aux
  exact (TwoCocycle.rep ρ z).property.2.2.2 s r q m.toAdd

private theorem unique_factor [IsTopologicalGroup Γ] (hρ : IsLocallyConstant ρ)
    (hg : Function.Surjective g.toLinearMap)
    (hex : LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap)
    (p : HyperCocycle f) (l) (hl : IsAdjointLift p l) : ∃! t, IsCentralFactor g p l t := by
  let z := HyperCocycle.fst f p
  obtain ⟨d,hd,he⟩ := descend hg hex (locally_constant hρ z hl.1) (fun x => central hl x.1 x.2)
  have eqn (s r : Γ) : adjointMap g (d (s,r)) = correctedFactor ρ z l s r := he (s,r)
  have hd' : d ∈ cocycleSubgroup υ := by
    refine ⟨hd, ?_, ?_, ?_⟩
    · intro s
      apply injective hg
      have hz : TwoCocycle.eval ρ z (1,s) = 1 := (TwoCocycle.rep ρ z).property.2.1 s
      have h : dualAct ρ 1 (l s) = l s := by
        apply MonoidHom.ext
        intro y
        change l s (ofAdd (ρ (1 : Γ)⁻¹ y.toAdd)) = l s y
        rw [inv_one, map_one, Module.End.one_apply]
        rfl
      rw [eqn, correctedFactor, hz, one_mul s, hl.2.1, h, map_one]
      exact mul_inv_cancel (1 * l s)
    · intro s
      apply injective hg
      have hz : TwoCocycle.eval ρ z (s,1) = 1 := (TwoCocycle.rep ρ z).property.2.2.1 s
      have h : dualAct ρ s 1 = 1 := rfl
      rw [eqn, correctedFactor, hz, mul_one s, hl.2.1, h, map_one, mul_comm (l s)]
      exact mul_inv_cancel (1 * l s)
    · intro s r q m
      have h : d (s,r) * d (s*r,q) = dualAct υ s (d (r,q)) * d (s,r*q) := by
        apply injective hg
        rw [map_mul, map_mul, equivariant, eqn, eqn, eqn, eqn]
        exact cocycle z l s r q
      exact DFunLike.congr_fun h (ofAdd m)
  refine ⟨(TwoCocycle.rep υ).symm ⟨d, hd'⟩, eqn, ?_⟩
  intro t ht
  apply (TwoCocycle.rep υ).injective
  apply Subtype.ext
  funext x
  exact injective hg ((ht x.1 x.2).trans (he x).symm)

private theorem change_aux {A : Type*} [CommGroup A] (a x y z u v w : A) :
    (z⁻¹ * w) * (a * z * (x * y)⁻¹) = a * w * (u * v)⁻¹ * (x⁻¹ * u * (y⁻¹ * v)) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private theorem transition {p : HyperCocycle f} {l k : Γ → DualPoints Y}
    (hg : Function.Surjective g.toLinearMap) (b : Γ → AnalyticDual υ) (hb : IsLocallyConstant b)
    (he : ∀ σ, adjointMap g (AnalyticDual.character υ (b σ)) = (l σ)⁻¹ * k σ)
    (t t' : TwoCocycle υ) (ht : IsCentralFactor g p l t) (ht' : IsCentralFactor g p k t')
    {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ) :
    CoveredLGroup.IsTransition q t t' (centralCochain q b hb) := by
  intro w v
  apply (AnalyticDual.character υ).injective
  apply injective hg
  change adjointMap g (AnalyticDual.character υ (b (q (w*v))) * TwoCocycle.eval υ t (q w,q v)) =
    adjointMap g (TwoCocycle.eval υ t' (q w,q v) *
      (AnalyticDual.character υ (b (q w)) * dualAct υ (q w) (AnalyticDual.character υ (b (q v)))))
  rw [map_mul q, map_mul, map_mul (adjointMap g), map_mul (adjointMap g), equivariant,
    he, he, he, ht, ht', correctedFactor, correctedFactor]
  have h : dualAct ρ (q w) ((l (q v))⁻¹ * k (q v)) =
      (dualAct ρ (q w) (l (q v)))⁻¹ * dualAct ρ (q w) (k (q v)) := rfl
  rw [h]
  exact change_aux (A := DualPoints Y) _ _ _ _ _ _ _

end CentralDefect

open CentralDefect

/-- Every lift gives a central two-cocycle, and the ratios of lifts give the
cochains comparing the resulting twists over every parameter source. -/
theorem centralDefect : CentralDefectStatement := by
  intro Γ M _ _ _ _ N _ Y _ τ ρ υ f g hρ hf hg hex p
  refine ⟨lift_exists hf p, unique_factor hρ hg hex p, ?_⟩
  intro l k hl hk
  have h (s : Γ) : adjointMap f ((l s)⁻¹ * k s) = 1 := by
    rw [map_mul, map_inv (adjointMap f), hl.2.2, hk.2.2]
    exact inv_mul_cancel _
  obtain ⟨d,hd,he⟩ := descend hg hex (hl.1.inv.mul hk.1) h
  let b := (AnalyticDual.character υ).symm ∘ d
  have hb : IsLocallyConstant b := hd.comp _
  have hb' (s) : adjointMap g (AnalyticDual.character υ (b s)) = (l s)⁻¹ * k s := he s
  refine ⟨b, ⟨hb, ?_, hb', fun t t' ht ht' _ _ _ q => transition hg b hb hb' t t' ht ht' q⟩, ?_⟩
  · apply (AnalyticDual.character υ).injective
    apply injective hg
    rw [hb', hl.2.1, hk.2.1, map_one, map_one]
    exact inv_mul_cancel (1 : DualPoints Y)
  · rintro a ⟨_, _, ha, _⟩
    funext s
    apply (AnalyticDual.character υ).injective
    exact injective hg ((ha s).trans (hb' s).symm)

end Langlands.Endoscopy.Cover
