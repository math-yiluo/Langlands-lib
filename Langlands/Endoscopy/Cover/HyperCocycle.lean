import Langlands.Endoscopy.Cover.PseudoFundamental
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The two-term hypercocycles and the larger kernel of Kaletha -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w r

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : Representation.IntertwiningMap τ ρ)

/-- Image of a cocycle in the second coefficient torus. -/
abbrev adjointCocycle := cocyclePull τ ρ f.toLinearMap f.isIntertwining

/-- The positive differential convention `∂c = z̄`. -/
def IsHyperPair (z : TwoCocycle ρ) (c : Γ → DualPoints N) : Prop :=
  IsLocallyConstant c ∧ ∀ σ δ, c σ * dualAct τ σ (c δ) =
    c (σ * δ) * TwoCocycle.eval τ (adjointCocycle f z) (σ,δ)

/-- Subgroup of pairs satisfying the hypercocycle equation. -/
def hyperPairs : Subgroup (TwoCocycle ρ × (Γ → DualPoints N)) where
  carrier := {p | IsHyperPair f p.1 p.2}
  one_mem' := ⟨IsLocallyConstant.one, fun _ _ => rfl⟩
  mul_mem' := by
    rintro ⟨z,c⟩ ⟨z',c'⟩ ⟨hc,he⟩ ⟨hc',he'⟩
    refine ⟨hc.mul hc', ?_⟩
    intro σ δ
    change c σ * c' σ * (dualAct τ σ (c δ) * dualAct τ σ (c' δ)) =
      c (σ * δ) * c' (σ * δ) * (TwoCocycle.eval τ (adjointCocycle f z) (σ,δ) *
        TwoCocycle.eval τ (adjointCocycle f z') (σ,δ))
    dsimp only at he he'
    apply MonoidHom.ext
    intro m
    have h := DFunLike.congr_fun (he σ δ) m
    have h' := DFunLike.congr_fun (he' σ δ) m
    simp only [MonoidHom.mul_apply] at h h' ⊢
    rw [mul_mul_mul_comm, h, h', mul_mul_mul_comm]
  inv_mem' := by
    rintro ⟨z,c⟩ ⟨hc,he⟩
    refine ⟨hc.inv, ?_⟩
    intro σ δ
    change (c σ)⁻¹ * (dualAct τ σ (c δ))⁻¹ =
      (c (σ * δ))⁻¹ * (TwoCocycle.eval τ (adjointCocycle f z) (σ,δ))⁻¹
    apply MonoidHom.ext
    intro m
    have h := DFunLike.congr_fun (he σ δ) m
    simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, ← mul_inv] at h ⊢
    exact congrArg Inv.inv h

/-- The full discrete group of pairs in Definition 2.1.9. -/
def HyperCocycle := ↥(hyperPairs f)
instance : CommGroup (HyperCocycle f) := inferInstanceAs (CommGroup (hyperPairs f))
instance : TopologicalSpace (HyperCocycle f) := ⊥
instance : DiscreteTopology (HyperCocycle f) := ⟨rfl⟩

namespace HyperCocycle

/-- The defining pair before equipping its group with the discrete topology. -/
def rep : HyperCocycle f ≃* hyperPairs f := MulEquiv.refl _

/-- Form a pair with prescribed first and second coordinates. -/
def mk (z : TwoCocycle ρ) (c : Γ → DualPoints N) (hc : IsLocallyConstant c)
    (he : ∀ σ δ, c σ * dualAct τ σ (c δ) =
      c (σ * δ) * TwoCocycle.eval τ (adjointCocycle f z) (σ,δ)) : HyperCocycle f :=
  (rep f).symm ⟨(z,c),hc,he⟩

/-- The two-cocycle of the first torus. -/
def fst : HyperCocycle f →ₜ* TwoCocycle ρ :=
  ⟨(MonoidHom.fst _ _).comp ((hyperPairs f).subtype.comp (rep f).toMonoidHom),
    continuous_of_discreteTopology⟩

/-- The cochain of the second torus. -/
def snd : HyperCocycle f →* (Γ → DualPoints N) :=
  (MonoidHom.snd _ _).comp ((hyperPairs f).subtype.comp (rep f).toMonoidHom)

/-- The defining equation and local constancy. -/
theorem isPair (p : HyperCocycle f) : IsHyperPair f (fst f p) (snd f p) := (rep f p).property

/-- Evaluation on both coordinates determines a hypercocycle. -/
theorem ext {p q : HyperCocycle f} (hz : fst f p = fst f q) (hc : snd f p = snd f q) :
    p = q := (rep f).injective (Subtype.ext (Prod.ext hz hc))

end HyperCocycle

/-- Principal cochains in the adjoint coordinate only. -/
def hyperBoundaries : Subgroup (HyperCocycle f) where
  carrier := {p | HyperCocycle.fst f p = 1 ∧ ∃ a : DualPoints N,
    ∀ σ, HyperCocycle.snd f p σ = a * dualAct τ σ a⁻¹}
  one_mem' := ⟨rfl, 1, fun _ => by
    apply MonoidHom.ext
    intro m
    simp [dualAct]⟩
  mul_mem' := by
    rintro p q ⟨hp,a,ha⟩ ⟨hq,b,hb⟩
    refine ⟨by rw [map_mul, hp, hq, one_mul], a * b, fun σ => ?_⟩
    rw [map_mul, Pi.mul_apply, ha, hb]
    apply MonoidHom.ext
    intro m
    simp only [dualAct, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
      mul_inv, mul_mul_mul_comm]
  inv_mem' := by
    rintro p ⟨hp,a,ha⟩
    refine ⟨by rw [map_inv, hp, inv_one], a⁻¹, fun σ => ?_⟩
    rw [map_inv, Pi.inv_apply, ha]
    apply MonoidHom.ext
    intro m
    simp only [dualAct, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv]

/-- The quotient used in §2.3, retaining the two-cocycle without quotienting it. -/
abbrev HyperClass := HyperCocycle f ⧸ hyperBoundaries f

instance : DiscreteTopology (HyperClass f) :=
  QuotientGroup.discreteTopology (isOpen_discrete _)

/-- Projection to the class of a pair. -/
def hyperClass : HyperCocycle f →ₜ* HyperClass f :=
  ⟨QuotientGroup.mk' (hyperBoundaries f), continuous_of_discreteTopology⟩

/-- The kernel of (2.1.2). -/
abbrev BarFundamental := PontryaginDual (HyperCocycle f)

/-- The character on the full kernel attached to a finite order pair. -/
def hyperCharacter {n : ℕ} (p : HyperCocycle f) (hp : p ^ n = 1) :
    BarFundamental f →ₜ* rootsOfUnity n ℂ where
  toFun κ := ⟨Circle.toUnits (κ p), (mem_rootsOfUnity _ _).mpr (by
    rw [← map_pow, ← map_pow, hp, map_one, map_one])⟩
  map_one' := Subtype.ext (map_one Circle.toUnits)
  map_mul' _ _ := Subtype.ext (map_mul Circle.toUnits _ _)
  continuous_toFun := by
    have he : Continuous (fun κ : BarFundamental f => κ p) := by
      change Continuous (fun κ : HyperCocycle f →ₜ* Circle => κ p)
      exact continuous_eval_const p
    have hu : Continuous Circle.toUnits := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    exact (hu.comp he).subtype_mk _

/-- Equality of first coordinates and a principal ratio of second coordinates. -/
def SameHyperClass (p q : HyperCocycle f) : Prop :=
  HyperCocycle.fst f p = HyperCocycle.fst f q ∧
    ∃ a : DualPoints N, ∀ σ, (HyperCocycle.snd f p σ)⁻¹ * HyperCocycle.snd f q σ =
      a * dualAct τ σ a⁻¹

variable {L : Type r} [AddCommGroup L] {υ : Representation ℤ Γ L}
  (g : Representation.IntertwiningMap ρ υ)

/-- The pair `(z,1)` obtained from a cocycle valued in the central subgroup.
On character modules `g` kills the image of `f`. -/
def centralPair (h : ∀ n, g (f n) = 0) : TwoCocycle υ →ₜ* HyperCocycle f where
  toFun z := HyperCocycle.mk f (cocyclePull ρ υ g.toLinearMap g.isIntertwining z)
    1 IsLocallyConstant.one (by
      intro σ δ
      apply MonoidHom.ext
      intro m
      change (1 : ℂˣ) * 1 = 1 * TwoCocycle.eval υ z (σ,δ) (.ofAdd (g (f m.toAdd)))
      rw [h, show Multiplicative.ofAdd (0 : L) = 1 from rfl, map_one])
  map_one' := HyperCocycle.ext f (map_one (cocyclePull ρ υ g.toLinearMap g.isIntertwining))
    rfl
  map_mul' a b := HyperCocycle.ext f (map_mul (cocyclePull ρ υ g.toLinearMap g.isIntertwining) a b)
    (one_mul (1 : Γ → DualPoints N)).symm
  continuous_toFun := continuous_of_discreteTopology

/-- Definition 2.1.9 and the comparison of kernels used at the start of §2.3. -/
def HyperCocycleStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap τ ρ),
    CompactSpace (BarFundamental f) ∧ T2Space (BarFundamental f) ∧
    IsTopologicalGroup (BarFundamental f) ∧
    (∀ p q : HyperCocycle f, hyperClass f p = hyperClass f q ↔ SameHyperClass f p q) ∧
    (∀ (n : ℕ) (p q : HyperCocycle f) (hp : p ^ n = 1) (hq : q ^ n = 1),
      SameHyperClass f p q →
      (hyperCharacter f p hp).comp (PontryaginDual.map (hyperClass f)) =
        (hyperCharacter f q hq).comp (PontryaginDual.map (hyperClass f))) ∧
    ∀ {L : Type r} [AddCommGroup L] {υ : Representation ℤ Γ L}
      (g : Representation.IntertwiningMap ρ υ) (h : ∀ n, g (f n) = 0),
      Function.Surjective g →
      Function.Injective (centralPair f g h) ∧
      Function.Surjective (PontryaginDual.map (centralPair f g h)) ∧
      (PontryaginDual.map (centralPair f g h)).comp (PontryaginDual.map (HyperCocycle.fst f)) =
        PontryaginDual.map (cocyclePull ρ υ g.toLinearMap g.isIntertwining)


end Langlands.Endoscopy.Cover
