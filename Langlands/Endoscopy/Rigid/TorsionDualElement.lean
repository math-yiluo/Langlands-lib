import Langlands.Endoscopy.Rigid.QuotientTorusDescent
import Langlands.Endoscopy.Rigid.TorusTorsionObject
import Langlands.Topology.ComplexCharacterExtension

/-! # A dual element on the torsion object of a common quotient torus

Let `X₁ = [Z₁ → S₁]`, `X₂ = [Z₂ → S₂]` be objects of Kaletha's category `𝒯` with quotients
`q_i : S_i → S̄_i`, and let `(f_i, f̄_i)` be morphisms into the object `X' = [V[N] → V]` with
quotient map multiplication by `N`. Given a homomorphism `ρ : V_K → S₁_K` over `K` that is a left
inverse of `f₁` and agrees with an isomorphism `φ : S₂_K → S₁_K` on `S₂`, and dual elements
`ṡ₁ ∈ [Ŝ̄₁]⁺`, `ṡ₂ ∈ [Ŝ̄₂]⁺` related by the descent `φ̄` of `φ`, the module constructs
`ṡ' ∈ [V̂]⁺` (for `X'`) with `ṡ_i = ṡ' ∘ (f̄_i)_*`, provided `ṡ₁ ∘ (q₁ ρ)_*` is trivial on the
elements `σ μ - μ`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [CharZero F] [IsSepClosure F K]

/-- If `q ≫ f̄ = f ≫ N` and `f_K ≫ ρ = q_K ≫ a`, then `f̄_K ≫ ρ = N • a`, for `q : S → S̄` the
quotient map of a valid object `X` of `𝒯`. -/
theorem baseChange_comp_eq_zsmul_of_comp {X : TorusObject F} (hX : X.IsValid K)
    {V Y : CommGroupScheme (Spec (CommRingCat.of F))} (hY : IsTorus Y.toGrp) (N : ℕ)
    (f : X.S ⟶ V) (fbar : X.Sbar ⟶ V) (hq : X.q ≫ fbar = f ≫ ((N : ℤ) • 𝟙 V))
    (ρ : baseChanged F K V ⟶ baseChanged F K Y) (a : baseChanged F K X.Sbar ⟶ baseChanged F K Y)
    (ha : (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ ρ =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map X.q ≫ a) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map fbar ≫ ρ = (N : ℤ) • a := by
  apply baseChange_cancel_of_surjective hX.isTorus hX.isTorus_bar hY X.q hX.surjective
  rw [← Category.assoc, ← Functor.map_comp, hq, Functor.map_comp,
    TorusSurjectionIsogenySection.baseChange_map_zsmul_id, Category.assoc,
    Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul, ha]

/-- **A dual element on the torsion object of a common quotient.** Let `X₁`, `X₂` be valid
objects of `𝒯` and `(f_i, f̄_i)` morphisms of tori `S_i → V`, `S̄_i → V` with
`q_i ≫ f̄_i = f_i ≫ N`. Let `ρ : V_K → S₁_K` and `φ̄ : S̄₂_K → S̄₁_K` satisfy `f₁_K ≫ ρ = 1` and
`f₂_K ≫ ρ ≫ q₁_K = q₂_K ≫ φ̄`, and let `ṡ₂ = ṡ₁ ∘ φ̄_*` on `Ȳ₂`. If `ṡ₁` is trivial on the classes
of `(σ μ - μ) ≫ ρ ≫ q₁_K` for all `σ` and cocharacters `μ` of `V_K`, there is `ṡ'` in `[V̂]⁺` for
the object `[V[N] → V]` with `ṡ_i = ṡ' ∘ (f̄_i)_*` and `ṡ'(N λ) = ṡ₁(λ ≫ ρ ≫ q₁_K)`. -/
theorem exists_torsionDualElement {X₁ X₂ : TorusObject F} (hX₁ : X₁.IsValid K)
    (hX₂ : X₂.IsValid K) {V : CommGroupScheme (Spec (CommRingCat.of F))} (N : ℕ) (hN : 0 < N)
    (f₁ : X₁.S ⟶ V) (fbar₁ : X₁.Sbar ⟶ V) (hq₁ : X₁.q ≫ fbar₁ = f₁ ≫ (torusTorsionObject V N).q)
    (f₂ : X₂.S ⟶ V) (fbar₂ : X₂.Sbar ⟶ V) (hq₂ : X₂.q ≫ fbar₂ = f₂ ≫ (torusTorsionObject V N).q)
    (ρ : baseChanged F K V ⟶ baseChanged F K X₁.S)
    (hρ₁ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map f₁ ≫ ρ = 𝟙 _)
    (φb : baseChanged F K X₂.Sbar ⟶ baseChanged F K X₁.Sbar)
    (hρ₂ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map f₂ ≫ ρ ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₂.q ≫ φb)
    (s₁ : TorusDualPlus (K := K) X₁) (s₂ : TorusDualPlus (K := K) X₂)
    (hs₂ : ∀ ν : Ylat F K X₂.Sbar, s₂ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₂.q ν)) =
      s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (ν ≫ φb))))
    (hgal : ∀ (σ : K ≃ₐ[F] K) (m : Ylat F K V),
      s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q
        ((LocalDuality.torusAction F K V σ m - m) ≫ ρ ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q))) = 1) :
    ∃ s' : TorusDualPlus (K := K) (torusTorsionObject V N),
      (∀ ν : Ylat F K X₁.Sbar, s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q ν)) =
        s' (Multiplicative.ofAdd
          (YbarPlus.mk (K := K) (torusTorsionObject V N).q (latticeMap fbar₁ ν)))) ∧
      (∀ ν : Ylat F K X₂.Sbar, s₂ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₂.q ν)) =
        s' (Multiplicative.ofAdd
          (YbarPlus.mk (K := K) (torusTorsionObject V N).q (latticeMap fbar₂ ν)))) ∧
      ∀ lam : Ylat F K V, s' (Multiplicative.ofAdd (YbarPlus.mk (K := K) (torusTorsionObject V N).q
          (latticeMap (torusTorsionObject V N).q lam))) =
        s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q
          (lam ≫ ρ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q))) := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  set q₁K := (CommGroupScheme.baseChange (algebraBaseMap F K)).map X₁.q with hq₁K
  -- an `N`-th root `χ` of `ṡ₁` on `Ȳ₁`
  let mk₁ : Multiplicative (Ylat F K X₁.Sbar) →* Multiplicative (YbarPlus (K := K) X₁.q) :=
    AddMonoidHom.toMultiplicative (Submodule.mkQ (augmentationImage (K := K) X₁.q)).toAddMonoidHom
  have hinj : Function.Injective
      (zpowGroupHom (N : ℤ) : Multiplicative (Ylat F K X₁.Sbar) →* _) := by
    intro a b h
    apply Multiplicative.toAdd.injective
    apply ylat_smul_injective (K := K) hX₁.isTorus_bar hN'
    exact congrArg Multiplicative.toAdd h
  obtain ⟨χ, hχ⟩ := Topology.exists_complex_character_extension _ hinj (s₁.comp mk₁)
  have hχN (y : Ylat F K X₁.Sbar) :
      χ (Multiplicative.ofAdd ((N : ℤ) • y)) =
        s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q y)) :=
    DFunLike.congr_fun hχ (Multiplicative.ofAdd y)
  -- the additive map `μ ↦ χ(μ ≫ ρ ≫ q₁_K)` on `X_*(V_K)`
  let t : Ylat F K V →+ Additive ℂˣ :=
    { toFun := fun m => Additive.ofMul (χ (Multiplicative.ofAdd (m ≫ ρ ≫ q₁K)))
      map_zero' := by
        change Additive.ofMul (χ (Multiplicative.ofAdd ((Preadditive.rightComp _ (ρ ≫ q₁K)) 0))) = 0
        rw [map_zero, ofAdd_zero, map_one, ofMul_one]
      map_add' := fun a b => by
        rw [Preadditive.add_comp, ofAdd_add, map_mul, ofMul_mul] }
  have ht (m : Ylat F K V) : t m = Additive.ofMul (χ (Multiplicative.ofAdd (m ≫ ρ ≫ q₁K))) :=
    rfl
  have hq' (y : Ylat F K V) : latticeMap (torusTorsionObject V N).q y = (N : ℤ) • y :=
    latticeMap_mul N y
  have hle : augmentationImage (K := K) (torusTorsionObject V N).q ≤
      LinearMap.ker t.toIntLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨σ, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hq', map_zsmul, ← smul_sub]
    change t _ = 0
    rw [ht, Preadditive.zsmul_comp, hχN]
    exact (congrArg Additive.ofMul (hgal σ y)).trans ofMul_one
  let L := (augmentationImage (K := K) (torusTorsionObject V N).q).liftQ t.toIntLinearMap hle
  let s' : TorusDualPlus (K := K) (torusTorsionObject V N) :=
    MonoidHom.mk' (fun y => Additive.toMul (L (Multiplicative.toAdd y))) (fun a b => by
      rw [toAdd_mul, map_add, toMul_add])
  have hs' (m : Ylat F K V) :
      s' (Multiplicative.ofAdd (YbarPlus.mk (K := K) (torusTorsionObject V N).q m)) =
        χ (Multiplicative.ofAdd (m ≫ ρ ≫ q₁K)) :=
    rfl
  refine ⟨s', fun ν => ?_, fun ν => ?_, fun lam => ?_⟩
  · rw [hs', latticeMap_apply, Category.assoc,
      baseChange_comp_eq_zsmul_of_comp hX₁ hX₁.isTorus_bar N f₁ fbar₁ hq₁ (ρ ≫ q₁K) (𝟙 _)
        (by rw [← Category.assoc, hρ₁, Category.id_comp, Category.comp_id]),
      Preadditive.comp_zsmul, Category.comp_id, hχN]
  · rw [hs', latticeMap_apply, Category.assoc,
      baseChange_comp_eq_zsmul_of_comp hX₂ hX₁.isTorus_bar N f₂ fbar₂ hq₂ (ρ ≫ q₁K) φb
        (by rw [hρ₂]),
      Preadditive.comp_zsmul, hχN, hs₂]
  · rw [hs', hq', Preadditive.zsmul_comp, hχN]

end Langlands.Endoscopy.Rigid
