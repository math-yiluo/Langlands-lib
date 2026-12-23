import Langlands.Endoscopy.Rigid.CanonicalExtension.Levels
import Langlands.Endoscopy.Rigid.LevelTopology

/-! # The crossed product extension of `Γ` by `u` attached to a continuous `2`-cocycle -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section UTopology

variable [IsGalois F K]

/-- The Galois action `Γ × u(K) → u(K)` is continuous. -/
theorem continuous_smul_U : Continuous fun p : (K ≃ₐ[F] K) × U F K => p.1 • p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  have hg : Continuous fun q : (K ≃ₐ[F] K) × LevelU i => q.1 • q.2 :=
    continuous_prod_of_discrete_right.2 fun y => (isLocallyConstant_smul i y).continuous
  have h2 : Continuous fun p : (K ≃ₐ[F] K) × U F K => (p.1, p.2.val i) :=
    continuous_fst.prodMk ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  refine (hg.comp h2).congr fun p => ?_
  exact (U.smul_val p.1 p.2 i).symm

end UTopology

section CrossedProduct

variable [IsGalois F K]
variable (F K)

/-- A continuous `2`-cocycle of `Γ` with values in `u(K)`, in the inhomogeneous convention
`σ ξ(τ, ρ) · ξ(σ, τρ) = ξ(σ, τ) · ξ(στ, ρ)`. -/
structure UCocycle where
  toFun : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K
  continuous_toFun : Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => toFun p.1 p.2
  cocycle : ∀ σ τ ρ, σ • toFun τ ρ * toFun σ (τ * ρ) = toFun σ τ * toFun (σ * τ) ρ

variable {F K}

namespace UCocycle

variable (ξ : UCocycle F K)

theorem one_left (τ : K ≃ₐ[F] K) : ξ.toFun 1 τ = ξ.toFun 1 1 := by
  have h := ξ.cocycle 1 1 τ
  simp only [one_smul, one_mul] at h
  exact mul_right_cancel h

theorem right_one (σ : K ≃ₐ[F] K) : ξ.toFun σ 1 = σ • ξ.toFun 1 1 := by
  have h := ξ.cocycle σ 1 1
  simp only [mul_one] at h
  exact (mul_right_cancel h).symm

end UCocycle

/-- The crossed product `u(K) ⋊_ξ Γ`: the set `u(K) × Γ` with the product topology and the
multiplication `(x, σ)(y, τ) = (x · σ(y) · ξ(σ, τ), στ)`. -/
def CrossedProduct (_ξ : UCocycle F K) : Type u := U F K × (K ≃ₐ[F] K)

namespace CrossedProduct

variable {ξ : UCocycle F K}

/-- The element `(x, σ)`. -/
def mk (x : U F K) (σ : K ≃ₐ[F] K) : CrossedProduct ξ := (x, σ)

/-- The `u(K)`-coordinate. -/
def u (w : CrossedProduct ξ) : U F K := Prod.fst (α := U F K) (β := K ≃ₐ[F] K) w

/-- The `Γ`-coordinate. -/
def g (w : CrossedProduct ξ) : K ≃ₐ[F] K := Prod.snd (α := U F K) (β := K ≃ₐ[F] K) w

theorem ext {a b : CrossedProduct ξ} (h₁ : a.u = b.u) (h₂ : a.g = b.g) : a = b :=
  Prod.ext h₁ h₂

instance : Mul (CrossedProduct ξ) :=
  ⟨fun a b => mk (a.u * a.g • b.u * ξ.toFun a.g b.g) (a.g * b.g)⟩

instance : One (CrossedProduct ξ) := ⟨mk (ξ.toFun 1 1)⁻¹ 1⟩

instance : Inv (CrossedProduct ξ) :=
  ⟨fun a => mk ((ξ.toFun 1 1)⁻¹ * (a.g⁻¹ • a.u)⁻¹ * (ξ.toFun a.g⁻¹ a.g)⁻¹) a.g⁻¹⟩

instance : Group (CrossedProduct ξ) := Group.ofLeftAxioms
  (fun a b c => by
    refine ext ?_ (mul_assoc a.g b.g c.g)
    show a.u * a.g • b.u * ξ.toFun a.g b.g * (a.g * b.g) • c.u * ξ.toFun (a.g * b.g) c.g =
      a.u * a.g • (b.u * b.g • c.u * ξ.toFun b.g c.g) * ξ.toFun a.g (b.g * c.g)
    calc a.u * a.g • b.u * ξ.toFun a.g b.g * (a.g * b.g) • c.u * ξ.toFun (a.g * b.g) c.g
        = a.u * a.g • b.u * a.g • b.g • c.u *
            (ξ.toFun a.g b.g * ξ.toFun (a.g * b.g) c.g) := by
          rw [mul_smul]; ac_rfl
      _ = a.u * a.g • b.u * a.g • b.g • c.u *
            (a.g • ξ.toFun b.g c.g * ξ.toFun a.g (b.g * c.g)) := by
          rw [← ξ.cocycle a.g b.g c.g]
      _ = a.u * a.g • (b.u * b.g • c.u * ξ.toFun b.g c.g) * ξ.toFun a.g (b.g * c.g) := by
          rw [smul_mul', smul_mul']; ac_rfl)
  (fun a => by
    refine ext ?_ (one_mul a.g)
    show (ξ.toFun 1 1)⁻¹ * (1 : K ≃ₐ[F] K) • a.u * ξ.toFun 1 a.g = a.u
    rw [one_smul, ξ.one_left a.g, mul_comm (ξ.toFun 1 1)⁻¹, inv_mul_cancel_right])
  (fun a => by
    refine ext ?_ (inv_mul_cancel a.g)
    show (ξ.toFun 1 1)⁻¹ * (a.g⁻¹ • a.u)⁻¹ * (ξ.toFun a.g⁻¹ a.g)⁻¹ * a.g⁻¹ • a.u *
      ξ.toFun a.g⁻¹ a.g = (ξ.toFun 1 1)⁻¹
    rw [mul_right_comm _ _ (a.g⁻¹ • a.u), inv_mul_cancel_right, inv_mul_cancel_right])

instance : TopologicalSpace (CrossedProduct ξ) :=
  inferInstanceAs (TopologicalSpace (U F K × (K ≃ₐ[F] K)))

instance : CompactSpace (CrossedProduct ξ) :=
  inferInstanceAs (CompactSpace (U F K × (K ≃ₐ[F] K)))

instance : T2Space (CrossedProduct ξ) := inferInstanceAs (T2Space (U F K × (K ≃ₐ[F] K)))

instance : TotallyDisconnectedSpace (CrossedProduct ξ) :=
  inferInstanceAs (TotallyDisconnectedSpace (U F K × (K ≃ₐ[F] K)))

theorem continuous_u : Continuous (u : CrossedProduct ξ → U F K) := continuous_fst

theorem continuous_g : Continuous (g : CrossedProduct ξ → K ≃ₐ[F] K) := continuous_snd

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → U F K} {h : X → K ≃ₐ[F] K}
    (hf : Continuous f) (hh : Continuous h) :
    Continuous fun x => (mk (f x) (h x) : CrossedProduct ξ) :=
  hf.prodMk hh

instance : IsTopologicalGroup (CrossedProduct ξ) where
  continuous_mul := by
    show Continuous fun p : CrossedProduct ξ × CrossedProduct ξ =>
      (mk (p.1.u * p.1.g • p.2.u * ξ.toFun p.1.g p.2.g) (p.1.g * p.2.g) : CrossedProduct ξ)
    have hu₁ := continuous_u.comp (continuous_fst (X := CrossedProduct ξ) (Y := CrossedProduct ξ))
    have hu₂ := continuous_u.comp (continuous_snd (X := CrossedProduct ξ) (Y := CrossedProduct ξ))
    have hg₁ := continuous_g.comp (continuous_fst (X := CrossedProduct ξ) (Y := CrossedProduct ξ))
    have hg₂ := continuous_g.comp (continuous_snd (X := CrossedProduct ξ) (Y := CrossedProduct ξ))
    exact continuous_mk ((hu₁.mul (continuous_smul_U.comp (hg₁.prodMk hu₂))).mul
      (ξ.continuous_toFun.comp (hg₁.prodMk hg₂))) (hg₁.mul hg₂)
  continuous_inv := by
    show Continuous fun a : CrossedProduct ξ =>
      (mk ((ξ.toFun 1 1)⁻¹ * (a.g⁻¹ • a.u)⁻¹ * (ξ.toFun a.g⁻¹ a.g)⁻¹) a.g⁻¹ : CrossedProduct ξ)
    exact continuous_mk ((continuous_const.mul
      (continuous_smul_U.comp (continuous_g.inv.prodMk continuous_u)).inv).mul
      (ξ.continuous_toFun.comp (continuous_g.inv.prodMk continuous_g)).inv) continuous_g.inv

/-- The inclusion `x ↦ (x ξ(1, 1)⁻¹, 1)` of `u(K)`. -/
def incl : U F K →* CrossedProduct ξ where
  toFun x := mk (x * (ξ.toFun 1 1)⁻¹) 1
  map_one' := ext (by
    show 1 * (ξ.toFun 1 1)⁻¹ = (ξ.toFun 1 1)⁻¹
    rw [one_mul]) rfl
  map_mul' x y := ext (by
    show x * y * (ξ.toFun 1 1)⁻¹ =
      x * (ξ.toFun 1 1)⁻¹ * (1 : K ≃ₐ[F] K) • (y * (ξ.toFun 1 1)⁻¹) * ξ.toFun 1 1
    rw [one_smul, mul_assoc (x * _) (y * _), mul_assoc y, inv_mul_cancel, mul_one,
      mul_right_comm]) (by
    show (1 : K ≃ₐ[F] K) = 1 * 1
    rw [one_mul])

/-- The projection `(x, σ) ↦ σ`. -/
def proj : CrossedProduct ξ →* (K ≃ₐ[F] K) where
  toFun := g
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The continuous section `σ ↦ (1, σ)`. -/
def sec (σ : K ≃ₐ[F] K) : CrossedProduct ξ := mk 1 σ

theorem continuous_sec : Continuous (sec : (K ≃ₐ[F] K) → CrossedProduct ξ) :=
  continuous_mk continuous_const continuous_id

theorem eq_incl_mul_sec (w : CrossedProduct ξ) : w = incl w.u * sec w.g := by
  refine ext ?_ ?_
  · show w.u = w.u * (ξ.toFun 1 1)⁻¹ * (1 : K ≃ₐ[F] K) • (1 : U F K) * ξ.toFun 1 w.g
    rw [smul_one, mul_one, ξ.one_left w.g, inv_mul_cancel_right]
  · show w.g = 1 * w.g
    rw [one_mul]

theorem sec_mul_incl (σ : K ≃ₐ[F] K) (x : U F K) :
    (sec σ : CrossedProduct ξ) * incl x = incl (σ • x) * sec σ := by
  refine ext ?_ ?_
  · show 1 * σ • (x * (ξ.toFun 1 1)⁻¹) * ξ.toFun σ 1 =
      σ • x * (ξ.toFun 1 1)⁻¹ * (1 : K ≃ₐ[F] K) • (1 : U F K) * ξ.toFun 1 σ
    rw [one_mul, smul_mul', smul_inv', ξ.right_one σ, inv_mul_cancel_right, smul_one, mul_one,
      ξ.one_left σ, inv_mul_cancel_right]
  · show σ * 1 = 1 * σ
    rw [mul_one, one_mul]

theorem sec_mul_sec (σ τ : K ≃ₐ[F] K) :
    (sec σ : CrossedProduct ξ) * sec τ = incl (ξ.toFun σ τ) * sec (σ * τ) := by
  refine ext ?_ ?_
  · show 1 * σ • (1 : U F K) * ξ.toFun σ τ =
      ξ.toFun σ τ * (ξ.toFun 1 1)⁻¹ * (1 : K ≃ₐ[F] K) • (1 : U F K) * ξ.toFun 1 (σ * τ)
    rw [smul_one, smul_one, one_mul, one_mul, mul_one, ξ.one_left (σ * τ), inv_mul_cancel_right]
  · show σ * τ = 1 * (σ * τ)
    rw [one_mul]

theorem conj_incl (w : CrossedProduct ξ) (x : U F K) :
    w * incl x * w⁻¹ = incl (proj w • x) := by
  calc w * incl x * w⁻¹ = incl w.u * sec w.g * incl x * (incl w.u * sec w.g)⁻¹ := by
        rw [← eq_incl_mul_sec w]
    _ = incl w.u * (sec w.g * incl x) * (sec w.g)⁻¹ * (incl w.u)⁻¹ := by group
    _ = incl w.u * (incl (w.g • x) * sec w.g) * (sec w.g)⁻¹ * (incl w.u)⁻¹ := by
        rw [sec_mul_incl]
    _ = incl (w.u * w.g • x * w.u⁻¹) := by
        rw [map_mul, map_mul, map_inv]
        group
    _ = incl (proj w • x) := by
        rw [mul_comm w.u, mul_inv_cancel_right]
        rfl

end CrossedProduct

open CrossedProduct in
/-- The extension `1 → u → u(K) ⋊_ξ Γ → Γ → 1` of the continuous `2`-cocycle `ξ`. -/
def UCocycle.toUExtension (ξ : UCocycle F K) : UExtension F K where
  carrier := CrossedProduct ξ
  incl := incl
  continuous_incl := continuous_mk (continuous_id.mul continuous_const) continuous_const
  injective_incl x y h := mul_right_cancel (congrArg u h)
  proj := proj
  continuous_proj := continuous_g
  surjective_proj σ := ⟨sec σ, rfl⟩
  range_incl := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hw
      refine ⟨w.u * ξ.toFun 1 1, ext ?_ ?_⟩
      · show w.u * ξ.toFun 1 1 * (ξ.toFun 1 1)⁻¹ = w.u
        rw [mul_inv_cancel_right]
      · exact (MonoidHom.mem_ker.1 hw).symm
  conj_incl := conj_incl

open CrossedProduct in
/-- A continuous `2`-cocycle with Kaletha's invariants at every finite level yields an extension
with the canonical class: the crossed product, with the section `σ ↦ (1, σ)` whose cocycle is
`ξ`. -/
theorem UCocycle.isCanonical_toUExtension
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers) (ξ : UCocycle F K)
    (h : ∀ (i : Level F K) (a : ℕ)
      (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      HasInvariant inv (fun σ τ => levelCharacter i a ha (levelProj i (ξ.toFun σ τ)))
        (-rationalClass ((a : ℚ) / (i.order : ℕ)))) :
    ξ.toUExtension.IsCanonical inv :=
  ⟨sec, ξ.toFun, continuous_sec, fun _ => rfl,
    fun σ τ => eq_mul_inv_of_mul_eq (sec_mul_sec σ τ).symm, h⟩

end CrossedProduct

end Langlands.Endoscopy.Rigid
