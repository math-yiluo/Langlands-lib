import Langlands.Endoscopy.Rigid.CohomologyStatement

/-! # Exactness of (3.5) at `Hom(u, Z)^Γ` (Kaletha 2016, Lemma 3.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy

universe u v

namespace Transgression

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- Each finite level `u_{E/F,n}(K)` is finite: `R_{E/F}[n](K)` consists of maps from the finite
group `Γ_{E/F}` to the finite group `μ_n(K)`. -/
theorem levelU_finite (i : Level F K) : Finite (LevelU i) := by
  let f : levelR i → (i.Quot → rootsOfUnity (i.order : ℕ) K) :=
    fun a τ => ⟨a.val τ, a.property τ⟩
  have : Finite (levelR i) := Finite.of_injective f fun a b h =>
    Subtype.ext (funext fun τ => congrArg Subtype.val (congrFun h τ))
  exact Finite.of_surjective (QuotientGroup.mk : levelR i → LevelU i) QuotientGroup.mk_surjective

/-- `u(K)` is compact: it is a closed subset of the product of the finite discrete levels. -/
theorem compactSpace_U : CompactSpace (U F K) := by
  have (i : Level F K) : Finite (LevelU i) := levelU_finite i
  have hc : IsClosed (uSubgroup F K : Set (∀ i : Level F K, LevelU i)) := by
    change IsClosed {x : ∀ i : Level F K, LevelU i | ∀ i j (h : i ≤ j), transitionU h (x j) = x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- The projection `u → u_{E/F,n}` is continuous. -/
theorem continuous_levelProj (i : Level F K) : Continuous (levelProj (F := F) (K := K) i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- An algebraic homomorphism on `u` is locally constant. -/
theorem IsAlgebraicHom.isLocallyConstant {A : Type v} [Group A] {φ : U F K →* A}
    (hφ : IsAlgebraicHom φ) : IsLocallyConstant φ := by
  obtain ⟨i, ψ, rfl⟩ := hφ
  exact ((IsLocallyConstant.iff_continuous _).mpr (continuous_levelProj i)).comp ψ

variable (W : UExtension F K)

/-- The inclusion `u → W` is a closed embedding, since `u` is compact and `W` is Hausdorff. -/
theorem isClosedEmbedding_incl : Topology.IsClosedEmbedding W.incl := by
  have := compactSpace_U (F := F) (K := K)
  exact W.continuous_incl.isClosedEmbedding W.injective_incl

variable {s : (K ≃ₐ[F] K) → W.carrier}

/-- For a section `s` of `W → Γ`, the element `w · s(σ)⁻¹`, with `σ` the image of `w`, lies in
the image of `u`. -/
theorem mul_inv_section_mem (hproj : ∀ σ, W.proj (s σ) = σ) (w : W.carrier) :
    w * (s (W.proj w))⁻¹ ∈ W.incl.range := by
  rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hproj, mul_inv_cancel]

/-- The `u`-coordinate of `w = x · s(σ)` in `W ≅ u × Γ`. -/
def coord (hproj : ∀ σ, W.proj (s σ) = σ) (w : W.carrier) : U F K :=
  Classical.choose (mul_inv_section_mem W hproj w)

/-- `w = coord(w) · s(σ)`, with `σ` the image of `w` in `Γ`. -/
theorem incl_coord (hproj : ∀ σ, W.proj (s σ) = σ) (w : W.carrier) :
    W.incl (coord W hproj w) = w * (s (W.proj w))⁻¹ :=
  Classical.choose_spec (mul_inv_section_mem W hproj w)

/-- The `u`-coordinate is continuous for a continuous section `s`: `W ≅ u × Γ` topologically. -/
theorem continuous_coord (hs : Continuous s) (hproj : ∀ σ, W.proj (s σ) = σ) :
    Continuous (coord W hproj) := by
  rw [(isClosedEmbedding_incl W).isInducing.continuous_iff]
  have : W.incl ∘ coord W hproj = fun w => w * (s (W.proj w))⁻¹ :=
    funext (incl_coord W hproj)
  rw [this]
  exact continuous_id.mul (hs.comp W.continuous_proj).inv

variable {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}

/-- The coordinate of a product: `x s(σ) · y s(τ) = (x · σ(y) · ξ(σ, τ)) s(στ)`. -/
theorem coord_mul (hproj : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (v w : W.carrier) :
    coord W hproj (v * w) =
      coord W hproj v * W.proj v • coord W hproj w * ξ (W.proj v) (W.proj w) := by
  apply W.injective_incl
  have hc := W.conj_incl (s (W.proj v)) (coord W hproj w)
  rw [hproj] at hc
  rw [map_mul, map_mul, ← hc]
  simp only [incl_coord, hξ, map_mul]
  group

/-- The coordinate of an element of `u`: `x = (x · ξ(1, 1)⁻¹) s(1)`. -/
theorem coord_incl (hproj : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (x : U F K) :
    coord W hproj (W.incl x) = x * (ξ 1 1)⁻¹ := by
  apply W.injective_incl
  rw [incl_coord, W.proj_incl, map_mul, map_inv, hξ, mul_one, mul_inv_cancel_right]

end Transgression

open Transgression in
/-- Kaletha 2016, Lemma 3.3: for commutative `G`, an invariant algebraic `φ : u → Z` is the
restriction of a class of `H¹(u → W, Z → G)` exactly when `φ ∘ ξ_s` is a coboundary in `G`. -/
theorem transgression : TransgressionStatement.{u, v} := by
  intro F K _ _ _ _ W s ξ hs hproj hξ G _ _ _ Z hZσ φ
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h z =>
      refine ⟨fun σ => z.val.val (s σ), z.property.1.comp_continuous hs, fun σ τ => ?_⟩
      change z.val.val (W.incl (ξ σ τ)) =
        σ • z.val.val (s τ) * (z.val.val (s (σ * τ)))⁻¹ * z.val.val (s σ)
      have h1 : W.incl (ξ σ τ) * s (σ * τ) = s σ * s τ := by
        rw [hξ, inv_mul_cancel_right]
      have h2 := congrArg z.val.val h1
      rw [z.val.property, z.val.property, W.smul_def, W.smul_def, W.proj_incl, one_smul,
        hproj] at h2
      rw [mul_right_comm, eq_mul_inv_iff_mul_eq, h2, mul_comm]
  · rintro ⟨b, hb, hcob⟩
    replace hcob : ∀ σ τ, φ.val (ξ σ τ) = σ • b τ * (b (σ * τ))⁻¹ * b σ := hcob
    let zf : W.carrier → G := fun w => φ.val (coord W hproj w) * b (W.proj w)
    have hξb : ∀ σ τ, φ.val (ξ σ τ) * b (σ * τ) = b σ * σ • b τ := by
      intro σ τ
      rw [hcob, mul_right_comm (σ • b τ * (b (σ * τ))⁻¹), inv_mul_cancel_right, mul_comm]
    have hcocycle : ∀ v w : W.carrier, zf (v * w) = zf v * v • zf w := by
      intro v w
      change φ.val (coord W hproj (v * w)) * b (W.proj (v * w)) =
        φ.val (coord W hproj v) * b (W.proj v) *
          W.proj v • (φ.val (coord W hproj w) * b (W.proj w))
      rw [coord_mul W hproj hξ, map_mul, map_mul, φ.property.2.2, map_mul, mul_assoc, hξb,
        smul_mul', mul_mul_mul_comm]
    have hrestr : ∀ x : U F K, zf (W.incl x) = φ.val x := by
      intro x
      have h11 := hcob 1 1
      rw [one_smul, mul_one, inv_mul_cancel_right] at h11
      change φ.val (coord W hproj (W.incl x)) * b (W.proj (W.incl x)) = φ.val x
      rw [coord_incl W hproj hξ, W.proj_incl, map_mul, map_inv, h11, inv_mul_cancel_right]
    have hlc : IsLocallyConstant zf :=
      ((IsAlgebraicHom.isLocallyConstant φ.property.1).comp_continuous
        (continuous_coord W hs hproj)).mul (hb.comp_continuous W.continuous_proj)
    let z : RigidCocycle W G Z :=
      ⟨⟨zf, hcocycle⟩, hlc, φ.val, φ.property.1, φ.property.2.1, hrestr⟩
    exact ⟨RigidH1.mk W z, Subtype.ext (MonoidHom.ext fun x => hrestr x)⟩

end Langlands.Endoscopy.Rigid
