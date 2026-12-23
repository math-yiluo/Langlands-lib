import Langlands.Endoscopy.Rigid.CohomologyStatement
import Langlands.Endoscopy.Rigid.QuotientMapFibre
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness

/-! # Surjectivity of `H¹(u → W, Z → G) → H¹(Γ, G/Z)` from Proposition 3.2 -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit

universe u w

section Compact

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- Each finite level `u_{E/F,n}(K)` is finite: `R_{E/F}[n](K)` consists of maps from the finite
group `Γ_{E/F}` to the finite group `μ_n(K)`. -/
theorem finite_levelU (i : Level F K) : Finite (LevelU i) := by
  let f : levelR i → (i.Quot → rootsOfUnity (i.order : ℕ) K) :=
    fun a τ => ⟨a.val τ, a.property τ⟩
  have : Finite (levelR i) := Finite.of_injective f fun a b h =>
    Subtype.ext (funext fun τ => congrArg Subtype.val (congrFun h τ))
  exact Finite.of_surjective (QuotientGroup.mk : levelR i → LevelU i) QuotientGroup.mk_surjective

/-- `u(K)` is compact: it is closed in the product of the finite discrete levels. -/
theorem compactSpace_U : CompactSpace (U F K) := by
  have (i : Level F K) : Finite (LevelU i) := finite_levelU i
  have hc : IsClosed (uSubgroup F K : Set (∀ i : Level F K, LevelU i)) := by
    change IsClosed {x : ∀ i : Level F K, LevelU i | ∀ i j (h : i ≤ j), transitionU h (x j) = x i}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- The inclusion `u(K) → W` is a closed embedding (a continuous injection from a compact space
into a Hausdorff space). -/
theorem UExtension.isClosedEmbedding_incl (W : UExtension F K) :
    Topology.IsClosedEmbedding W.incl := by
  have := compactSpace_U (F := F) (K := K)
  exact W.continuous_incl.isClosedEmbedding W.injective_incl

/-- For a continuous section `s` of `W → Γ`, every `w ∈ W` is `incl(e(w)) · s(proj w)` for a
continuous `e : W → u(K)`. -/
theorem UExtension.exists_decomposition (W : UExtension F K) (s : (K ≃ₐ[F] K) → W.carrier)
    (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ) :
    ∃ e : W.carrier → U F K, Continuous e ∧ ∀ w, W.incl (e w) * s (W.proj w) = w := by
  have hmem : ∀ w : W.carrier, w * (s (W.proj w))⁻¹ ∈ W.incl.range := fun w => by
    rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hps, mul_inv_cancel]
  choose e he using fun w => MonoidHom.mem_range.mp (hmem w)
  refine ⟨e, ?_, fun w => by rw [he, inv_mul_cancel_right]⟩
  rw [W.isClosedEmbedding_incl.isEmbedding.continuous_iff]
  have : (W.incl ∘ e) = fun w => w * (s (W.proj w))⁻¹ := funext he
  rw [this]
  exact continuous_id.mul ((hs.comp W.continuous_proj).inv)

end Compact

section Construction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
variable (W : UExtension F K)

/-- The decomposition is multiplicative up to the factor set:
`e(vw) = e(v) · proj(v)(e(w)) · ξ(proj v, proj w)`. -/
theorem UExtension.decomposition_mul {s : (K ≃ₐ[F] K) → W.carrier}
    {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K} (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) {e : W.carrier → U F K}
    (he : ∀ w, W.incl (e w) * s (W.proj w) = w) (v w : W.carrier) :
    e (v * w) = e v * W.proj v • e w * ξ (W.proj v) (W.proj w) := by
  apply W.injective_incl
  have h1 : ∀ x, W.incl (e x) = x * (s (W.proj x))⁻¹ := fun x => eq_mul_inv_of_mul_eq (he x)
  have hc : W.incl (W.proj v • e w) = s (W.proj v) * W.incl (e w) * (s (W.proj v))⁻¹ := by
    rw [W.conj_incl, hps]
  rw [map_mul, map_mul, hc, hξ, h1, h1, h1, map_mul]
  group

/-- The decomposition on `u(K)`: `e(incl x) = x · ξ(1, 1)⁻¹`. -/
theorem UExtension.decomposition_incl {s : (K ≃ₐ[F] K) → W.carrier}
    {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) {e : W.carrier → U F K}
    (he : ∀ w, W.incl (e w) * s (W.proj w) = w) (x : U F K) :
    e (W.incl x) = x * (ξ 1 1)⁻¹ := by
  apply W.injective_incl
  have h1 := eq_mul_inv_of_mul_eq (he (W.incl x))
  rw [h1, W.proj_incl, map_mul, map_inv, hξ, mul_one]
  group

variable {G : Type*} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G]

/-- The cocycle `x ⊠ σ ↦ φ(x) ζ(σ)` on `W` (Kaletha's errata, proof of Proposition 3.6): for an
equivariant homomorphism `φ : u → G` with central values and a cochain `ζ` of `Γ` whose
coboundary is `φ ∘ ξ`, the function `w ↦ φ(e w) ζ(proj w)` is a cocycle of `W`. -/
theorem UExtension.cocycle_of_decomposition {s : (K ≃ₐ[F] K) → W.carrier}
    {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K} (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) {e : W.carrier → U F K}
    (he : ∀ w, W.incl (e w) * s (W.proj w) = w) (φ : U F K →* G)
    (hφc : ∀ x, φ x ∈ Subgroup.center G) (hφσ : ∀ (σ : K ≃ₐ[F] K) x, φ (σ • x) = σ • φ x)
    (ζ : (K ≃ₐ[F] K) → G) (hζ : ∀ σ τ, ζ σ * σ • ζ τ * (ζ (σ * τ))⁻¹ = φ (ξ σ τ))
    (v w : W.carrier) :
    φ (e (v * w)) * ζ (W.proj (v * w)) = φ (e v) * ζ (W.proj v) * v • (φ (e w) * ζ (W.proj w)) := by
  have hcen : ∀ g : G, g * φ (W.proj v • e w) = φ (W.proj v • e w) * g :=
    Subgroup.mem_center_iff.mp (hφc _)
  have hz : ζ (W.proj v) * W.proj v • ζ (W.proj w) =
      φ (ξ (W.proj v) (W.proj w)) * ζ (W.proj v * W.proj w) := by
    rw [← hζ, inv_mul_cancel_right]
  rw [W.decomposition_mul hps hξ he, map_mul, map_mul, W.smul_def, smul_mul', ← hφσ, map_mul]
  calc φ (e v) * φ (W.proj v • e w) * φ (ξ (W.proj v) (W.proj w)) * ζ (W.proj v * W.proj w)
      = φ (e v) * φ (W.proj v • e w) * (ζ (W.proj v) * W.proj v • ζ (W.proj w)) := by
        rw [hz]; group
    _ = φ (e v) * (ζ (W.proj v) * φ (W.proj v • e w)) * W.proj v • ζ (W.proj w) := by
        rw [hcen (ζ (W.proj v))]; group
    _ = _ := by group

/-- The restriction of `w ↦ φ(e w) ζ(proj w)` to `u(K)` is `φ`. -/
theorem UExtension.cocycle_of_decomposition_incl {s : (K ≃ₐ[F] K) → W.carrier}
    {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) {e : W.carrier → U F K}
    (he : ∀ w, W.incl (e w) * s (W.proj w) = w) (φ : U F K →* G)
    (ζ : (K ≃ₐ[F] K) → G) (hζ : ∀ σ τ, ζ σ * σ • ζ τ * (ζ (σ * τ))⁻¹ = φ (ξ σ τ))
    (x : U F K) : φ (e (W.incl x)) * ζ (W.proj (W.incl x)) = φ x := by
  have h1 : ζ 1 = φ (ξ 1 1) := by
    have := hζ 1 1
    rwa [one_smul, mul_one, mul_inv_cancel_right] at this
  rw [W.decomposition_incl hξ he, W.proj_incl, h1, map_mul, map_inv, inv_mul_cancel_right]

end Construction

section Surjective

/-- Moving central factors out of a product: for central `x₂, x₃`,
`x₁⁻¹ g₁ · x₂⁻¹ g₂ · (x₃⁻¹ g₃)⁻¹ = (x₂ x₃⁻¹ x₁)⁻¹ · g₁ g₂ g₃⁻¹`. -/
theorem twist_central {G : Type*} [Group G] (x₁ x₂ x₃ g₁ g₂ g₃ : G)
    (h₂ : x₂ ∈ Subgroup.center G) (h₃ : x₃ ∈ Subgroup.center G) :
    x₁⁻¹ * g₁ * (x₂⁻¹ * g₂) * (x₃⁻¹ * g₃)⁻¹ = (x₂ * x₃⁻¹ * x₁)⁻¹ * (g₁ * g₂ * g₃⁻¹) := by
  have c₂ := Subgroup.mem_center_iff.mp (inv_mem h₂)
  have c₃ := Subgroup.mem_center_iff.mp h₃
  calc x₁⁻¹ * g₁ * (x₂⁻¹ * g₂) * (x₃⁻¹ * g₃)⁻¹ = x₁⁻¹ * (g₁ * x₂⁻¹) * g₂ * g₃⁻¹ * x₃ := by
        group
    _ = x₁⁻¹ * x₂⁻¹ * (g₁ * g₂ * g₃⁻¹ * x₃) := by rw [c₂ g₁]; group
    _ = x₁⁻¹ * (x₂⁻¹ * x₃) * (g₁ * g₂ * g₃⁻¹) := by rw [c₃ (g₁ * g₂ * g₃⁻¹)]; group
    _ = (x₂ * x₃⁻¹ * x₁)⁻¹ * (g₁ * g₂ * g₃⁻¹) := by rw [← c₂ x₃]; group

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

theorem continuous_levelProj (i : Level F K) : Continuous (levelProj i : U F K → LevelU i) :=
  (continuous_apply i).comp continuous_subtype_val

/-- Surjectivity of `a : H¹(u → W, Z → G) → H¹(Γ, G/Z)` onto the classes with a locally constant
representative (Kaletha's errata, proof of Proposition 3.6), for an extension `W` with a
continuous section `s` and factor set `ξ`, assuming the surjectivity clause of Proposition 3.2
for `ξ`: every locally constant `2`-cocycle `c` of `Γ` with values in a finite Galois module `A`
is cohomologous to `φ ∘ ξ` for an invariant algebraic `φ : u → A`. Here `G` is any Galois group
with locally constant orbit maps, `Z` a finite central Galois-stable subgroup and `q : G → Q` a
surjective equivariant homomorphism with kernel `Z`. -/
theorem toQuotientH1_surjective (W : UExtension F K) (s : (K ≃ₐ[F] K) → W.carrier)
    (ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K) (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (hcm : ∀ (A : Type u) [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A],
      (∀ a : A, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a) →
      ∀ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A, IsTwoCocycle c →
        ∃ φ : U F K →* A, IsAlgebraicHom φ ∧
          (∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x) ∧
          IsTwoCoboundary (fun σ τ => c σ τ * (φ (ξ σ τ))⁻¹))
    {G : Type u} [Group G] [MulDistribMulAction (K ≃ₐ[F] K) G]
    (hG : ∀ g : G, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g)
    (Z : Subgroup G) [Finite Z] (hZ : Z ≤ Subgroup.center G)
    (hZσ : ∀ (σ : K ≃ₐ[F] K) (g : G), g ∈ Z → σ • g ∈ Z)
    {Q : Type w} [Group Q] [MulDistribMulAction (K ≃ₐ[F] K) Q] (q : G →* Q)
    (hsurj : Function.Surjective q) (hq : ∀ g ∈ Z, q g = 1) (hker : ∀ g, q g = 1 → g ∈ Z)
    (hqσ : ∀ (σ : K ≃ₐ[F] K) (g : G), q (σ • g) = σ • q g)
    (y : LocallyConstantH1 (K ≃ₐ[F] K) Q) :
    ∃ x : RigidH1 W G Z, toQuotientH1 W q hq hqσ x = y.val := by
  obtain ⟨_, y, hy, rfl⟩ := y
  -- a locally constant lift `ż` of `y` to `G`
  obtain ⟨ż, hż, hqż⟩ : ∃ ż : (K ≃ₐ[F] K) → G, IsLocallyConstant ż ∧ ∀ σ, q (ż σ) = y.val σ :=
    ⟨fun σ => Function.surjInv hsurj (y.val σ), hy.comp (Function.surjInv hsurj),
      fun σ => Function.surjInv_eq hsurj _⟩
  -- its coboundary `α`, with values in `Z`
  obtain ⟨α, hα⟩ : ∃ α : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → G,
      ∀ σ τ, α σ τ = ż σ * σ • ż τ * (ż (σ * τ))⁻¹ := ⟨_, fun _ _ => rfl⟩
  have hαZ : ∀ σ τ, α σ τ ∈ Z := fun σ τ => hker _ (by
    rw [hα, map_mul, map_mul, map_inv, hqσ, hqż, hqż, hqż, y.property, mul_inv_cancel])
  -- `Z` as a finite abelian Galois module
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a) }
  let : MulDistribMulAction (K ≃ₐ[F] K) Z :=
    { smul := fun σ a => ⟨σ • (a : G), hZσ σ a a.2⟩
      one_smul := fun a => Subtype.ext (one_smul _ (a : G))
      mul_smul := fun σ τ a => Subtype.ext (mul_smul σ τ (a : G))
      smul_mul := fun σ a b => Subtype.ext (smul_mul' σ (a : G) b)
      smul_one := fun σ => Subtype.ext (MulDistribMulAction.smul_one σ) }
  have hZloc : ∀ a : Z, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a := fun a =>
    IsLocallyConstant.desc _ Subtype.val (hG a) Subtype.val_injective
  -- the `Z`-valued `2`-cocycle `α`
  let c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Z := fun σ τ => ⟨α σ τ, hαZ σ τ⟩
  have hαloc : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => α p.1 p.2 := by
    have h₁ : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ż p.1 :=
      hż.comp_continuous continuous_fst
    have h₂ : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => p.1 • ż p.2 := by
      rw [IsLocallyConstant.iff_eventually_eq]
      rintro ⟨σ₀, τ₀⟩
      filter_upwards [((IsLocallyConstant.iff_eventually_eq _).mp (hG (ż τ₀)) σ₀).prod_nhds
        ((IsLocallyConstant.iff_eventually_eq _).mp hż τ₀)] with p hp
      exact (congrArg (p.1 • ·) hp.2).trans hp.1
    have h₃ : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => (ż (p.1 * p.2))⁻¹ :=
      (hż.comp_continuous continuous_mul).comp fun g : G => g⁻¹
    simp only [hα]
    exact (h₁.comp₂ h₂ (· * ·)).comp₂ h₃ (· * ·)
  have hc : IsTwoCocycle c := by
    refine ⟨IsLocallyConstant.desc _ Subtype.val hαloc Subtype.val_injective, fun σ τ ρ => ?_⟩
    apply Subtype.ext
    change σ • α τ ρ * α σ (τ * ρ) = α σ τ * α (σ * τ) ρ
    have hcen := Subgroup.mem_center_iff.mp (hZ (hZσ σ _ (hαZ τ ρ)))
    have key : σ • α τ ρ = ż σ * σ • α τ ρ * (ż σ)⁻¹ := by
      rw [hcen (ż σ), mul_inv_cancel_right]
    rw [key]
    simp only [hα, smul_mul', smul_inv', mul_smul, mul_assoc]
    group
  obtain ⟨φ, hφalg, hφσ, b, hb, hbeq⟩ := hcm (↥Z) hZloc c hc
  obtain ⟨φG, hφGdef⟩ : ∃ φG : U F K →* G, φG = Z.subtype.comp φ := ⟨_, rfl⟩
  have hφZ : ∀ x, φG x ∈ Z := fun x => by rw [hφGdef]; exact (φ x).2
  have hφc : ∀ x, φG x ∈ Subgroup.center G := fun x => hZ (hφZ x)
  have hφGσ : ∀ (σ : K ≃ₐ[F] K) x, φG (σ • x) = σ • φG x := fun σ x => by
    rw [hφGdef]; exact congrArg Subtype.val (hφσ σ x)
  -- the twisted lift `ζ = b⁻¹ ż`, whose coboundary is `φ ∘ ξ`
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : (K ≃ₐ[F] K) → G, ∀ σ, ζ σ = ((b σ : Z) : G)⁻¹ * ż σ :=
    ⟨_, fun _ => rfl⟩
  have hζ : ∀ σ τ, ζ σ * σ • ζ τ * (ζ (σ * τ))⁻¹ = φG (ξ σ τ) := by
    intro σ τ
    have h1 : α σ τ * ((φ (ξ σ τ) : Z) : G)⁻¹ =
        σ • (b τ : G) * ((b (σ * τ) : Z) : G)⁻¹ * (b σ : G) := congrArg Subtype.val (hbeq σ τ)
    have h2 : ((φ (ξ σ τ) : Z) : G) =
        (σ • (b τ : G) * ((b (σ * τ) : Z) : G)⁻¹ * (b σ : G))⁻¹ * α σ τ := by
      rw [← h1]; group
    rw [hφGdef, MonoidHom.comp_apply, Subgroup.coe_subtype, h2, hα, hζdef, hζdef, hζdef,
      smul_mul', smul_inv']
    exact twist_central _ _ _ _ _ _ (hZ (hZσ σ _ (b τ).2)) (hZ (b (σ * τ)).2)
  -- the cocycle `w ↦ φ(e w) ζ(proj w)` on `W`
  obtain ⟨e, hec, hed⟩ := W.exists_decomposition s hs hps
  let zc : Cocycle W.carrier G := ⟨fun w => φG (e w) * ζ (W.proj w),
    W.cocycle_of_decomposition hps hξ hed φG hφc hφGσ ζ hζ⟩
  have hrig : IsRigidCocycle W G Z zc := by
    obtain ⟨i, ψ, hψ⟩ := hφalg
    refine ⟨?_, φG, ⟨i, Z.subtype.comp ψ, by rw [hφGdef, hψ]; rfl⟩, hφZ,
      fun x => W.cocycle_of_decomposition_incl hξ hed φG ζ hζ x⟩
    have hζloc : IsLocallyConstant ζ := by
      rw [show ζ = fun σ => ((b σ : Z) : G)⁻¹ * ż σ from funext hζdef]
      exact (hb.comp fun a : Z => (a : G)⁻¹).comp₂ hż (· * ·)
    have hφe : IsLocallyConstant fun w => φG (e w) := by
      have : (fun w => φG (e w)) = (fun a => (ψ a : G)) ∘ fun w => levelProj i (e w) := by
        funext w
        rw [hφGdef, hψ]
        rfl
      rw [this]
      exact ((IsLocallyConstant.iff_continuous _).mpr ((continuous_levelProj i).comp hec)).comp _
    exact hφe.comp₂ (hζloc.comp_continuous W.continuous_proj) (· * ·)
  refine ⟨Quotient.mk _ ⟨zc, hrig⟩, ?_⟩
  change Quotient.mk _ (quotientCocycle W q hq hqσ ⟨zc, hrig⟩) = Quotient.mk _ y
  refine congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => ?_))
  change q (φG (e (Function.surjInv W.surjective_proj σ)) *
    ζ (W.proj (Function.surjInv W.surjective_proj σ))) = y.val σ
  rw [map_mul, hq _ (hφZ _), one_mul, Function.surjInv_eq W.surjective_proj, hζdef, map_mul,
    map_inv, hq _ (b σ).2, inv_one, one_mul, hqż]

end Surjective

section Scheme

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Surjectivity of `a : H¹(u → W, Z → G) → H¹(Γ, Ḡ)` for group schemes (Kaletha, Proposition
3.6), for an extension `W` with continuous section `s` and factor set `ξ`, assuming the
surjectivity clause of Proposition 3.2 for `ξ`. -/
theorem schemeToQuotient_surjective [IsSepClosure F K] (W : UExtension F K)
    (s : (K ≃ₐ[F] K) → W.carrier) (ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K) (hs : Continuous s)
    (hps : ∀ σ, W.proj (s σ) = σ) (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (hcm : ∀ (A : Type u) [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A],
      (∀ a : A, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a) →
      ∀ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A, IsTwoCocycle c →
        ∃ φ : U F K →* A, IsAlgebraicHom φ ∧
          (∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x) ∧
          IsTwoCoboundary (fun σ τ => c σ τ * (φ (ξ σ τ))⁻¹))
    (G Z Q : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G) (hz : IsCentral z) (hfin : IsFinite Z.X.hom)
    (q : G ⟶ Q) (hsurj : Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)))
    (hker : ∀ g : G.affinePoints (CommAlgCat.of F K),
      G.affinePointsTarget q (CommAlgCat.of F K) g = 1 ↔ g ∈ pointSubgroup K z)
    (y : LocallyConstantH1 (K ≃ₐ[F] K) (Q.affinePoints (CommAlgCat.of F K))) :
    ∃ x : SchemeRigidH1 W z, schemeToQuotient W z q (fun x => (hker _).mpr ⟨x, rfl⟩) x = y.val := by
  have : IsFinite Z.X.hom := hfin
  have : Finite (Z.affinePoints (CommAlgCat.of F K)) :=
    Langlands.AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite F Z.X K
  have : Finite (pointSubgroup K z) :=
    Finite.of_surjective _ (Z.affinePointsTarget z (CommAlgCat.of F K)).rangeRestrict_surjective
  exact toQuotientH1_surjective W s ξ hs hps hξ hcm (QuotientMap.smul_isLocallyConstant G)
    (pointSubgroup K z) (pointSubgroup_le_center hz) (smul_mem_pointSubgroup z)
    (G.affinePointsTarget q (CommAlgCat.of F K)) hsurj
    (by rintro _ ⟨x, rfl⟩; exact (hker _).mpr ⟨x, rfl⟩) (fun g h => (hker g).mp h)
    (affinePointsTarget_smul q) y

end Scheme

section Statement

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme ProfiniteCohomology
  GaloisCohomology ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj

/-- The surjectivity conjunct of `QuotientMapStatement` (Kaletha, Proposition 3.6, as completed in
the author's errata), with the same quantifiers, from the surjectivity clause of Proposition 3.2
(the first clause of `ClassMapStatement`), taken as the hypothesis `hcm`. -/
theorem quotientMap_surjective_of_classMap
    (hcm : ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (inv : cohomology (unitsModule F K) 2 → RationalModIntegers), IsLocalInvariant F K inv →
      ∀ (W : UExtension F K), W.IsCanonical inv →
      ∀ (s : (K ≃ₐ[F] K) → W.carrier) (ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K),
        Continuous s → (∀ σ, W.proj (s σ) = σ) →
        (∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) →
      ∀ (A : Type u) [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A],
        (∀ a : A, IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • a) →
        ∀ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A, IsTwoCocycle c →
          ∃ φ : U F K →* A, IsAlgebraicHom φ ∧
            (∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x) ∧
            IsTwoCoboundary (fun σ τ => c σ τ * (φ (ξ σ τ))⁻¹))
    (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers) (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    (G Z Q : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (z : Z ⟶ G) (hz : IsCentral z) (hfin : IsFinite Z.X.hom)
    (q : G ⟶ Q) (hsurj : Function.Surjective (G.affinePointsTarget q (CommAlgCat.of F K)))
    (hker : ∀ g : G.affinePoints (CommAlgCat.of F K),
      G.affinePointsTarget q (CommAlgCat.of F K) g = 1 ↔ g ∈ pointSubgroup K z)
    (y : LocallyConstantH1 (K ≃ₐ[F] K) (Q.affinePoints (CommAlgCat.of F K))) :
    ∃ x : SchemeRigidH1 W z, schemeToQuotient W z q (fun x => (hker _).mpr ⟨x, rfl⟩) x = y.val := by
  obtain ⟨s, ξ, hs, hps, hξ, -⟩ := id hW
  exact schemeToQuotient_surjective W s ξ hs hps hξ (hcm F K inv hinv W hW s ξ hs hps hξ)
    G Z Q z hz hfin q hsurj hker y

end Statement

end Langlands.Endoscopy.Rigid
