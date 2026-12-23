import Langlands.Endoscopy.Rigid.GerbeInverseSystem
import Langlands.Endoscopy.Rigid.GerbeStatement

/-! # Extensions of `Γ` by `u` with cohomologous cocycles are isomorphic

For an extension `1 → u → W → Γ → 1` (Kaletha, *Rigid inner forms of real and p-adic groups*,
Ann. of Math. 184 (2016), §3.2) and a continuous section `s` of `W → Γ`, every `w ∈ W` is
uniquely `w = incl(x) · s(σ)` with `σ` the image of `w`. Two extensions with continuous sections
having the same `2`-cocycle are isomorphic by `incl(x) · s(σ) ↦ incl'(x) · s'(σ)`, and twisting a
section by a continuous `1`-cochain `b` changes the cocycle by the coboundary of `b`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

namespace UExtension

section Coordinates

variable (W : UExtension F K)

theorem proj_incl_eq_one (x : U F K) : W.proj (W.incl x) = 1 := by
  have h : W.incl x ∈ W.incl.range := ⟨x, rfl⟩
  rw [W.range_incl] at h
  exact h

theorem exists_incl_eq_of_proj_eq_one {w : W.carrier} (hw : W.proj w = 1) :
    ∃ x, W.incl x = w := by
  have h : w ∈ W.proj.ker := hw
  rw [← W.range_incl] at h
  exact h

/-- `u(K)` is compact and `W` is Hausdorff, so `incl` is a closed embedding. -/
theorem isClosedEmbedding_incl : Topology.IsClosedEmbedding W.incl :=
  W.continuous_incl.isClosedEmbedding W.injective_incl

variable {W}

/-- The `u`-coordinate of `w` relative to a section `s`: `w = incl (coord s w) · s (proj w)`. -/
def coord (s : (K ≃ₐ[F] K) → W.carrier) (w : W.carrier) : U F K :=
  Function.invFun W.incl (w * (s (W.proj w))⁻¹)

variable {s : (K ≃ₐ[F] K) → W.carrier}

theorem incl_coord_mul (hs : ∀ σ, W.proj (s σ) = σ) (w : W.carrier) :
    W.incl (coord s w) * s (W.proj w) = w := by
  have h : ∃ x, W.incl x = w * (s (W.proj w))⁻¹ :=
    W.exists_incl_eq_of_proj_eq_one (by rw [map_mul, map_inv, hs, mul_inv_cancel])
  rw [coord, Function.invFun_eq h, inv_mul_cancel_right]

theorem proj_incl_mul (hs : ∀ σ, W.proj (s σ) = σ) (x : U F K) (σ : K ≃ₐ[F] K) :
    W.proj (W.incl x * s σ) = σ := by
  rw [map_mul, W.proj_incl_eq_one, hs, one_mul]

theorem coord_incl_mul (hs : ∀ σ, W.proj (s σ) = σ) (x : U F K) (σ : K ≃ₐ[F] K) :
    coord s (W.incl x * s σ) = x := by
  refine W.injective_incl (mul_right_cancel (b := s σ) ?_)
  have h := incl_coord_mul hs (W.incl x * s σ)
  rw [proj_incl_mul hs] at h
  exact h

theorem continuous_coord (hs : ∀ σ, W.proj (s σ) = σ) (hsc : Continuous s) :
    Continuous (coord s) := by
  rw [W.isClosedEmbedding_incl.isEmbedding.continuous_iff]
  have h : W.incl ∘ coord s = fun w => w * (s (W.proj w))⁻¹ := funext fun w => by
    rw [Function.comp_apply, eq_mul_inv_iff_mul_eq]
    exact incl_coord_mul hs w
  rw [h]
  exact continuous_id.mul (hsc.comp W.continuous_proj).inv

theorem section_mul_incl (hs : ∀ σ, W.proj (s σ) = σ) (σ : K ≃ₐ[F] K) (x : U F K) :
    s σ * W.incl x = W.incl (σ • x) * s σ := by
  have h := W.conj_incl (s σ) x
  rw [hs] at h
  rw [← h, inv_mul_cancel_right]

variable {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}

theorem section_mul_section (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    (σ τ : K ≃ₐ[F] K) : s σ * s τ = W.incl (ξ σ τ) * s (σ * τ) := by
  rw [hξ, inv_mul_cancel_right]

/-- Multiplication in coordinates: `incl(x) s(σ) · incl(y) s(τ) = incl(x · σy · ξ(σ, τ)) s(στ)`. -/
theorem incl_mul_section_mul (hs : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (x y : U F K)
    (σ τ : K ≃ₐ[F] K) :
    W.incl x * s σ * (W.incl y * s τ) = W.incl (x * σ • y * ξ σ τ) * s (σ * τ) := by
  calc W.incl x * s σ * (W.incl y * s τ) = W.incl x * ((s σ * W.incl y) * s τ) := by
        simp only [mul_assoc]
    _ = W.incl x * (W.incl (σ • y) * (s σ * s τ)) := by
        rw [section_mul_incl hs, mul_assoc]
    _ = W.incl (x * σ • y * ξ σ τ) * s (σ * τ) := by
        rw [section_mul_section hξ]
        simp only [map_mul, mul_assoc]

/-- The values `ξ(σ, τ) = s(σ) s(τ) s(στ)⁻¹` satisfy the `2`-cocycle identity. -/
theorem cocycle_identity (hs : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (σ τ ρ : K ≃ₐ[F] K) :
    σ • ξ τ ρ * ξ σ (τ * ρ) = ξ σ τ * ξ (σ * τ) ρ := by
  have e₁ : s σ * (s τ * s ρ) = W.incl (σ • ξ τ ρ * ξ σ (τ * ρ)) * s (σ * τ * ρ) := by
    calc s σ * (s τ * s ρ) = (s σ * W.incl (ξ τ ρ)) * s (τ * ρ) := by
          rw [section_mul_section hξ τ ρ, mul_assoc]
      _ = W.incl (σ • ξ τ ρ) * (s σ * s (τ * ρ)) := by
          rw [section_mul_incl hs, mul_assoc]
      _ = W.incl (σ • ξ τ ρ * ξ σ (τ * ρ)) * s (σ * τ * ρ) := by
          rw [section_mul_section hξ, map_mul, mul_assoc, mul_assoc σ τ ρ]
  have e₂ : s σ * s τ * s ρ = W.incl (ξ σ τ * ξ (σ * τ) ρ) * s (σ * τ * ρ) := by
    rw [section_mul_section hξ σ τ, mul_assoc, section_mul_section hξ, map_mul]
    simp only [mul_assoc]
  rw [← mul_assoc, e₂] at e₁
  exact W.injective_incl (mul_right_cancel e₁).symm

end Coordinates

section Transport

variable {W W' : UExtension F K} {s : (K ≃ₐ[F] K) → W.carrier} {t : (K ≃ₐ[F] K) → W'.carrier}
  {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}

/-- The map `incl(x) s(σ) ↦ incl'(x) t(σ)`. -/
def transport (s : (K ≃ₐ[F] K) → W.carrier) (t : (K ≃ₐ[F] K) → W'.carrier) (w : W.carrier) :
    W'.carrier :=
  W'.incl (coord s w) * t (W.proj w)

theorem transport_incl_mul (hs : ∀ σ, W.proj (s σ) = σ) (x : U F K) (σ : K ≃ₐ[F] K) :
    transport s t (W.incl x * s σ) = W'.incl x * t σ := by
  rw [transport, coord_incl_mul hs, proj_incl_mul hs]

theorem transport_mul (hs : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (ht : ∀ σ, W'.proj (t σ) = σ)
    (hξ' : ∀ σ τ, W'.incl (ξ σ τ) = t σ * t τ * (t (σ * τ))⁻¹) (w₁ w₂ : W.carrier) :
    transport s t (w₁ * w₂) = transport s t w₁ * transport s t w₂ := by
  calc transport s t (w₁ * w₂)
      = transport s t ((W.incl (coord s w₁) * s (W.proj w₁)) *
          (W.incl (coord s w₂) * s (W.proj w₂))) := by
        rw [incl_coord_mul hs, incl_coord_mul hs]
    _ = W'.incl (coord s w₁ * W.proj w₁ • coord s w₂ * ξ (W.proj w₁) (W.proj w₂)) *
          t (W.proj w₁ * W.proj w₂) := by
        rw [incl_mul_section_mul hs hξ, transport_incl_mul hs]
    _ = transport s t w₁ * transport s t w₂ := by
        rw [transport, transport, incl_mul_section_mul ht hξ']

theorem transport_transport (hs : ∀ σ, W.proj (s σ) = σ) (ht : ∀ σ, W'.proj (t σ) = σ)
    (w : W.carrier) : transport t s (transport s t w) = w := by
  rw [show transport s t w = W'.incl (coord s w) * t (W.proj w) from rfl,
    transport_incl_mul ht, incl_coord_mul hs]

theorem continuous_transport (hs : ∀ σ, W.proj (s σ) = σ) (hsc : Continuous s)
    (htc : Continuous t) : Continuous (transport s t) :=
  (W'.continuous_incl.comp (continuous_coord hs hsc)).mul (htc.comp W.continuous_proj)

/-- Two extensions with continuous sections having the same `2`-cocycle are isomorphic as
extensions of `Γ` by `u`. -/
theorem exists_mulEquiv_of_sections (hs : ∀ σ, W.proj (s σ) = σ) (hsc : Continuous s)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (ht : ∀ σ, W'.proj (t σ) = σ)
    (htc : Continuous t) (hξ' : ∀ σ τ, W'.incl (ξ σ τ) = t σ * t τ * (t (σ * τ))⁻¹) :
    ∃ e : W.carrier ≃* W'.carrier, Continuous e ∧ Continuous e.symm ∧
      (∀ x, e (W.incl x) = W'.incl x) ∧ ∀ w, W'.proj (e w) = W.proj w := by
  let e : W.carrier ≃* W'.carrier :=
    { toFun := transport s t
      invFun := transport t s
      left_inv := transport_transport hs ht
      right_inv := transport_transport ht hs
      map_mul' := transport_mul hs hξ ht hξ' }
  refine ⟨e, continuous_transport hs hsc htc, continuous_transport ht htc hsc, fun x => ?_,
    fun w => ?_⟩
  · have hs1 : s 1 = W.incl (ξ 1 1) := by rw [hξ, mul_one, mul_inv_cancel_right]
    have ht1 : t 1 = W'.incl (ξ 1 1) := by rw [hξ', mul_one, mul_inv_cancel_right]
    have hx : W.incl x = W.incl (x * (ξ 1 1)⁻¹) * s 1 := by
      rw [hs1, ← map_mul, inv_mul_cancel_right]
    change transport s t (W.incl x) = W'.incl x
    rw [hx, transport_incl_mul hs, ht1, ← map_mul, inv_mul_cancel_right]
  · change W'.proj (W'.incl (coord s w) * t (W.proj w)) = W.proj w
    rw [proj_incl_mul ht]

/-- Twisting a section by a `1`-cochain `b` multiplies its cocycle by the coboundary of `b`. -/
theorem twist_cocycle (hs : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) (b : (K ≃ₐ[F] K) → U F K)
    (σ τ : K ≃ₐ[F] K) :
    W.incl (b σ * σ • b τ * ξ σ τ * (b (σ * τ))⁻¹) =
      W.incl (b σ) * s σ * (W.incl (b τ) * s τ) * (W.incl (b (σ * τ)) * s (σ * τ))⁻¹ := by
  rw [incl_mul_section_mul hs hξ, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, map_mul,
    map_inv]

end Transport

end UExtension

section Limit

theorem transitionU_levelProj {i j : Level F K} (h : i ≤ j) (x : U F K) :
    transitionU h (levelProj j x) = levelProj i x :=
  x.property i j h

/-- In a commutative group, `e a⁻¹ c = g b⁻¹ d` gives `a b⁻¹ = c d⁻¹ · e g⁻¹`. -/
theorem mul_inv_eq_of_mul_inv_mul_eq {A : Type*} [CommGroup A] {a b c d e g : A}
    (h : e * a⁻¹ * c = g * b⁻¹ * d) : a * b⁻¹ = c * d⁻¹ * (e * g⁻¹) := by
  have key : a * b⁻¹ * (c * d⁻¹ * (e * g⁻¹))⁻¹ = (e * a⁻¹ * c * (g * b⁻¹ * d)⁻¹)⁻¹ := by
    simp only [mul_inv_rev, inv_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [h, mul_inv_cancel, inv_one, mul_inv_eq_one] at key
  exact key

theorem IsTwoCocycle.mul_inv {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A]
    [MulDistribMulAction Γ A] {c c' : Γ → Γ → A} (hc : IsTwoCocycle c) (hc' : IsTwoCocycle c') :
    IsTwoCocycle fun σ τ => c σ τ * (c' σ τ)⁻¹ := by
  refine ⟨hc.1.comp₂ hc'.1 fun x y => x * y⁻¹, fun σ τ ρ => ?_⟩
  rw [smul_mul', smul_inv']
  calc σ • c τ ρ * (σ • c' τ ρ)⁻¹ * (c σ (τ * ρ) * (c' σ (τ * ρ))⁻¹)
      = σ • c τ ρ * c σ (τ * ρ) * (σ • c' τ ρ * c' σ (τ * ρ))⁻¹ := by
        rw [mul_mul_mul_comm, _root_.mul_inv]
    _ = c σ τ * c (σ * τ) ρ * (c' σ τ * c' (σ * τ) ρ)⁻¹ := by rw [hc.2, hc'.2]
    _ = c σ τ * (c' σ τ)⁻¹ * (c (σ * τ) ρ * (c' (σ * τ) ρ)⁻¹) := by
        rw [mul_mul_mul_comm, _root_.mul_inv]

/-- A continuous `2`-cocycle with values in `u(K)` gives a locally constant `2`-cocycle at every
level. -/
theorem isTwoCocycle_levelProj {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hcont : Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2)
    (hcoc : ∀ σ τ ρ, σ • ξ τ ρ * ξ σ (τ * ρ) = ξ σ τ * ξ (σ * τ) ρ) (i : Level F K) :
    IsTwoCocycle fun σ τ => levelProj i (ξ σ τ) :=
  ⟨(IsLocallyConstant.iff_continuous _).2 ((continuous_levelProj i).comp hcont),
    fun σ τ ρ => by rw [← levelProj_smul, ← map_mul, hcoc, map_mul]⟩

/-- The locally constant `1`-cochains `Γ → u_{E/F,n}(K)` whose coboundary is the image of `c`. -/
def levelCoboundarySet (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K) (i : Level F K) :
    Set ((K ≃ₐ[F] K) → LevelU i) :=
  {z | IsLocallyConstant z ∧ ∀ σ τ, levelProj i (c σ τ) = σ • z τ * (z (σ * τ))⁻¹ * z σ}

theorem transitionU_comp_mem_levelCoboundarySet {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    {i j : Level F K} (h : i ≤ j) {z : (K ≃ₐ[F] K) → LevelU j}
    (hz : z ∈ levelCoboundarySet c j) :
    (fun σ => transitionU h (z σ)) ∈ levelCoboundarySet c i := by
  refine ⟨hz.1.comp _, fun σ τ => ?_⟩
  rw [← transitionU_levelProj h, hz.2 σ τ, map_mul, map_mul, map_inv, transitionU_smul]

/-- Two cochains with the same coboundary differ by a crossed homomorphism, so the set of
cochains with a given coboundary is finite when the locally constant crossed homomorphisms
`Γ → u_{E/F,n}(K)` are finitely many. -/
theorem finite_levelCoboundarySet {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K} {i : Level F K}
    (hfin : Finite {z : (K ≃ₐ[F] K) → LevelU i //
      IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ * σ • z τ})
    {z₀ : (K ≃ₐ[F] K) → LevelU i} (hz₀ : z₀ ∈ levelCoboundarySet c i) :
    (levelCoboundarySet c i).Finite := by
  let φ : levelCoboundarySet c i → {z : (K ≃ₐ[F] K) → LevelU i //
      IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ * σ • z τ} := fun z =>
    ⟨fun σ => z.1 σ * (z₀ σ)⁻¹, z.2.1.comp₂ hz₀.1 fun x y => x * y⁻¹, fun σ τ => by
      rw [smul_mul', smul_inv']
      exact mul_inv_eq_of_mul_inv_mul_eq ((z.2.2 σ τ).symm.trans (hz₀.2 σ τ))⟩
  have hφ : Function.Injective φ := fun z z' hzz => Subtype.ext (funext fun σ =>
    mul_right_cancel (congrFun (congrArg Subtype.val hzz) σ))
  exact Set.finite_coe_iff.1 (Finite.of_injective φ hφ)

/-- If at every level the cochains whose coboundary is the image of `c` form a finite nonempty
set, then `c` is the coboundary of a continuous cochain `Γ → u(K)`: the cochains `b : Γ → u(K)`
whose image at level `i` is one of these form a directed family of nonempty closed subsets of the
compact space `Γ → u(K)`. -/
theorem exists_continuous_of_levelCoboundarySet [IsSepClosed K] [CharZero K]
    (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K)
    (hfin : ∀ i, (levelCoboundarySet c i).Finite)
    (hne : ∀ i, (levelCoboundarySet c i).Nonempty) :
    ∃ b : (K ≃ₐ[F] K) → U F K, Continuous b ∧
      ∀ σ τ, c σ τ = σ • b τ * (b (σ * τ))⁻¹ * b σ := by
  let Φ : ∀ i : Level F K, ((K ≃ₐ[F] K) → U F K) → (K ≃ₐ[F] K) → LevelU i :=
    fun i b σ => levelProj i (b σ)
  have hΦ : ∀ i, Continuous (Φ i) := fun i =>
    continuous_pi fun σ => (continuous_levelProj i).comp (continuous_apply σ)
  let A : Level F K → Set ((K ≃ₐ[F] K) → U F K) := fun i => Φ i ⁻¹' levelCoboundarySet c i
  have hclosed : ∀ i, IsClosed (A i) := fun i => (hfin i).isClosed.preimage (hΦ i)
  have hmono : ∀ {i j : Level F K}, i ≤ j → A j ⊆ A i := fun {i j} h b hb => by
    have e : Φ i b = fun σ => transitionU h (Φ j b σ) :=
      funext fun σ => (transitionU_levelProj h (b σ)).symm
    change Φ i b ∈ levelCoboundarySet c i
    rw [e]
    exact transitionU_comp_mem_levelCoboundarySet h hb
  have hne' : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨z, hz⟩ := hne i
    choose lift hlift using levelProj_surjective_of_charZero (F := F) (K := K) i
    refine ⟨fun σ => lift (z σ), ?_⟩
    show Φ i (fun σ => lift (z σ)) ∈ levelCoboundarySet c i
    have e : Φ i (fun σ => lift (z σ)) = z := funext fun σ => hlift (z σ)
    rw [e]
    exact hz
  have hdir : Directed (· ⊇ ·) A := fun i j =>
    ⟨Level.sup' i j, hmono (Level.le_sup'_left i j), hmono (Level.le_sup'_right i j)⟩
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir
    hne' (fun i => (hclosed i).isCompact) hclosed
  rw [Set.mem_iInter] at hb
  refine ⟨b, continuous_of_levelProj fun i => (hb i).1.continuous, fun σ τ => ?_⟩
  refine U.ext_levelProj fun i => ?_
  rw [map_mul, map_mul, map_inv, levelProj_smul]
  exact (hb i).2 σ τ

end Limit

namespace UExtension

variable {W : UExtension F K} {s : (K ≃ₐ[F] K) → W.carrier}
  {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}

/-- The cocycle of a continuous section is continuous. -/
theorem continuous_cocycle (hsc : Continuous s)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹) :
    Continuous fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2 := by
  rw [W.isClosedEmbedding_incl.isEmbedding.continuous_iff]
  have h : (W.incl ∘ fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => ξ p.1 p.2) =
      fun p => s p.1 * s p.2 * (s (p.1 * p.2))⁻¹ := funext fun p => hξ p.1 p.2
  rw [h]
  exact ((hsc.comp continuous_fst).mul (hsc.comp continuous_snd)).mul
    (hsc.comp (continuous_fst.mul continuous_snd)).inv

end UExtension

open UExtension in
/-- Two extensions with the canonical class are isomorphic, given three inputs at the finite
levels: finiteness of the locally constant crossed homomorphisms `Γ → u_{E/F,n}(K)`, the
vanishing criterion for `H²(Γ, u_{E/F,n})` by the invariants of the pairings with the characters
`a · N_{E/F}`, and that two classes with the same invariant differ by a class of invariant `0`. -/
theorem exists_mulEquiv_of_isCanonical [IsSepClosed K] [CharZero K]
    (inv : cohomology (unitsModule F K) 2 → RationalModIntegers)
    (hfin : ∀ i : Level F K, Finite {z : (K ≃ₐ[F] K) → LevelU i //
      IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ * σ • z τ})
    (hcob : ∀ (i : Level F K) (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i), IsTwoCocycle c →
      (∀ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
        HasInvariant inv (fun σ τ => levelCharacter i a ha (c σ τ)) 0) → IsTwoCoboundary c)
    (hdiff : ∀ (f f' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) (q : RationalModIntegers),
      HasInvariant inv f q → HasInvariant inv f' q →
        HasInvariant inv (fun σ τ => f σ τ * (f' σ τ)⁻¹) 0)
    (W W' : UExtension F K) (hW : W.IsCanonical inv) (hW' : W'.IsCanonical inv) :
    ∃ e : W.carrier ≃* W'.carrier, Continuous e ∧ Continuous e.symm ∧
      (∀ x, e (W.incl x) = W'.incl x) ∧ ∀ w, W'.proj (e w) = W.proj w := by
  obtain ⟨s, ξ, hsc, hs, hξ, hinv⟩ := hW
  obtain ⟨s', ξ', hsc', hs', hξ', hinv'⟩ := hW'
  let c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K := fun σ τ => ξ σ τ * (ξ' σ τ)⁻¹
  have hne : ∀ i, (levelCoboundarySet c i).Nonempty := fun i => by
    have hcoc : IsTwoCocycle fun σ τ => levelProj i (c σ τ) := by
      have := (isTwoCocycle_levelProj (continuous_cocycle hsc hξ) (cocycle_identity hs hξ) i).mul_inv
        (isTwoCocycle_levelProj (continuous_cocycle hsc' hξ') (cocycle_identity hs' hξ') i)
      simpa only [c, map_mul, map_inv] using this
    obtain ⟨z, hz, hδ⟩ := hcob i _ hcoc fun a ha => by
      have := hdiff _ _ _ (hinv i a ha) (hinv' i a ha)
      simpa only [c, map_mul, map_inv] using this
    exact ⟨z, hz, hδ⟩
  have hfin' : ∀ i, (levelCoboundarySet c i).Finite := fun i =>
    finite_levelCoboundarySet (hfin i) (hne i).some_mem
  obtain ⟨b, hbc, hb⟩ := exists_continuous_of_levelCoboundarySet c hfin' hne
  refine exists_mulEquiv_of_sections hs hsc hξ (t := fun σ => W'.incl (b σ) * s' σ)
    (fun σ => proj_incl_mul hs' _ _) ((W'.continuous_incl.comp hbc).mul hsc') fun σ τ => ?_
  rw [← twist_cocycle hs' hξ' b σ τ]
  congr 1
  have h : ξ σ τ * (ξ' σ τ)⁻¹ = σ • b τ * (b (σ * τ))⁻¹ * b σ := hb σ τ
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h]
  ac_rfl

end Langlands.Endoscopy.Rigid
