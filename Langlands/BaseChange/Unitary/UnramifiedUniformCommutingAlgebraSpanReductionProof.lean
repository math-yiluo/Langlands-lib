import Langlands.BaseChange.Unitary.UnramifiedUniformCommutingAlgebraSpanReduction
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Proof of the reduction of the commuting algebra theorem -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- The identity of the Weyl group stabilizes every unramified character. -/
theorem one_mem_unramifiedStabilizer (χ : B.UnramifiedCharacter) :
    (1 : B.W) ∈ χ.stabilizer := by
  change χ.weylCharacter 1 = χ.toMonoidHom
  refine MonoidHom.ext fun t => ?_
  simp [BorelData.UnramifiedCharacter.weylCharacter]

/-- The stabilizer of an unramified character is closed under inverses. -/
theorem inv_mem_unramifiedStabilizer {χ : B.UnramifiedCharacter} {w : B.W}
    (hw : w ∈ χ.stabilizer) : w⁻¹ ∈ χ.stabilizer := by
  change χ.weylCharacter w⁻¹ = χ.toMonoidHom
  change χ.weylCharacter w = χ.toMonoidHom at hw
  refine MonoidHom.ext fun t => ?_
  have hw' := DFunLike.congr_fun hw (Langlands.Group.RelativeWeyl.torusAction B.borel.M w t)
  simp only [BorelData.UnramifiedCharacter.weylCharacter, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom] at hw' ⊢
  rw [inv_inv, ← hw', ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    MulAut.one_apply]

/-- The stabilizer of an unramified character in the Weyl group, as a subgroup. -/
def unramifiedStabilizerSubgroup (χ : B.UnramifiedCharacter) : Subgroup B.W where
  carrier := χ.stabilizer
  mul_mem' := mul_mem_stabilizer
  one_mem' := one_mem_unramifiedStabilizer χ
  inv_mem' := inv_mem_unramifiedStabilizer

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- A family of self-intertwiners which sends `1` to the identity and is multiplicative on the
stabilizer is a representation of the stabilizer on the principal series. -/
def stabilizerRepresentation {χ : B.UnramifiedCharacter} (A : B.W → Endomorphism χ)
    (hone : A 1 = Representation.IntertwiningMap.id (B.principalSeries χ).representation)
    (hmul : ∀ w ∈ χ.stabilizer, ∀ v ∈ χ.stabilizer, A (w * v) = (A w).comp (A v)) :
    Representation ℂ (unramifiedStabilizerSubgroup χ) (B.principalSeries χ) where
  toFun γ := (A γ).toLinearMap
  map_one' := by
    change (A 1).toLinearMap = 1
    rw [hone]
    rfl
  map_mul' γ δ := by
    change (A ((γ : B.W) * δ)).toLinearMap = (A γ).toLinearMap * (A δ).toLinearMap
    rw [hmul _ γ.2 _ δ.2]
    rfl

/-- An equivariant endomorphism commutes with the action of the group algebra. -/
theorem endomorphism_asAlgebraHom_apply {χ : B.UnramifiedCharacter} (φ : Endomorphism χ)
    (c : MonoidAlgebra ℂ G) (x : B.principalSeries χ) :
    φ ((B.principalSeries χ).representation.asAlgebraHom c x) =
      (B.principalSeries χ).representation.asAlgebraHom c (φ x) := by
  induction c using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of]
    exact Representation.IntertwiningMap.isIntertwining _ _ φ g x
  | add c d hc hd =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hc, hd]
  | smul a c hc =>
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hc]

/-- The commuting algebra theorem follows from the cocycle relation, the Fourier image on fixed
vectors, the finiteness of the Weyl group and the normalization of the identity: Maschke's
theorem and the Jacobson density theorem for the stabilizer, glued over finite sets. -/
theorem unramifiedUniformCommutingAlgebraSpanReduction (M : RationalBorelModel k B)
    (RM : RationalRootModel M R) : UnramifiedUniformCommutingAlgebraSpanReduction R M RM := by
  intro hC hF hW hO χ hχ A hA
  classical
  let ρ := (B.principalSeries χ).representation
  let Γ := unramifiedStabilizerSubgroup χ
  have : Finite B.W := hW
  have : Finite Γ := Subtype.finite
  have : NeZero (Nat.card Γ : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hone : A 1 = Representation.IntertwiningMap.id ρ :=
    hO χ (A 1) (hA 1 (one_mem_unramifiedStabilizer χ))
  have hmul : ∀ w ∈ χ.stabilizer, ∀ v ∈ χ.stabilizer, A (w * v) = (A w).comp (A v) :=
    fun w hw v hv => hC χ hχ w hw v hv (A w) (A v) (A (w * v)) (hA w hw) (hA v hv)
      (hA _ (mul_mem_stabilizer hw hv))
  let σ := stabilizerRepresentation A hone hmul
  let : Module ℂ[Γ] (B.principalSeries χ) := Module.compHom _ σ.asAlgebraHom.toRingHom
  have smul_def : ∀ (r : ℂ[Γ]) (v : B.principalSeries χ), r • v = σ.asAlgebraHom r v :=
    fun _ _ => rfl
  have of_smul : ∀ (γ : Γ) (v : B.principalSeries χ),
      MonoidAlgebra.of ℂ Γ γ • v = A γ v := by
    intro γ v
    rw [smul_def, Representation.asAlgebraHom_of]
    rfl
  have : IsScalarTower ℂ ℂ[Γ] (B.principalSeries χ) :=
    ⟨fun c r v => by rw [smul_def, smul_def, map_smul, LinearMap.smul_apply]⟩
  -- `σ.asAlgebraHom r` commutes with the action of `G`.
  have hσρ : ∀ (r : ℂ[Γ]) (g : G) (x : B.principalSeries χ),
      ρ g (r • x) = r • ρ g x := by
    intro r g x
    induction r using MonoidAlgebra.induction_on with
    | of γ =>
      rw [of_smul, of_smul]
      exact (Representation.IntertwiningMap.isIntertwining _ _ (A γ) g x).symm
    | add c d hc hd => rw [add_smul, add_smul, map_add, hc, hd]
    | smul a c hc => rw [smul_assoc, smul_assoc, map_smul, hc]
  have hfix_mono : ∀ {K K' : Subgroup G} {x : B.principalSeries χ}, K' ≤ K →
      x ∈ fixedVectors ρ K → x ∈ fixedVectors ρ K' := by
    intro K K' x hle hx
    rw [fixedVectors, Representation.mem_invariants] at hx ⊢
    intro h
    exact hx ⟨h, hle h.2⟩
  -- Every equivariant endomorphism commutes with every `ℂ[Γ]`-linear map.
  have hcomm : ∀ (φ : Endomorphism χ) (g : B.principalSeries χ →ₗ[ℂ[Γ]] B.principalSeries χ)
      (v : B.principalSeries χ), φ (g v) = g (φ v) := by
    intro φ g v
    obtain ⟨K₁, hK₁⟩ := (B.principalSeries χ).isSmooth v
    obtain ⟨K₂, hK₂⟩ := (B.principalSeries χ).isSmooth (g v)
    obtain ⟨K₃, hK₃⟩ := (B.principalSeries χ).isSmooth (g (φ v))
    let H : OpenSubgroup G := K₁ ⊓ K₂ ⊓ K₃ ⊓ B.level.openSubgroup
    have hHlevel : (H : Subgroup G) ≤ B.level.subgroup := fun x hx => hx.2
    have hv : v ∈ fixedVectors ρ (H : Subgroup G) :=
      hfix_mono (fun x hx => hx.1.1.1) hK₁
    have hgv : g v ∈ fixedVectors ρ (H : Subgroup G) :=
      hfix_mono (fun x hx => hx.1.1.2) hK₂
    have hgφv : g (φ v) ∈ fixedVectors ρ (H : Subgroup G) :=
      hfix_mono (fun x hx => hx.1.2) hK₃
    have hφv : φ v ∈ fixedVectors ρ (H : Subgroup G) := by
      rw [fixedVectors, Representation.mem_invariants] at hv ⊢
      intro h
      change ρ h (φ v) = φ v
      rw [← Representation.IntertwiningMap.isIntertwining _ _ φ]
      exact congrArg φ (hv h)
    let F : Submodule ℂ[Γ] (B.principalSeries χ) :=
      { carrier := fixedVectors ρ (H : Subgroup G)
        add_mem' := fun ha hb => (fixedVectors ρ (H : Subgroup G)).add_mem ha hb
        zero_mem' := (fixedVectors ρ (H : Subgroup G)).zero_mem
        smul_mem' := by
          intro r x hx
          change x ∈ fixedVectors ρ (H : Subgroup G) at hx
          change r • x ∈ fixedVectors ρ (H : Subgroup G)
          rw [fixedVectors, Representation.mem_invariants] at hx ⊢
          intro h
          change ρ h (r • x) = r • x
          rw [hσρ]
          exact congrArg (r • ·) (hx h) }
    obtain ⟨q, hq⟩ := exists_isCompl F
    let P := Submodule.projectionOnto F q hq
    let L₀ : B.principalSeries χ →ₗ[ℂ[Γ]] B.principalSeries χ := F.subtype ∘ₗ P ∘ₗ g
    let L : B.principalSeries χ →ₗ[ℂ] B.principalSeries χ := L₀.restrictScalars ℂ
    have hLv : L v = g v :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨g v, hgv⟩)
    have hLφv : L (φ v) = g (φ v) :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨g (φ v), hgφv⟩)
    obtain ⟨c, hc⟩ := hF χ hχ A hA H hHlevel L (fun x _ => (P (g x)).2)
      (fun w hw x _ => by
        change L₀ (A w x) = A w (L₀ x)
        rw [← of_smul ⟨w, hw⟩, ← of_smul ⟨w, hw⟩, L₀.map_smul])
    calc φ (g v) = φ (L v) := by rw [hLv]
      _ = φ (ρ.asAlgebraHom c v) := by rw [hc v hv]
      _ = ρ.asAlgebraHom c (φ v) := endomorphism_asAlgebraHom_apply φ c v
      _ = L (φ v) := hc (φ v) hφv
      _ = g (φ v) := hLφv
  refine eq_top_iff.mpr fun φ _ => ?_
  -- `φ` is linear over the endomorphisms of `I(χ)` as a `ℂ[Γ]`-module.
  let f : Module.End (Module.End ℂ[Γ] (B.principalSeries χ)) (B.principalSeries χ) :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun g x => hcomm φ g x }
  have hjac : ∀ s : Finset (B.principalSeries χ), ∃ r : ℂ[Γ], ∀ m ∈ s, φ m = r • m :=
    fun s => jacobson_density f s
  -- The elements of `ℂ[Γ]` killing a finite set.
  let Ker : Finset (B.principalSeries χ) → Submodule ℂ ℂ[Γ] := fun s =>
    { carrier := {r | ∀ m ∈ s, r • m = 0}
      add_mem' := fun ha hb m hm => by rw [add_smul, ha m hm, hb m hm, add_zero]
      zero_mem' := fun m _ => zero_smul _ m
      smul_mem' := fun c r hr m hm => by rw [smul_assoc, hr m hm, smul_zero] }
  have : Module.Finite ℂ ℂ[Γ] := inferInstance
  have hex : ∃ n, ∃ s : Finset (B.principalSeries χ), Module.finrank ℂ (Ker s) = n :=
    ⟨_, ∅, rfl⟩
  obtain ⟨s₀, hs₀⟩ := Nat.find_spec hex
  have hmin : ∀ s, Module.finrank ℂ (Ker s₀) ≤ Module.finrank ℂ (Ker s) := fun s => by
    rw [hs₀]
    exact Nat.find_min' hex ⟨s, rfl⟩
  obtain ⟨r₀, hr₀⟩ := hjac s₀
  have hall : ∀ v, φ v = r₀ • v := by
    intro v
    obtain ⟨r₁, hr₁⟩ := hjac (insert v s₀)
    have hle : Ker (insert v s₀) ≤ Ker s₀ :=
      fun r hr m hm => hr m (Finset.mem_insert_of_mem hm)
    have heq : Ker (insert v s₀) = Ker s₀ :=
      Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (hmin _))
    have hdiff : r₁ - r₀ ∈ Ker s₀ := fun m hm => by
      rw [sub_smul, ← hr₁ m (Finset.mem_insert_of_mem hm), ← hr₀ m hm, sub_self]
    rw [← heq] at hdiff
    have h := hdiff v (Finset.mem_insert_self v s₀)
    rw [sub_smul, sub_eq_zero] at h
    rw [hr₁ v (Finset.mem_insert_self v s₀), h]
  -- Every element of `ℂ[Γ]` acts through the span of the `A w`.
  have hspan : ∀ r : ℂ[Γ], ∃ ψ ∈ Submodule.span ℂ (A '' χ.stabilizer),
      ∀ v, ψ v = r • v := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of γ => exact ⟨A γ, Submodule.subset_span ⟨γ, γ.2, rfl⟩, fun v => (of_smul γ v).symm⟩
    | add c d hc hd =>
      obtain ⟨ψ₁, h₁, e₁⟩ := hc
      obtain ⟨ψ₂, h₂, e₂⟩ := hd
      exact ⟨ψ₁ + ψ₂, Submodule.add_mem _ h₁ h₂, fun v => by
        rw [show (ψ₁ + ψ₂) v = ψ₁ v + ψ₂ v from rfl, e₁, e₂, add_smul]⟩
    | smul a c hc =>
      obtain ⟨ψ, h, e⟩ := hc
      exact ⟨a • ψ, Submodule.smul_mem _ a h, fun v => by
        rw [show (a • ψ) v = a • ψ v from rfl, e, smul_assoc]⟩
  obtain ⟨ψ, hψ, eψ⟩ := hspan r₀
  have hφψ : φ = ψ := DFunLike.ext φ ψ fun v => by rw [hall v, eψ v]
  rw [hφψ]
  exact hψ

end Langlands.BaseChange.Unitary.PrincipalSeries
