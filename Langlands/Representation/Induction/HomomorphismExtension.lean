import Langlands.Representation.Induction.Definitions

/-!
# Extension of induced functions along a homomorphism with one double coset

Let `ι : L →* G` be a continuous homomorphism, `P ≤ G` and `Q ≤ L` subgroups with
`ι⁻¹(P) = Q`, and suppose `G = P · ι(L)`. A linear map `h` from a representation of `Q` to a
representation of `P`, compatible with `ι`, extends each smooth induced function `φ` on `L`
to the function `p ι(g) ↦ σ(p) h(φ(g))` on `G`. Smoothness of the extension is supplied by a
factorization of small open subgroups of `G` into images of small open subgroups of `L` and
elements of `P` that commute with `ι(L)` and fix the image of `h`.
-/

noncomputable section

namespace Langlands.Induction

universe uR uG uL uV uW

variable {R : Type uR} [CommRing R]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type uL} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  {V : Type uV} [AddCommGroup V] [Module R V] {W : Type uW} [AddCommGroup W] [Module R W]
  (P : Subgroup G) (σ : Representation R P V) (Q : Subgroup L) (τ : Representation R Q W)
  (ι : L →* G) (hQ : Q ≤ P.comap ι) (hP : P.comap ι ≤ Q)
  (h : W →ₗ[R] V) (hh : ∀ (q : Q) (w : W), h (τ q w) = σ ⟨ι q, hQ q.property⟩ (h w))

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L] in
include hP hh in
/-- The value `σ(p) h(φ(g))` depends only on the product `p ι(g)`. -/
theorem homExtension_value_eq (φ : EquivariantFunctions Q τ) (p p' : P) (g g' : L)
    (he : (p : G) * ι g = (p' : G) * ι g') :
    σ p (h (φ.1 g)) = σ p' (h (φ.1 g')) := by
  have hq : g' * g⁻¹ ∈ Q := by
    apply hP
    change ι (g' * g⁻¹) ∈ P
    have : ι (g' * g⁻¹) = (p' : G)⁻¹ * p := by
      rw [map_mul, map_inv]
      calc ι g' * (ι g)⁻¹ = (p' : G)⁻¹ * ((p' : G) * ι g') * (ι g)⁻¹ := by group
        _ = (p' : G)⁻¹ * ((p : G) * ι g) * (ι g)⁻¹ := by rw [he]
        _ = (p' : G)⁻¹ * p := by group
    rw [this]
    exact P.mul_mem (P.inv_mem p'.property) p.property
  let q : Q := ⟨g' * g⁻¹, hq⟩
  have hg' : g' = (q : L) * g := by simp [q]
  have hφ : φ.1 g' = τ q (φ.1 g) := by
    rw [hg']
    exact φ.property q g
  have hpq : p = p' * ⟨ι q, hQ q.property⟩ := by
    apply Subtype.ext
    change (p : G) = p' * ι (g' * g⁻¹)
    rw [map_mul, map_inv, ← mul_assoc, ← he]
    group
  rw [hφ, hh, hpq, map_mul, Module.End.mul_apply]

variable (hfactor : ∀ x : G, ∃ p : P, ∃ g : L, x = p * ι g)

/-- The extension of an equivariant function on `L`, as a function on `G`. -/
def homExtensionValue (φ : EquivariantFunctions Q τ) (x : G) : V :=
  σ (hfactor x).choose (h (φ.1 (hfactor x).choose_spec.choose))

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace L] [IsTopologicalGroup L] in
include hP hh in
theorem homExtensionValue_mul (φ : EquivariantFunctions Q τ) (p : P) (g : L) :
    homExtensionValue P σ Q τ ι h hfactor φ ((p : G) * ι g) = σ p (h (φ.1 g)) :=
  homExtension_value_eq P σ Q τ ι hQ hP h hh φ _ p _ g
    (hfactor ((p : G) * ι g)).choose_spec.choose_spec.symm

variable (hsmooth : ∀ K : OpenSubgroup L, ∃ O : OpenSubgroup G, ∀ x : O, ∃ k : K, ∃ c : P,
  (x : G) = ι k * c ∧ (∀ g : L, (c : G) * ι g = ι g * c) ∧ ∀ w, σ c (h w) = h w)

/-- The extension of a smooth induced function on `L` to a smooth induced function on `G`. -/
def homExtension (φ : SmoothFunctions Q τ) : SmoothFunctions P σ := by
  let K := Classical.choose φ.property
  have hK := Classical.choose_spec φ.property
  let O := Classical.choose (hsmooth K)
  have hO := Classical.choose_spec (hsmooth K)
  refine smoothFunctionOf P σ (homExtensionValue P σ Q τ ι h hfactor φ.1) ?_ O ?_
  · intro p x
    obtain ⟨q, g, rfl⟩ := hfactor x
    rw [← mul_assoc, ← Subgroup.coe_mul, homExtensionValue_mul P σ Q τ ι hQ hP h hh,
      homExtensionValue_mul P σ Q τ ι hQ hP h hh, map_mul, Module.End.mul_apply]
  · intro y x
    obtain ⟨k, c, hy, hc, hcw⟩ := hO y
    obtain ⟨p, g, rfl⟩ := hfactor x
    have hφk : φ.1.1 (g * k) = φ.1.1 g :=
      congrArg (fun F : EquivariantFunctions Q τ => F.1 g) (hK k)
    have he : (p : G) * ι g * (y : G) = ((p * c : P) : G) * ι (g * k) := by
      rw [hy, Subgroup.coe_mul, map_mul]
      calc (p : G) * ι g * (ι k * c) = (p : G) * (ι g * ι k * c) := by group
        _ = (p : G) * (c * (ι g * ι k)) := by rw [← map_mul, ← hc (g * k)]
        _ = (p : G) * c * (ι g * ι k) := by group
    rw [he, homExtensionValue_mul P σ Q τ ι hQ hP h hh, homExtensionValue_mul P σ Q τ ι hQ hP h hh,
      hφk, map_mul, Module.End.mul_apply, hcw]

omit [IsTopologicalGroup G] [IsTopologicalGroup L] in
@[simp]
theorem eval_homExtension_mul (φ : SmoothFunctions Q τ) (p : P) (g : L) :
    eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ) ((p : G) * ι g) =
      σ p (h (eval Q τ φ g)) :=
  homExtensionValue_mul P σ Q τ ι hQ hP h hh hfactor φ.1 p g

omit [IsTopologicalGroup G] [IsTopologicalGroup L] in
theorem eval_homExtension (φ : SmoothFunctions Q τ) (g : L) :
    eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ) (ι g) =
      h (eval Q τ φ g) := by
  have h1 := eval_homExtension_mul P σ Q τ ι hQ hP h hh hfactor hsmooth φ 1 g
  simpa only [OneMemClass.coe_one, one_mul, map_one, Module.End.one_apply] using h1

/-- The extension as an intertwiner from smooth induction on `L` to the restriction along `ι`
of smooth induction on `G`. -/
def homExtensionIntertwining :
    (smoothInduced Q τ).IntertwiningMap ((smoothInduced P σ).comp ι) where
  toLinearMap :=
    { toFun := homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth
      map_add' φ ψ := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        obtain ⟨p, g, rfl⟩ := hfactor x
        change eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth (φ + ψ)) _ =
          eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ) _ +
            eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth ψ) _
        rw [eval_homExtension_mul, eval_homExtension_mul, eval_homExtension_mul, ← map_add,
          ← map_add]
        rfl
      map_smul' a φ := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        obtain ⟨p, g, rfl⟩ := hfactor x
        change eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth (a • φ)) _ =
          a • eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ) _
        rw [eval_homExtension_mul, eval_homExtension_mul, ← map_smul, ← map_smul]
        rfl }
  isIntertwining' g₀ := by
    apply LinearMap.ext
    intro φ
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨p, g, rfl⟩ := hfactor x
    change eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth
        (smoothInduced Q τ g₀ φ)) ((p : G) * ι g) =
      eval P σ (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ) ((p : G) * ι g * ι g₀)
    rw [mul_assoc, ← map_mul, eval_homExtension_mul, eval_homExtension_mul]
    rfl

@[simp]
theorem homExtensionIntertwining_apply (φ : SmoothFunctions Q τ) :
    homExtensionIntertwining P σ Q τ ι hQ hP h hh hfactor hsmooth φ =
      homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup L] in
/-- The extension is injective when `h` is: its value at `ι g` is `h (φ g)`. -/
theorem homExtension_injective (hinj : Function.Injective h) :
    Function.Injective (homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth) := by
  intro φ ψ he
  apply Subtype.ext
  apply Subtype.ext
  funext g
  apply hinj
  change h (eval Q τ φ g) = h (eval Q τ ψ g)
  rw [← eval_homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth φ g,
    ← eval_homExtension P σ Q τ ι hQ hP h hh hfactor hsmooth ψ g, he]

end Langlands.Induction

namespace Langlands.Induction

universe uR uG uL uV uW uT

variable {R : Type uR} [CommRing R]
  {G : Type uG} [Group G] [TopologicalSpace G]
  {L : Type uL} [Group L] [TopologicalSpace L]
  {V : Type uV} [AddCommGroup V] [Module R V] {W : Type uW} [AddCommGroup W] [Module R W]
  (P : Subgroup G) (σ : Representation R P V) (ι : L →* G) (h : W →ₗ[R] V)

/-- A sufficient condition for the smoothness hypothesis of `homExtension`: an open
homomorphism `π` from a topological group onto an open part of `G` whose values factor as
`ι (α y) * β y`, with `α` continuous, `β y ∈ P` commuting with `ι(L)`, and `σ (β y)` fixing the
image of `h` on an open subgroup. -/
theorem homExtension_smooth_of_presentation {T : Type uT} [Group T] [TopologicalSpace T]
    [IsTopologicalGroup T] (π : T →* G) (hπ : IsOpenMap π) (α : T →* L) (hα : Continuous α)
    (β : T →* P) (hfac : ∀ y, π y = ι (α y) * β y)
    (hcomm : ∀ y (g : L), (β y : G) * ι g = ι g * β y)
    (O' : OpenSubgroup T) (hO' : ∀ y ∈ O', ∀ w, σ (β y) (h w) = h w) :
    ∀ K : OpenSubgroup L, ∃ O : OpenSubgroup G, ∀ x : O, ∃ k : K, ∃ c : P,
      (x : G) = ι k * c ∧ (∀ g : L, (c : G) * ι g = ι g * c) ∧ ∀ w, σ c (h w) = h w := by
  intro K
  let W' : OpenSubgroup T := O' ⊓ K.comap α hα
  refine ⟨{ toSubgroup := W'.toSubgroup.map π, isOpen' := hπ _ W'.isOpen }, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  have hy' : y ∈ W' := hy
  rw [OpenSubgroup.mem_inf] at hy'
  exact ⟨⟨α y, OpenSubgroup.mem_comap.mp hy'.2⟩, β y, hfac y, hcomm y, hO' y hy'.1⟩

end Langlands.Induction
